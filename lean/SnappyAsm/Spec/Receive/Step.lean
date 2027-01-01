import SnappyAsm.Spec.Receive.Message

/-! # Receiving a message step by step

A step gets exactly the bytes the one before asked for, and uses all of them. Between two steps
there are only the seven numbers of `State` and the output so far. -/

namespace SnappyAsm.Spec.Receive

inductive Phase where
  | length | header | body
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  /-- The most bytes the caller accepts. -/
  cap : Nat
  /-- The length of the message, as far as it has arrived. -/
  declared : Nat
  /-- The index of the next byte of the length. -/
  index : Nat
  /-- The bytes of output that are done and checked. -/
  produced : Nat
  /-- The bytes of all frames so far, with the one whose body comes next. -/
  total : Nat
  /-- The kind of the frame whose body comes next. -/
  kind : Nat
  deriving DecidableEq, Repr

inductive Reply where
  /-- `bytes` are new output. The next step gets `need` bytes of input. -/
  | input (state : State) (need : Nat) (bytes : List UInt8)
  /-- The output must have room for `need` bytes in all. Then the same step is made again. -/
  | room (need : Nat)
  /-- `bytes` complete the message. -/
  | done (state : State) (bytes : List UInt8)
  | rejected
  deriving DecidableEq, Repr

/-- After a frame: the message ends with the one that completes its length. -/
def next (s : State) (bytes : List UInt8) : Reply :=
  if s.produced = s.declared then .done s bytes else .input { s with phase := .header } 4 bytes

/-- One byte of the length. -/
def lengthStep (s : State) (byte : Nat) : Reply :=
  let declared := s.declared + byte % 128 * 128 ^ s.index
  if s.index = 9 ∧ 1 < byte then .rejected
  else if 128 ≤ byte then .input { s with declared := declared, index := s.index + 1 } 1 []
  else if s.cap < declared then .rejected
  else .input { s with declared := declared, phase := .header } 4 []

/-- The four bytes before a body. Everything that can be refused here is. -/
def headerStep (s : State) (kind size : Nat) : Reply :=
  let after := { s with total := s.total + 4 + size, kind := kind, phase := .body }
  if s.total = 0 ∧ kind ≠ 255 then .rejected
  else if maxBody < size ∨ limit s.declared < s.total + 4 + size then .rejected
  else if (kind ≤ 1 ∧ size < 4) ∨ (1 < kind ∧ kind < 128) ∨ (kind = 255 ∧ size ≠ 6) then .rejected
  else if size = 0 then next after []
  else .input after size []

/-- `count` bytes of data, `data` if they can be had, are wanted in the output. -/
def dataStep (s : State) (crc count capacity : Nat) (data : Option (List UInt8)) : Reply :=
  if maxBlock < count ∨ s.declared - s.produced < count then .rejected
  else if capacity - s.produced < count then .room (s.produced + count)
  else match data with
    | none => .rejected
    | some bytes =>
      if (maskedCrc32c bytes).toNat = crc then next { s with produced := s.produced + count } bytes
      else .rejected

/-- What a compressed block of `count` bytes holds. -/
def block (input : List UInt8) (count : Nat) : Option (List UInt8) :=
  let result := Block.decode input count
  if result.status = .ok then some result.output else none

def bodyStep (s : State) (input : List UInt8) (capacity : Nat) : Reply :=
  if s.kind = 255 then (if input = magic then next s [] else .rejected)
  else if 1 < s.kind then next s []
  else
    let crc := Block.littleEndian (input.take 4)
    let data := input.drop 4
    if s.kind = 1 then dataStep s crc data.length capacity (some data)
    else match Block.Length.decode data with
      | .error _ => .rejected
      | .ok header => dataStep s crc header.value capacity (block data header.value)

/-- One step. The output has room for `capacity` bytes in all. -/
def step (s : State) (input : List UInt8) (capacity : Nat) : Reply :=
  match s.phase, input with
  | .length, byte :: _ => lengthStep s byte.toNat
  | .header, kind :: a :: b :: c :: _ => headerStep s kind.toNat (readU24 a b c).toNat
  | .body, input => bodyStep s input capacity
  | _, _ => .rejected

/-- The state before the first byte, which the first step asks for. -/
def start (cap : Nat) : State := ⟨.length, cap, 0, 0, 0, 0, 0⟩

inductive Outcome where
  /-- The stream has run dry inside a unit of `need` bytes, of which `pending` are there. -/
  | waiting (state : State) (need : Nat) (output pending : List UInt8)
  /-- The message, and what follows it in the stream. -/
  | done (output rest : List UInt8)
  | rejected

/-- Steps over a stream until it runs dry or the message ends. -/
def run (s : State) (need : Nat) (output stream : List UInt8) : Outcome :=
  if _ : 0 < need ∧ need ≤ stream.length then
    match step s (stream.take need) s.declared with
    | .input s' need' bytes => run s' need' (output ++ bytes) (stream.drop need)
    | .done _ bytes => .done (output ++ bytes) (stream.drop need)
    | .room _ => .rejected
    | .rejected => .rejected
  else .waiting s need output stream
termination_by stream.length
decreasing_by simp; omega

def receive (cap : Nat) (stream : List UInt8) : Outcome := run (start cap) 1 [] stream

end SnappyAsm.Spec.Receive
