import SnappyAsm.Spec.Receive.Contract
import SnappyAsm.X64.Common.Context

/-! # The state in memory, and what a call answers -/

namespace SnappyAsm.X64.Receive

open SnappyAsm.Spec.Receive

def phaseCode : Phase → BitVec 64
  | .length => 0#64
  | .header => 1#64
  | .body => 2#64

/-- Words 1-6 of the context hold the numbers of the state. -/
structure Fields (C : List UInt8) (s : State) : Prop where
  cap : qwordAt C 1 = .ofNat 64 s.cap
  declared : qwordAt C 2 = .ofNat 64 s.declared
  index : qwordAt C 3 = .ofNat 64 s.index
  produced : qwordAt C 4 = .ofNat 64 s.produced
  total : qwordAt C 5 = .ofNat 64 s.total
  kind : qwordAt C 6 = .ofNat 64 s.kind

/-- The context holds the state. -/
def Encodes (C : List UInt8) (s : State) : Prop := qwordAt C 0 = phaseCode s.phase ∧ Fields C s

/-- The output from `start` on begins with `bytes`. -/
def Written (output : List UInt8) (start : Nat) (bytes : List UInt8) : Prop :=
  (output.drop start).take bytes.length = bytes

/-- What the result `code`, the context `C` and the output after a call say for each reply. -/
def Answers (s : State) (before : List UInt8) (reply : Reply) (code : BitVec 64)
    (C output : List UInt8) : Prop :=
  match reply with
  | .input next need bytes =>
    code = 1#64 ∧ Encodes C next ∧ qwordAt C 7 = .ofNat 64 need ∧ Written output s.produced bytes
  | .room need => code = 2#64 ∧ Encodes C s ∧ qwordAt C 7 = .ofNat 64 need ∧ output = before
  | .done next bytes =>
    code = 0#64 ∧ qwordAt C 4 = .ofNat 64 next.produced ∧ Written output s.produced bytes
  | .rejected => code = 3#64

/-- A call changes the output only between what was verified before and the end of the message. -/
structure Untouched (s : State) (before after : List UInt8) : Prop where
  size : after.length = before.length
  verified : after.take s.produced = before.take s.produced
  beyond : after.drop s.declared = before.drop s.declared

theorem Untouched.refl (s : State) (O : List UInt8) : Untouched s O O := ⟨rfl, rfl, rfl⟩

end SnappyAsm.X64.Receive
