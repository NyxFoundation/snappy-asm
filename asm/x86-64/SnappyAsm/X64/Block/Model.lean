import SnappyAsm.X64.Block.Exits
import SnappyAsm.Spec.Block.BodyBounds

namespace SnappyAsm.X64.Block

open Kraken.X64
open SnappyAsm.Spec.Block

/-- Public result bytes are derived directly from the executable raw-block specification. -/
def resultContext (C B : List UInt8) : List UInt8 :=
  let result := decode B (qwordAt C 13).toNat
  writeResults C (.ofNat 64 result.status.code) (.ofNat 64 result.output.length)
    (.ofNat 64 result.consumed)

def resultOutput (C B initial : List UInt8) : List UInt8 :=
  outputBuffer (decode B (qwordAt C 13).toNat) initial

theorem context_preserved (C B : List UInt8) (hC : C.length = 256) (j : Nat)
    (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :
    qwordAt (resultContext C B) j = qwordAt C j :=
  Frame.context_preserved C _ _ _ j hC h10 h11 h12

end SnappyAsm.X64.Block
