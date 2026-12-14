import StencilFull

/-! A writable descriptor requires two disjoint index intervals above
an eight-word header. Duplication of the capacity in the protected
header allows the same code to be used again after a materialization. -/
namespace StencilShape
open Lean.Grind StencilPort
open RollCode (Tape)

structure Recyclable {F : Type} [Field F] (t : TensorBlocks.Table) (s : FiveStore.Store F)
    (N w : Nat) (x : Tape F) : Prop extends Entry t s N w x where
  width : x.ix (header t+7)=w
  free : header t+8≤x.ix (header t+4)
  apart : x.ix (header t+4)+N≤x.ix (header t+5)
  positive : 0<w
  narrow : w≤N

end StencilShape
