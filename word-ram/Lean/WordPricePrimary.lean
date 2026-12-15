import WordPriceAxis
namespace WordSize.Axis
open Lean.Grind ParityPrice
variable {P : Type} [IntModule P]

def primary (α : Axis P) : Axis (Lex P) where
  R x z := α.R x.main z
  zero := α.zero
  add := fun a b => α.add a b
  neg := fun a => α.neg a
  half := fun a => α.half a
  unique := fun a b => α.unique a b

def auxiliary (α : Axis P) : Axis (Lex P) where
  R x z := α.R x.aux z
  zero := α.zero
  add := fun a b => α.add a b
  neg := fun a => α.neg a
  half := fun a => α.half a
  unique := fun a b => α.unique a b

end WordSize.Axis
