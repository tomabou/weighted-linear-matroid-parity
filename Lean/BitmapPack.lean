import BitmapPass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Place the selected row names before the selected column names in
the same window. On return, 24,25,26 are the exact start, middle,
and exclusive end of the raw label buffer consumed by PeelSolve. -/
namespace BitmapPack
open Lean.Grind StencilCode ParityMachine BitmapPulse PortBitmap
open RollCode (Tape setI)
open PeelArray (Block)
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {p N : Nat} {R C : List Nat}

def headOps : List Atom := [.mov 24 10,.mov 26 10]
def cmd := block headOps ;;ₜ BitmapPass.lane ;;ₜ .atom (.mov 25 26) ;;ₜ BitmapPass.lane
def fee (N : Nat) := N*22+9

structure Output (N p : Nat) (R C : List Nat) (x y : Tape F) : Prop where
  first : y.ix 24=p
  middle : y.ix 25=p+(order N R).length
  last : y.ix 26=p+(order N R).length+(order N C).length
  rows : Block y.ix p (order N R)
  cols : Block y.ix (p+(order N R).length) (order N C)
  fixed : ∀ k, (k<10 ∨ 27≤k) → (k<p ∨ p+2*N≤k) → y.ix k=x.ix k
  mem : y.mem=x.mem

set_option maxHeartbeats 1000000 in
theorem run (low : 27≤p) (start : x.ix 10=p) (dim : x.ix 1=N)
    (marks : Marked N p R C x) : ∃ y, Runs cmd x y (fee N) ∧ Output N p R C x y := by
  let a := after x headOps
  have u : a.ix 24=p := start
  have f (k : Nat) (h : k<10 ∨ 27≤k) : a.ix k=x.ix k := by
    simp [a,headOps,after,act,setI,put,show k≠24 by omega,show k≠26 by omega]
  obtain ⟨b,g,r⟩ := BitmapPass.run (x:=a) (R:=R) low (Nat.le_refl _) start start dim
    (fun i hi => by rw [f _ (by omega)];exact marks.rows i hi)
  have rl := BitmapPass.cap N R
  have cl := BitmapPass.cap N C
  let z := act b (.mov 25 26)
  have zf (k : Nat) (h : k≠25) : z.ix k=b.ix k := if_neg h
  have size : z.ix 1=N := (r.fixed _ (by unfold kept;decide) (.inl (by omega))).trans dim
  have col (i : Nat) (hi : i<N) : z.ix (p+N+i)≠0 ↔ i∈C := by
    rw [zf _ (by omega),r.fixed _ (high (by omega)) (.inr (by omega)),f _ (by omega)]
    exact marks.cols i hi
  obtain ⟨y,v,c⟩ := BitmapPass.run (x:=z) (R:=C) (p:=p+N) (q:=p+(order N R).length)
    (by omega) (by omega) r.read r.write size col
  have fixed (k : Nat) (h : k<10 ∨ 27≤k) (hq : k<p ∨ p+2*N≤k) : y.ix k=x.ix k := by
    have hk : kept k := by unfold kept;omega
    rw [c.fixed _ hk (by omega),zf _ (by omega),r.fixed _ hk (by omega),f k h]
  have loc : y.ix 24=p := by
    rw [c.fixed _ (by unfold kept;decide) (.inl (by omega)),zf _ (by decide),
      r.fixed _ (by unfold kept;decide) (.inl (by omega)),u]
  have mid : y.ix 25=p+(order N R).length :=
    (c.fixed _ (by unfold kept;decide) (.inl (by omega))).trans r.write
  have rows : Block y.ix p (order N R) := r.block.copy (fun _ _ _ =>
    (c.fixed _ (high (by omega)) (.inl (by omega))).trans (zf _ (by omega)))
  refine ⟨y,((straight x headOps).seq (g.seq ((Runs.atom b (.mov 25 26)).seq v))).mono ?_,
    loc,mid,c.write,rows,c.block,fixed,c.mem.trans r.mem⟩
  change 2+(N*11+3+(1+(N*11+3)))≤N*22+9
  omega

#print axioms run
end BitmapPack
