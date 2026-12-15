import WordReleaseFlags
import WordReleaseParking

/-! Frames for linking the actual opened release sheet to its committed
signed receipt. The scratch archive remains available for the ordinary
finite-field and directory continuation. -/
namespace WordAudit.Schur
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable
open PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortBill (physical)
open StencilPort (header)
open RollCode (Tape)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10500

variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b N k R L i j e:Nat} {H J Y:File b} {x y:Sheet F P}
  {a:WordOrbit.Stamp.Birth F P} {paid:Bool}
  {name:Nat→Nat}

theorem Certified.scratch
    (c:Certified H Y N x y k R L a paid)
    (stash:Scratch.Saved H.main x k i j e) (aliases:Scratch.Alias H.main x.pre.line name) :
    Scratch.Saved Y.main x k i j e ∧ Scratch.Alias Y.main x.pre.line name := by
  have fr := c.rest 27 (c.const.space.down (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨stash.move (fr 31),aliases.move fr⟩

theorem Certified.earlier
    (c:Certified J Y N x y k R L a paid)
    (before:∀p,Small b p→p≠8→p≠27→∀j l,get J.main .gram p j l=get H.main .gram p j l) :
    (∀i j,get Y.main .gram 13 i j=get H.main .gram 13 i j) ∧
    (∀i j,get Y.main .gram 28 i j=get H.main .gram 28 i j) := by
  refine ⟨?_,?_⟩
  · intro i j
    have fit : Small b 13 := c.const.space.down (by decide)
    exact (c.rest 13 fit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i j).trans
      (before 13 fit (by decide) (by decide) i j)
  intro i j
  have fit : Small b 28 := c.const.space.down (by decide)
  exact (c.rest 28 fit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i j).trans
    (before 28 fit (by decide) (by decide) i j)

theorem afterFlagsTape {X Z U:Tape F} {b D N:Nat} {t:TensorBlocks.Table}
    (order:StencilPort.header t≤D) (low:2≤N) (cells:Small b (StencilPort.header t+1))
    (old:∀i,Small b i→StencilPort.header t≤i→(i<D+60*N ∨ D+62*N≤i)→Z.ix i=X.ix i)
    (keep:StencilShearScalar.Preserve Z U)
    (budget:D+N*N≤X.ix (StencilPort.header t+1)) :
    (∀i,Small b i→D+11*N≤i→(i<D+60*N ∨ D+62*N≤i)→U.ix i=X.ix i) ∧
    D+N*N≤U.ix (StencilPort.header t+1) := by
  have early:=StencilQuiet.low t
  have high (i:Nat) (atHeader:StencilPort.header t≤i) : StencilShearScalar.Saved i := by
    unfold StencilShearScalar.Saved
    omega
  refine ⟨fun i si above out=>(keep.fixed i (high _ (by omega))).trans (old i si (by omega) out),?_⟩
  rw [keep.fixed _ (high _ (Nat.le_succ _)),old _ cells (Nat.le_succ _) (.inl (by omega))]
  exact budget

#print axioms Certified.scratch
#print axioms Certified.earlier
#print axioms afterFlagsTape
end WordAudit.Schur
