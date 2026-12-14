import PortAtlasPad

/-! Literal filled scan startup and protected register guards. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortSeedPair (floor plant pad)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

theorem padAll (h : Ready prior y trees) (wide : 128≤header t)
    (sealed : ∀ i,100≤i → i<128 → y.index i=1) :
    ∃ z, Runs D.sc D.u (plant ;;ₚ pad) y z (123*D.N) ∧
      Padded prior z trees ∧ ∀ i,100≤i → i<128 → z.index i=1 := by
  obtain ⟨m,r,f,a⟩ := run h wide
  obtain ⟨z,s,g,b⟩ := a.padRun wide
  have lo := (ready h).low
  have low : 128≤floor D.u.n (x.index 2) := by have := D.positive;unfold floor;omega
  have q : floor D.u.n (x.index 2)≤(zone prior).Q := Nat.le_add_right _ _
  refine ⟨z,(r.seq s).mono (by omega),b,?_⟩
  intro i l u
  rw [g.keep i (.inr (by omega)) (.inl (by omega)),f.lock lo i (by omega)]
  exact sealed i l u

#print axioms padAll

end PortAtlas

