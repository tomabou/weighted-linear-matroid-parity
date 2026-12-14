import PortClipContact
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The actual tagged physical elements, not a second supplied clip,
select the orientation, the vector supports and the vacant endpoints. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode mark)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Valid Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

variable {a : Shelf F} {c : Clip} {p : Nat} {s₂ : Store F}

omit [DecidableEq F] in
theorem shape (a : Shelf F) (c : Clip) (p : Nat)
    (stem : c.stem=some p) :
    let w := key a c p
    (a.applyClip c).rows.Perm (w.row::a.rows) ∧
    (a.applyClip c).cols.Perm (w.col::a.cols) ∧
    (a.applyClip c).M=ParityInsert.create w.rev c.inside c.inside a.M
      (StencilClipSpec.enter w.rev w.donor w.gate)
      (StencilClipSpec.gate w.rev w.donor w.gate) w.row w.col := by
  rw [Shelf.applyClip,stem]
  dsimp only
  by_cases h : p∈a.rows
  · simp only [key,if_pos h]
    exact ⟨List.perm_middle,List.perm_middle,rfl⟩
  simp only [key,if_neg h]
  exact ⟨List.perm_middle,List.perm_middle,rfl⟩

omit [Field F] [DecidableEq F] in
theorem ends (a : Shelf F) (c : Clip) (p : Nat) (ht : c.tip=2*k) (hb : c.bud=2*k+1) :
    Pair k (key a c p).row ∧ Pair k (key a c p).col := by
  unfold key Pair
  split <;> simp [ht,hb]

theorem restore (old : StencilClipSpec.agrees a.M (eval s) a.rows a.cols)
    (vac : Zero (eval s) (k::ys)) (once : (k::ys).Nodup)
    (ht : c.tip=2*k) (hb : c.bud=2*k+1)
    (stem : c.stem=some p) (pos : Contact a c p)
    {w h : Nat} (act : FiveStoreBudget.tick w s (edit (eval s) c (key a c p))=some (s₂,h)) :
    StencilClipSpec.agrees (a.applyClip c).M (eval s₂)
      (a.applyClip c).rows (a.applyClip c).cols ∧ Zero (eval s₂) ys := by
  obtain ⟨l,r⟩ := ends a c p ht hb
  have done := StencilClipSpec.tick old pos.donor pos.gate (vac.head l r) act
  obtain ⟨rows,cols,mat⟩ := shape a c p stem
  refine ⟨?_,vac.tick once l r act⟩
  rw [mat]
  intro i hi j hj
  exact done i (rows.mem_iff.mp hi) j (cols.mem_iff.mp hj)

#print axioms shape
#print axioms restore
end PortClip
