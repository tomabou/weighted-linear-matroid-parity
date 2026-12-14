import PortSignPerform
/-! The actual last-write-wins link builder realizes the unique source
for every fresh target and leaves all old targets linked to themselves. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
open ParityPeelPass (Gate)
open ParityInstall (Tags)
variable {a : Tags Nat} {m₀ : Nat→Nat} {e : Gate Nat} {es : List (Gate Nat)}

structure Separate (es : List (Gate Nat)) : Prop where
  rows : (es.map Gate.row).Nodup
  cols : (es.map Gate.col).Nodup
  sep : ∀i∈es.map Gate.row,i∉es.map Gate.col

theorem wireMiss (i : Nat) (a : Tags Nat) (m₀ g : Nat→Nat)
    (r : i∉es.map Gate.row) (c : i∉es.map Gate.col) :
    wire a m₀ g es i=g i := by
  induction es generalizing g with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mem_cons, _root_.not_or] at r c
    change wire _ _ (setBoth a m₀ g p) ps i=g i
    rw [ih _ r.2 c.2]
    simp [setBoth,setSource,r.1,c.1]

theorem wireHit (a : Tags Nat) (m₀ g : Nat→Nat) (h : Separate es) (m : e∈es) :
    wire a m₀ g es e.row=a.src e.row ∧ wire a m₀ g es e.col=m₀ (a.src e.row) := by
  induction es generalizing g with
  | nil => contradiction
  | cons p ps ih =>
    have d := List.nodup_cons.mp h.rows
    have f := List.nodup_cons.mp h.cols
    have n : p.row∉p.col::ps.map Gate.col := h.sep _ List.mem_cons_self
    have l : ∀i∈ps.map Gate.row,i∉p.col::ps.map Gate.col :=
      fun _ v=>h.sep _ (List.mem_cons_of_mem _ v)
    rcases List.mem_cons.mp m with a₀|t
    · subst e
      have b : p.col∉ps.map Gate.row := fun m=>l _ m List.mem_cons_self
      rw [List.mem_cons, _root_.not_or] at n
      change wire _ _ (setBoth a m₀ g p) ps p.row=_ ∧ wire _ _ (setBoth a m₀ g p) ps p.col=_
      rw [wireMiss _ _ _ _ d.1 n.2,wireMiss _ _ _ _ b f.1]
      simp [setBoth,setSource,n.1]
    exact ih (setBoth a m₀ g p) ⟨d.2,f.2,fun _ h a=>l _ h (List.mem_cons_of_mem _ a)⟩ t

#print axioms wireMiss
#print axioms wireHit

end PortSignInstall
