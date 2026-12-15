import BoardChronicleDrop
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family Fork below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}

/-- The new ledger cut uses the actual ordered block labels. -/
def graft (f : Family) (x : Nat) : List Nat→Family
 | [] => f
 | [i] => {f with wraps := (x,i)::f.wraps}
 | i::j::xs => {f with forks := ⟨x,i,j,xs⟩::f.forks}

theorem roots (h:L≠[]) : a∈cuts (graft f x L) ↔ a=x ∨ a∈cuts f := by
  match L with
  | [] => contradiction
  | [i] => simp [graft,cuts]
  | i::j::xs => simp [graft,cuts]; grind

theorem branches : Dir (graft f x L) a b ↔ (x=a ∧ b∈L) ∨ Dir f a b := by
  match L with
  | [] => simp [graft]
  | [i] =>
    simp only [graft,Dir,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
    grind
  | i::j::xs =>
    simp only [graft,Dir,List.mem_cons,exists_eq_or_imp,kids]
    grind

theorem incidence (f:Family) (x:Nat) (L:List Nat) :
    (below (graft f x L)).Perm (L++below f) := by
  match L with
  | [] => exact .refl _
  | [i] => exact .refl _
  | i::j::xs =>
    change (f.wraps.map Prod.snd ++ ((i::j::xs)++f.forks.flatMap kids)).Perm
      ((i::j::xs)++(f.wraps.map Prod.snd++f.forks.flatMap kids))
    exact List.perm_append_comm_assoc _ _ _

theorem member : a∈nodes f ↔ a∈f.singles ∨ a∈cuts f := by
  simp only [nodes,cuts,List.mem_append]
  grind

structure Adjoin (f : Family) (L : List Nat) : Prop where
  live : L≠[]
  chosen : L.Nodup
  proper : L ⊆ nodes f
  exposed : ∀j∈L,j∉below f
  line : ∀i,L=[i]→i∈f.singles

theorem Adjoin.sound (h : Adjoin f L) (v : Forest g f) (x : Nat) :
    Forest g (graft f x L) := by
  have base : (graft f x L).singles=f.singles:=by
    match L with
    | [] | [_] | _::_::_ => rfl
  refine ⟨by rw [base];exact v.leaves,?_,?_,?_⟩
  · refine (incidence f x L).nodup_iff.mpr (List.nodup_append.mpr ⟨h.chosen,v.once,?_⟩)
    intro a ha b hb e
    exact h.exposed _ ha (e.symm ▸ hb)
  · intro a m
    have old : a∈nodes f := (List.mem_append.mp ((incidence f x L).mem_iff.mp m)).elim
      (fun y=>h.proper y) (fun y=>v.owned y)
    rw [member,base,roots h.live]
    exact (member.mp old).imp_right Or.inr
  rw [base]
  match L with
  | [] => exact v.direct
  | [i] =>
    intro a m
    rcases List.mem_cons.mp m with e|n
    · exact e.symm ▸ h.line i rfl
    exact v.direct n
  | _::_::_ => exact v.direct


#print axioms Adjoin.sound
#print axioms branches
end PortChart.Exit.Chronicle
