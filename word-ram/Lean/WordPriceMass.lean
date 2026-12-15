import WordPriceTether
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)

open ParityLayout
open PortController (tagged)

def Weight (π : Axis (Lex P)) (S : Nat) (sc : Scalars P) (u : Input F P) :=
  ∀ e∈graph u,π.Whole S (tagged sc u e)

theorem Axis.Integers.lines {W : Nat} (h : Axis.Integers sc u W) (even : u.m%2=0) :
    Weight (Axis.scalar sc).primary (Axis.limit u.g W) sc u := by
  intro e m
  obtain ⟨r,eq⟩ := PortPivot.aligned even e m
  have mem := (bothEnds m).1
  rw [graph,PortController.fullLabels u even,List.mem_range,eq] at mem
  change 2*r<span u at mem
  have hr : r<grand u := by have := PortController.totalColumns u even;omega
  have f := h.quotes r
  rw [PortController.quote_eq sc u even hr] at f
  rw [eq]
  exact f

theorem lengthGraph (even : u.m%2=0) : (graph u).length=grand u := by
  have h := ends_len (graph u)
  rw [show ends (graph u)=List.range (span u) from PortController.fullLabels u even,
    List.length_range] at h
  have := PortController.totalColumns u even
  omega

theorem equalLine (st : Station sc u s w) (m : g∈graph u)
    (notone : single s.desk.shelf.B g=false) :
    w.p g.1+w.p g.2=tagged sc u g ∨ w.p g.1+w.p g.2= -tagged sc u g := by
  have bit (i) (mi : i∈ends (graph u)) : i∈s.desk.shelf.rows ↔ i∈s.desk.shelf.B := by
    have flag := st.escrow.flag st.armed.ready.table st.armed.ready.side mi
    rw [rowBit st.armed.ready.side (realAxis st mi),←flag,decide_eq_true_eq]
  have q := st.escrow.ff _ m
  obtain ⟨a,b⟩ := bothEnds m
  simp only [ParityPivotDual.col,bit _ a,bit _ b] at q
  by_cases l : g.1∈s.desk.shelf.B <;> by_cases r : g.2∈s.desk.shelf.B <;>
    simp [single,l,r] at q notone <;> grind

theorem quietEnd (a : h.Contact sc u) (m : g∈graph u)
    (one : single h.board.B g=true) : g.2∉h.board.R++h.board.Z := by
  have silent := a.phase.mute m one
  intro prior
  rcases List.mem_append.mp prior with r|z
  · exact (a.annotation.only.1.row _ (List.mem_append_left _ r)).2.2 (silent _).1
  obtain ⟨m,eq⟩ := a.annotation.only.1.col _ (List.mem_append_left _ z)
  have ne := (a.annotation.only.1.row _ m).2.2
  rw [eq] at ne
  exact ne (silent _).2

theorem charged (a : h.Contact sc u) (bounds : Weight π S sc u)
    (m : g∈graph u) (p : g.2∈h.board.R++h.board.Z) :
    π.Whole S (h.board.a g.1+h.board.a g.2) := by
  have non : single h.front.desk.shelf.B g=false :=
    Bool.eq_false_iff.mpr (fun one => quietEnd a m one p)
  change π.Whole S (h.ledger.p g.1+h.ledger.p g.2)
  rcases equalLine a.phase.base m non with eq|eq
  · rw [eq];exact bounds _ m
  rw [eq];exact (bounds _ m).neg

def portion (p : Nat → Lex P) (L : List Nat) (e : Nat × Nat) :=
  (if e.1∈L then p e.1 else 0) + (if e.2∈L then p e.2 else 0)

theorem totalPortion (p : Nat → Lex P) {G : Pairs Nat} (nd : L.Nodup)
    (ndG : (ends G).Nodup) (all : L ⊆ ends G) :
    price (portion p L) G = price p L := by
  let v := fun i => decide (i∈L)
  have same : ((ends G).filter v).Perm L := by
    apply List.perm_ext_iff_of_nodup (ndG.filter _) nd |>.mpr
    intro i
    simp only [v,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨all m,m⟩⟩
  rw [←price_perm p same]
  clear same ndG all
  induction G with
  | nil => rfl
  | cons e G ih =>
    change portion p L e + price (portion p L) G = _
    rw [ih,ends,List.filter_cons,List.filter_cons]
    simp only [v,portion,price]
    by_cases a : e.1∈L <;> by_cases b : e.2∈L <;> simp [a,b] <;> grind

theorem cutCost (a : h.Contact sc u) (bounds : Weight π S sc u)
    (mk : k∈h.board.cs) :
    π.Whole (grand u*S) (price h.board.a (h.cutReal k)) := by
  have nd : (h.board.R++h.board.Z).Nodup :=
    ((List.sublist_append_left _ _).append (List.sublist_append_left _ _)).nodup a.exact.2.2.2.1
  have ndG : (ends (graph u)).Nodup := by
    rw [graph,PortController.fullLabels u a.phase.even];exact List.nodup_range
  rw [←lengthGraph a.phase.even,←totalPortion (L:=h.cutReal k) h.board.a (List.filter_sublist.nodup nd)
    ndG (fun _ x => (a.selectedReal.mp (List.mem_filter.mp x).1).1)]
  apply Axis.Whole.total
  intro e m
  have q := a.closedPairs mk m
  by_cases yes : e.2∈h.cutReal k
  · rw [portion,ite_eq_left (q.mpr yes),ite_eq_left yes]
    exact charged a bounds m (List.mem_filter.mp yes).1
  rw [portion,ite_eq_right (mt q.mp yes),ite_eq_right yes]
  rw [show (0:Lex P)+0=0 by grind]
  exact ⟨0,π.zero,Nat.zero_le _⟩

#print axioms cutCost
end WordSize

