import BoardPageJoint
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable PortPivot
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {i j k t b r x y : Nat} {L : List Nat} {routes : Nat→List Nat}
  {storage : Nat→Nat→List Nat}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

open ParityLayout ParityConnectGate ParityPeelPass ParityBRUnique ParityBR
  ParityOptimal ParityShieldTerm ParityShieldDet ParityShieldPort ParityProgressWitness
open Reopen (H tip)
open Reopen.Gauge (start ancestorPay Docket)
variable [DecidableEq F] [DecidableLE P] {m : Nat→Nat} {K : List Nat}

open ParityProgressShape (gap)
namespace Slice
variable (p : Slice u s w k L) (h : Station sc u s w)
  (mk : k∈w.cs) (d : Docket w)
local notation "Y" => (w.stalk k::L)

variable {l : Nat} (cab : Cabinet s w)
set_option linter.unusedSimpArgs false

open Reopen.Gauge (Settled exposed)
open Reopen.Gauge.Heritage (Child)
open Reopen (cabin cabin_iff)
variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {r₁ r₂ z₁ z₂ : Nat} {n : Nat→Nat}
  (mj : j∈w.cs) (seen : (w.link j).1∈w.stalk k::L)
local notation "M" => (w.wires s.desk)
local notation "R" => (L.filter (w.sets j))
set_option maxHeartbeats 3600000

variable (pos : 0<w.q j) (mi : i∈L) (q : Match (w.wires s.desk) (holes L i) m)
  (both : Double s.desk.shelf w) (live : Settled sc u s.desk.shelf w routes j)


variable (even : u.m%2=0) (free : Free u s.desk s.mark)
  (occ : Occupies u w (w.stalk k::L)) (N : Match (w.wires s.desk) (holes L i) n)

variable (sub : Slice u s w j K)
local notation "D" => (w.stalk j::K)

variable (child : Child w j k) (on : w.sets j x=true)
  (out : w.sets k y=true ∧ w.sets j y=false ∧ y≠w.stalk j)
  (hit : (w.wires s.desk).edge x y)


def Avoids (u : Input F P) (s : Frontline F P) (w : Books P) (k j y : Nat) :=
  ∃ L : List Nat,y∈L ∧ Slice u s w k L ∧ w.stalk j∉L ∧
      ∃m,Match (w.wires s.desk) (holes L y) m

include h mk cab
theorem tipSlice : Slice u s w k [tip w k] := by
  have top := (docket h cab).both mk
  have ne : w.stalk k≠tip w k := fun e=>Bool.false_ne_true
    (top.2.1.symm.trans ((congrArg (w.sets k) e).trans top.1))
  have mem (i : Nat) : i∈[w.stalk k,tip w k] ↔ Mark w k i := by simp [marks]
  refine ⟨by simp [ne],?_,?_,?_,?_⟩
  · exact fun i a=>List.mem_singleton.mp a ▸ (h.escrow.tipData mk).1
  · exact fun i a=>List.mem_singleton.mp a ▸ top.1
  · intro e me
    rw [mem,mem]
    exact iff_of_false (noMark h mk (bothEnds me).1) (noMark h mk (bothEnds me).2)
  intro l ml
  by_cases eq : k=l
  · subst l
    exact ⟨iff_of_true ((mem _).mpr (.inl rfl)) ((mem _).mpr (.inr rfl)),
      fun _ _ _ _=>(mem _).mpr (.inl rfl)⟩
  rw [mem,mem]
  refine ⟨iff_of_false (fun a=>eq (oneMark h mk ml a (.inl rfl)))
    (fun a=>eq (oneMark h mk ml a (.inr rfl))),?_⟩
  intro i mi off inside
  have t := tipCovers h cab ml mk ((mem _).mp mi) inside
  exact False.elim (Bool.false_ne_true (off.symm.trans (((shell h cab).shared mk ml eq).trans t)))

include child
theorem emptyTip : Avoids u s w k j (tip w k) := by
  have no : w.stalk j≠tip w k := fun e=>child.ne
    (oneMark h child.key mk outer (e.symm ▸ innerTip))
  refine ⟨[tip w k],by simp,tipSlice h mk cab,by simp [no],id,?_⟩
  have abs (x : Nat) (hx : holes [tip w k] (tip w k) x) : False :=
    hx.2 (List.mem_singleton.mp hx.1)
  exact ⟨fun _ x=>x,fun _ _=>rfl,fun _ x=>False.elim (abs _ x),
    fun _ x=>False.elim (abs _ x),fun _ _ _ _ x _=>False.elim (abs _ x.1)⟩

include p
theorem loose (abs : w.stalk j∉L) : Ready w k j L := by
  have off : w.sets j (w.stalk k)=false := Bool.eq_false_iff.mpr (fun yes=>
    Bool.false_ne_true ((h.escrow.stalk mk).2.2.symm.trans (child.below _ yes)))
  have budOn := (shell h cab).inside child.key mk child.ne child.below
    (cabin_iff.mpr (.inr rfl))
  have miss : (w.link j).1∉w.stalk k::L := by
    intro yes
    have e := (List.mem_cons.mp ((p.selected child.key outer).mpr yes)).resolve_right abs
    exact child.ne (oneMark h child.key mk outer (e.symm ▸ outer))
  have tipOn := child.below _ ((docket h cab).both child.key).1
  refine ⟨child.key,miss,tipOn,budOn,off,?_⟩
  intro l ml ne no yes
  have e := (child.direct _ ml ((docket h cab).below child.key ml yes)
    (belowOf h mk cab ml tipOn yes no)).resolve_left ne.symm
  subst l
  exact (p.selected mk outer).mp List.mem_cons_self

include sub
theorem sidePatch (abs : w.stalk j∉L) : Slice u s w k (w.stalk j::(L++K)) := by
  have a := p.loose h mk cab child abs
  have b := p.fill h a
  have seen : (w.link j).1∈w.stalk k::tip w j::w.stalk j::L :=
    freshMem.mpr (.inr (.inl rfl))
  have c := b.patchSlice h mk cab child.key seen sub
  have keep : L.filter (fun i=>!(w.sets j i))=L :=
    List.filter_eq_self.mpr (fun i mi=>by simp [p.vacated child.key a.miss a.off i mi])
  have data := (docket h cab).both child.key
  simpa only [patch,List.filter_cons,data.1,show w.sets j (w.stalk j)=false from data.2.1,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,keep,List.cons_append] using c

#print axioms emptyTip
#print axioms sidePatch
end Slice
end PortChart.Exit
