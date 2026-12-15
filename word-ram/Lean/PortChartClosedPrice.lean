import PortChartRebase
import PortChartCanonical

/-! A nonempty union of labelled original pairs cannot have zero signed
price: its exact auxiliary coordinate contains nonzero base-32 digits
on the selected pairs, including the launch pairs. No assumption about
the characteristic of the matrix field enters the argument. -/
namespace PortChartClosedPrice
open Lean.Grind ParityCode ParityPrice ParityBud
open PortChart.Exit (graph)
open PortController (tagged grand fullLabels memberInput memberExtra memberLaunch totalColumns)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1900000

variable {F P : Type}
variable [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
variable {u : Input F P} {sc : Scalars P} {p : Nat→Lex P} {L : List Nat}

theorem endsIndex (ix : Nat) (ks : List Nat) :
    ix∈ends (ks.map pair) ↔ ix/2∈ks := by
  induction ks with
  | nil => simp [ends]
  | cons k ks ih =>
    simp only [List.map_cons,pair,ends,List.mem_cons,ih]
    constructor
    · rintro (eq|eq|q)
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inr q
    · rintro (eq|r)
      · by_cases t : ix=2*k
        · exact .inl t
        · exact .inr (.inl (by omega))
      · exact .inr (.inr r)

theorem endsOrder {js ks : List Nat} (h : js.Sublist ks) :
    (ends (js.map pair)).Sublist (ends (ks.map pair)) := by
  induction h with
  | slnil => exact .slnil
  | cons k _ h => exact .cons _ (.cons _ h)
  | cons_cons k _ h => exact .cons_cons _ (.cons_cons _ h)

theorem pairOn [Field F] (even : u.m%2=0) {k : Nat} (hk : k<grand u) : pair k∈graph u := by
  by_cases m : k<count u
  · by_cases r : k<u.g
    · exact List.mem_append_left _ (List.mem_append_left _ (memberInput u r))
    · exact List.mem_append_left _ (List.mem_append_right _ (memberExtra u r m))
  · exact List.mem_append_right _ (memberLaunch u even m hk)

theorem pairMask [Field F] (even : u.m%2=0) (nd : L.Nodup)
    (inside : L⊆ends (graph u))
    (whole : ∀ e∈graph u,e.1∈L ↔ e.2∈L) :
    L.Perm (ends (((List.range (grand u)).filter (fun k=>decide (2*k∈L))).map pair)) := by
  let A := List.range (grand u)
  let B := A.filter (fun k=>decide (2*k∈L))
  have full : ends (A.map pair)=List.range (2*grand u) := by
    simp only [A,List.range_eq_range',ParityPad.labels,Nat.mul_zero]
  have nodup : (ends (B.map pair)).Nodup := by
    have all : (ends (A.map pair)).Nodup := full ▸ List.nodup_range
    exact (endsOrder List.filter_sublist).nodup all
  apply List.perm_iff_count.mpr
  intro i
  have eq : i∈L ↔ i∈ends (B.map pair) := by
    rw [endsIndex]
    constructor
    · intro m
      have hi := inside m
      rw [graph,fullLabels u even,←totalColumns u even,List.mem_range] at hi
      have k : i/2<grand u := by omega
      have e := whole (pair (i/2)) (pairOn even k)
      have y : 2*(i/2)∈L := by
        by_cases n : i=2*(i/2)
        · rwa [←n]
        · have j : i=2*(i/2)+1 := by omega
          exact e.mpr (by change 2*(i/2)+1∈L; rwa [←j])
      exact List.mem_filter.mpr ⟨List.mem_range.mpr k,decide_eq_true y⟩
    · intro hk
      obtain ⟨r,m⟩ := List.mem_filter.mp hk
      have k := List.mem_range.mp r
      have e := whole (pair (i/2)) (pairOn even k)
      have z : 2*(i/2)∈L := of_decide_eq_true m
      by_cases q : i=2*(i/2)
      · rwa [q]
      have q' : i=2*(i/2)+1 := by omega
      rw [q']
      exact e.mp z
  rw [nd.count,nodup.count]
  by_cases h : i∈L
  · rw [ite_eq_left h,ite_eq_left (eq.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun m=>h (eq.mpr m))]

theorem singles (a : Nat→Lex P) (t : List Nat) :
    price a (ends (t.map pair))=price (fun k=>a (2*k)+a (2*k+1)) t := by
  induction t with
  | nil => rfl
  | cons k t ih =>
    change a (2*k)+(a (2*k+1)+price a (ends (t.map pair)))=
      (a (2*k)+a (2*k+1))+price _ t
    rw [ih]
    grind

theorem mask (a : Nat→Lex P) (t : List Nat) (on : Nat→Bool) :
    price a (t.filter on)=price (fun k=>if on k then a k else 0) t := by
  induction t with
  | nil => rfl
  | cons k t ih =>
    by_cases h : on k=true
    · simp only [List.filter_cons,h,ite_true,price,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
    · have no : on k=false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons,no,Bool.false_eq_true,ite_false,price,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      grind

theorem evalCode (ds : Nat→Int) (a : Nat→Lex P) (b len : Nat)
    (h : ∀ k∈List.range' b len,(a k).aux=(32^k*ds k) • sc.unitW) :
    (price a (List.range' b len)).aux=
      ((32^b)*ParityRoute.code ds (List.range' b len)) • sc.unitW := by
  induction len generalizing b with
  | zero =>
    change (0:P)=(32^b*0:Int) • sc.unitW
    rw [Int.mul_zero,IntModule.zero_zsmul]
  | succ n ih =>
    rw [List.range'_succ] at h ⊢
    change (a b).aux+(price a (List.range' (b+1) n)).aux=_
    rw [h _ List.mem_cons_self,ih (b+1) (fun k m=>h k (List.mem_cons_of_mem _ m)),ParityRoute.code,
      Int.mul_add,IntModule.add_zsmul,Int.pow_succ]
    congr 2
    ac_rfl

theorem signed [Field F] (even : u.m%2=0) (nd : L.Nodup) (ne : L≠[])
    (inside : L⊆ends (graph u))
    (whole : ∀ e∈graph u,e.1∈L ↔ e.2∈L)
    (paid : ∀ e∈graph u,e.1∈L →
      p e.1+p e.2=tagged sc u e ∨ p e.1+p e.2= -tagged sc u e) :
    (price p L).aux≠0 := by
  classical
  let on := fun k=>decide (2*k∈L)
  let W := fun k=>p (2*k)+p (2*k+1)
  let a := fun k=>if on k then W k else 0
  let ds := fun k=>if on k then (if W k=tagged sc u (pair k) then (1:Int) else -1) else 0
  have proofSum : price p L=price a (List.range (grand u)) := by
    rw [price_perm p (pairMask even nd inside whole),singles,mask]
  have points (k : Nat) (h : k∈List.range' 0 (grand u)) : (a k).aux=(32^k*ds k) • sc.unitW := by
    have hk : k<grand u := by simpa using h
    by_cases m : 2*k∈L
    · have h : on k=true := decide_eq_true m
      have taggedAux : (tagged sc u (pair k)).aux=tag sc k := by
        simp only [tagged,pair,show 2*k/2=k by omega]
      by_cases eq : W k=tagged sc u (pair k)
      · simp only [a,ds,h,ite_true,eq,taggedAux,tag,Int.mul_one]
      have neg : W k= -tagged sc u (pair k) := (paid (pair k) (pairOn even hk) m).resolve_left eq
      simp only [a,ds,h,ite_true,ite_eq_right eq]
      rw [neg]
      change -(tagged sc u (pair k)).aux=_
      rw [taggedAux,tag,Int.mul_neg,Int.mul_one,IntModule.neg_zsmul]
    have z : on k=false := decide_eq_false m
    simp only [a,ds,z,Bool.false_eq_true,ite_false,Int.mul_zero,IntModule.zero_zsmul]
    rfl
  have value := evalCode (sc:=sc) ds a 0 (grand u) points
  rw [←List.range_eq_range',Int.pow_zero,Int.one_mul,←proofSum] at value
  have small : ParityRoute.small ds := by
    intro k
    dsimp only [ds]
    split <;> first | decide | (split <;> decide)
  have key : ∃ k,k∈List.range (grand u) ∧ ds k≠0 := by
    cases list : L with
    | nil => exact False.elim (ne list)
    | cons i ks =>
      have hh : i∈L := by rw [list];exact List.mem_cons_self
      have j := (pairMask even nd inside whole).mem_iff.mp hh
      have k := (endsIndex _ _).mp j
      obtain ⟨lo,r⟩ := List.mem_filter.mp k
      refine ⟨i/2,lo,?_⟩
      have h : on (i/2)=true := r
      simp only [ds,h,ite_true]
      split <;> decide
  intro eq
  have v := value
  rw [eq,←IntModule.zero_zsmul sc.unitW] at v
  have zero := (ParityPriceDigits.inject sc _ _ v).symm
  obtain ⟨k,m,nonzero⟩ := key
  have b : ParityRoute.small (fun _ : Nat => (0:Int)) := by intro _; change -2≤(0:Int) ∧ 0≤2; decide
  have q := ParityRoute.recover small b b b (List.range (grand u))
    (by rw [zero,PortChartRebase.zeroCode]) k m
  change ds k-0=0-0 at q
  omega

theorem nonzero [Field F] (even : u.m%2=0) (nd : L.Nodup) (ne : L≠[])
    (inside : L⊆ends (graph u))
    (whole : ∀ e∈graph u,e.1∈L ↔ e.2∈L)
    (paid : ∀ e∈graph u,e.1∈L →
      p e.1+p e.2=tagged sc u e ∨ p e.1+p e.2= -tagged sc u e) : price p L≠0 := by
  intro eq
  exact signed even nd ne inside whole paid (congrArg Lex.aux eq)

#print axioms signed
#print axioms nonzero
end PortChartClosedPrice
