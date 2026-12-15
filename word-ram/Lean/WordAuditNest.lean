import WordAuditLift
namespace WordAudit.Nest
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen (tip)
open Reopen.Gauge (Docket)
open Reopen.Gauge.Heritage (Child)
open ParityConnectGate (Below)
set_option linter.unusedSectionVars false
variable {P:Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {w:Books P} {j k l i n:Nat} {xs ys:List Nat}

def subordinate (w:Books P) (k j:Nat) := decide (j≠k) && w.sets k (tip w j)
def shield (w:Books P) (k:Nat) (xs:List Nat) (i:Nat) :=
  xs.any (fun j=>subordinate w k j && w.sets j i)
def accept (w:Books P) (k j:Nat) (xs:List Nat):=
  subordinate w k j && !(shield w k xs (tip w j))

theorem covered (d:Docket w) (mk:k∈w.cs) (inc:xs⊆w.cs):
    shield w k xs i=true ↔ ∃l∈xs,l≠k ∧ Below w.sets l k ∧ w.sets l i=true:=by
  rw [shield,List.any_eq_true]
  constructor
  · rintro ⟨l,ml,ok⟩
    simp only [subordinate,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨l,ml,ok.1.1,d.below (inc ml) mk ok.1.2,ok.2⟩
  rintro ⟨l,ml,ne,below,yes⟩
  refine ⟨l,ml,?_⟩
  simp only [subordinate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨ne,below _ (d.both (inc ml)).1⟩,yes⟩

theorem choose (d:Docket w) (mk:k∈w.cs) (atStep:w.cs=xs++j::ys) :
    accept w k j xs=asks w k j:=by
  have ord:w.cs.Pairwise (fun l i=>¬Below w.sets l i):=List.pairwise_reverse.mp d.shape.order
  have order:=List.pairwise_append.mp (atStep ▸ ord: (xs++j::ys).Pairwise (fun l i=>¬Below w.sets l i))
  have mj:j∈w.cs:=by rw [atStep];simp
  have prev:xs⊆w.cs:=by rw [atStep];exact List.subset_append_left _ _
  apply Bool.eq_iff_iff.mpr
  rw [asked d mk mj,accept,subordinate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨ne,yes⟩,off⟩
    refine ⟨mj,ne,d.below mj mk yes,?_⟩
    intro l ml aj lk
    by_cases eq:l=k
    · exact .inr eq
    rw [atStep,List.mem_append,List.mem_cons] at ml
    rcases ml with early|now|late
    · have h:= (covered d mk prev).mpr ⟨l,early,eq,lk,aj _ (d.both mj).1⟩
      rw [off] at h
      contradiction
    · exact .inl now
    exact False.elim ((List.pairwise_cons.mp order.2.1).1 _ late aj)
  intro c
  refine ⟨⟨c.ne,c.below _ (d.both mj).1⟩,Bool.eq_false_iff.mpr ?_⟩
  intro hit
  obtain ⟨l,ml,ne,lk,mem⟩:=(covered d mk prev).mp hit
  rcases c.direct _ (prev ml) (d.below mj (prev ml) mem) lk with rfl|eq
  · exact order.2.2 l ml l List.mem_cons_self (fun _ h=>h)
  exact ne eq

theorem advance (d:Docket w) (mk:k∈w.cs) (atStep:w.cs=xs++j::ys) (i:Nat) :
    shield w k (xs++[j]) i=
      (shield w k xs i || (asks w k j && w.sets j i)):=by
  have mj:j∈w.cs:=by rw [atStep];simp
  have prev:xs⊆w.cs:=by rw [atStep];exact List.subset_append_left _ _
  rw [←choose d mk atStep,accept,shield,List.any_append]
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  change (shield w k xs i || _) = _
  cases h:shield w k xs (tip w j)
  · simp
  obtain ⟨l,ml,ne,lk,mem⟩:=(covered d mk prev).mp h
  by_cases bit:w.sets j i=true
  · have on:shield w k xs i=true:=(covered d mk prev).mpr
      ⟨l,ml,ne,lk,d.below mj (prev ml) mem _ bit⟩
    rw [on]
    rfl
  simp [bit]

def probe (w:Books P) (k j:Nat) (xs:List Nat) :=
  w.sets k (w.link j).1 && w.sets k (w.link j).2 && !shield w k xs (w.link j).1

theorem equalEnds (d:Docket w) (mj:j∈w.cs) (ml:l∈w.cs) (e:l≠j) :
    w.sets l (w.link j).1=w.sets l (tip w j) ∧
    w.sets l (w.link j).2=w.sets l (tip w j):=by
  have eq:w.sets l (w.link j).1=w.sets l (w.link j).2:=
    Classical.byContradiction (fun bad=>e ((d.own _ ml _ mj).mp bad))
  unfold tip
  split <;> simp [eq]

theorem probe_eq (d:Docket w) (mk:k∈w.cs) (atStep:w.cs=xs++j::ys) :
    probe w k j xs=asks w k j:=by
  have mj:j∈w.cs:=by rw [atStep];simp
  have earlier:j∉xs:=by
    have nd:=d.nd
    rw [atStep] at nd
    intro h
    exact (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  have eq:shield w k xs (w.link j).1=shield w k xs (tip w j):=by
    apply Bool.eq_iff_iff.mpr
    unfold shield
    rw [List.any_eq_true,List.any_eq_true]
    have mem (l:Nat) (h:l∈xs):w.sets l (w.link j).1=w.sets l (tip w j):=
      (equalEnds d mj (by rw [atStep];simp [h]) (by rintro rfl;contradiction)).1
    constructor
    · rintro ⟨l,h,val⟩
      rw [mem l h] at val
      exact ⟨l,h,val⟩
    rintro ⟨l,h,val⟩
    rw [←mem l h] at val
    exact ⟨l,h,val⟩
  rw [←choose d mk atStep,probe,accept,subordinate,eq]
  by_cases h:k=j
  · subst k
    have ne:=(d.own _ mj _ mj).mpr rfl
    cases e:w.sets j (w.link j).1 <;> cases f:w.sets j (w.link j).2 <;> simp_all
  obtain ⟨a,b⟩:=equalEnds d mj mk h
  simp [a,b,Ne.symm h]

#print axioms probe_eq
#print axioms choose
#print axioms advance
end WordAudit.Nest
