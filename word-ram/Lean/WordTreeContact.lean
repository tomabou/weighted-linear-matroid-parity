import WordTreeShape
import WordGaugePick
namespace WordTree
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen Reopen.Gauge
open ParityConnectGate (Below)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {h : Harvest F P}
  {t : Tree} {xs cs : List Nat} {i j k : Nat}

theorem ordered (a : Topology w) : Ordered w.sets w.cs := by
  suffices ∀ cs : List Nat, cs⊆w.cs →
      cs.Pairwise (fun k j=>¬Below w.sets k j) → Ordered w.sets cs from
    this _ (fun _ h=>h) (List.pairwise_reverse.mp a.order)
  intro cs
  induction cs with
  | nil => intros;exact .nil
  | cons k cs ih =>
    intro sub ord
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp ord
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (fun _ m=>sub (List.mem_cons_of_mem _ m)) tail⟩
    intro j mj x y atx aty
    have mk := sub List.mem_cons_self
    have member := sub (List.mem_cons_of_mem _ mj)
    rcases a.lam j member k mk with a0|contra|off
    · exact (a0 _ atx).trans (a0 _ aty).symm
    · exact False.elim (lt _ mj contra)
    exact (off _ atx).trans (off _ aty).symm

theorem actual (a : Docket w) (ne : xs≠[])
    (scope : ∀ k∈w.cs,∀ i,w.sets k i=true→i∈xs) :
    ∃ t, Local w.sets (tip w) w.cs xs t :=
  shape ne (ordered a.shape) (fun _ m _=>scope _ m _ (a.both m).1) (fun _ m=>(a.both m).1)

theorem depth_sum (w : Books P) (i : Nat) (cs : List Nat) :
    ((above w.sets cs i).map w.q).sum = ParityShieldPort.depth w.sets w.q cs i := by
  induction cs with
  | nil => rfl
  | cons k cs ih =>
    unfold above at *
    cases on : w.sets k i <;> simp [on,ParityShieldPort.depth,ih] <;> grind

def Installed (w : Books P) (xs : List Nat) (t : Tree) : Prop :=
  ∀ p : Nat→Lex P,
    (run p w.q t 0).cost+1≤xs.length+w.cs.length ∧
    (∀ i∈xs,(i,Spine.depths w i)∈depths (run p w.q t 0).out) ∧
    (∀ k∈w.cs,∃ys : List Nat,ys.Perm (xs.filter (w.sets k)) ∧
        (k,(ys.map p).sum)∈outs (run p w.q t 0).out)

theorem installed (a : Docket w) (ne : xs≠[])
    (scope : ∀ k∈w.cs,∀ i,w.sets k i=true→i∈xs) :
    ∃ t, Installed w xs t := by
  obtain ⟨t,good⟩ := actual a ne scope
  refine ⟨t,fun p=>?_⟩
  obtain ⟨c,d,f⟩ := good.access p w.q
  refine ⟨c,?_,fun k m=>f k m ⟨_,scope _ m _ (a.both m).1,(a.both m).1⟩⟩
  intro i mi
  have eq := d i mi
  rw [depth_sum] at eq
  exact eq

theorem contact (a : h.Contact sc u) (live : (rack h.board).axes≠[]) :
    ∃ t, Installed (reserve h.board) (rack h.board).axes t :=
  installed (Docket.vault a.vault) live a.vault.scope

/-- Centering and corrected target use only available output entries,
three subtractions and one doubling. -/
theorem center (g : Installed w xs t) (a : Docket w)
    (scope : ∀ k∈w.cs,∀ i,w.sets k i=true→i∈xs)
    (mk : k∈w.cs) (on : w.sets k i=true) (p : Nat→Lex P) :
    let r := Word.root w i
    let out := depths (run p w.q t 0).out
    ∃ d e f, (i,d)∈out ∧ (tip w k,e)∈out ∧ (tip w r,f)∈out ∧
      Word.center w i=w.p i-d-(w.p (tip w r)-f) ∧
      Word.target w k=w.p (tip w k)-e-(w.p (tip w r)-f) +
        -(w.p (tip w k)+w.p (tip w k)) := by
  obtain ⟨r,m,_,same⟩ := Word.common a.shape mk
  have grab := (g p).2.1
  have active := (a.both mk).1
  dsimp only
  rw [same _ on]
  refine ⟨_,_,_,grab i (scope _ mk _ on),grab _ (scope _ mk _ active),
    grab _ (scope _ m _ (a.both m).1),?_,?_⟩
  · rw [Word.center,same _ on,←a.fromTip m];rfl
  rw [Word.target,Word.center,same _ active,←a.fromTip m];rfl
#print axioms center
#print axioms contact
end WordTree
