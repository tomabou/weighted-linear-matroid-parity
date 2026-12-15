import WordClockRoll
import WordClockCredit
import WordClockVisits
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


namespace Alarm
open WordClockMin (scan task role hgt falling first bid face score pair both)
open Stitch Reopen PortChart.Exit.RoundState
variable {α β γ η : Nat→Int} {X Y Z L R : Lex P} {g : Nat × Nat}
  {ok : Rotor.Ready sc u a} {D E : PortLedger.Record} {bill : Bill}
  {post : Sheet F P} {K : Nat}



open WordClockTrace (contests)
open WordClockMin (jobs)
open FiveIndexCost (depth counters)
def ReadyClock (sc : Scalars P) (u : Input F P) (a : Sheet F P) :=
  Rotor.Ready sc u a ∧ Rest sc u a.line a.book

theorem nativeContest (ready : ReadyClock sc u a)
    {s : Nat × Nat} (hit : (g,s)∈contests (task a))
    (p : TripleTable H V M m r w K)
    (left middle right last : Adr) (target : Nat)
    (fst : fetch code σ = .prepare (pairTerms left middle right last))
    (snd : fetch code (next σ) = .branch digitRow compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=(Ground u).reverse)
    (ok : ∀ c n,dec c=some n → n∈Ground u)
    (ai : Resident sc (Ground u) V M dec m (labelAt σ left) (legs sc a g).1)
    (aj : Resident sc (Ground u) V M dec m (labelAt σ middle) (legs sc a g).2)
    (ak : Resident sc (Ground u) V M dec m (labelAt σ right) (legs sc a s).1)
    (al : Resident sc (Ground u) V M dec m (labelAt σ last) (legs sc a s).2)
    (max : Small b (4*K))
    (room : Room b 4 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if FiveScan.earlier (task a) g s then go (next σ) target else next (next σ),
        setup σ H (pairTerms left middle right last)⟩) q ∧
      q ≤ 113+387*r+77*w ∧ TripleTable (setup σ H (pairTerms left middle right last)) V M m r w K := by
  obtain ⟨l,z⟩ := (WordClockTrace.actual _).1 _ hit
  have lhs := quotePair (g:=g) ready.1 ready.2 l.plus l.right l.other
  have rhs := quotePair (g:=s) ready.1 ready.2 z.plus z.right z.other
  simp only [WordClockMin.compare sc,decide_eq_true_eq]
  exact lhs.branch rhs p left middle right last target fst snd ord ok ai aj ak al max room

variable {D' : PortLedger.Record} {bs : List Bill} {ts : List (WordAudit.Tick F P)}
  {ls : List (Invoice F P)} {c : Cursor sc u}

theorem ticket (ch : Chain ok D post E bs ts ls) (on : Enabled T sc u a) :
    ∀ q∈jobs ls, ∃ x : Sheet F P, q=task x ∧ ReadyClock sc u x ∧
      ∃ d, x.time sc=some d := by
  induction ch with
  | stop => simp [jobs]
  | @cons x v D y z E G b bs r ts m ls δ step paid issue act fee flux ch ih =>
    rw [WordClockMin.jobs_cons act issue]
    have later := ih (on.move step)
    split
    next tick =>
      intro q mq
      rcases List.mem_cons.mp mq with rfl|m
      · refine ⟨x.pre,rfl,?_⟩
        have pre := reached on.big on.even on.legal on.reached
        cases paid.event with
        | edit | join | rise => contradiction
        | pulse c trail _ adv => exact ⟨⟨v.before c,pre.sweep trail⟩,_,adv.event.timed⟩
        | release c trail _ _ _ evt _ _ _ => exact ⟨⟨v.before c,pre.sweep trail⟩,_,evt.timed⟩
      exact later _ m
    exact later

theorem charge {q : List (WordClockTrace.Job F (Lex P))} (N : Nat)
    (h : ∀ t ∈ q,t.xs.length≤N) :
    (q.flatMap contests).length ≤ q.length*(4*N)+2*counters q := by
  induction q with
  | nil => simp [counters]
  | cons a q ih =>
    have s := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have b := (WordClockTrace.actual a).2
    have z := h a List.mem_cons_self
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul q.length,
      counters,List.map_cons,List.sum_cons] at s ⊢
    omega

/-- Exact comparison trace for the published lazy heap; typed calls
are certified by nativeContest, including ties and mixed bank comparisons. -/
theorem tournament (ph : Phase c ls) (on : Enabled T sc u c.x) :
    (∀ q∈jobs ls, ∃ x : Sheet F P, q=task x ∧ ReadyClock sc u x ∧
      ∃ d, x.time sc=some d) ∧
    ((jobs ls).flatMap contests).length ≤ 5648*(grand u)^2*depth (6*grand u) := by
  obtain ⟨_,_,_,_,_,ch⟩ := ph.trace
  obtain ⟨cnt,sz,_,low,high⟩ := WordClockMin.schedule ph
  refine ⟨ticket ch on,Nat.le_trans (charge _ sz) ?_⟩
  have m := Nat.mul_le_mul_right (4*(6*grand u)) cnt
  have atLeast : 1≤depth (6*grand u) := by unfold depth;omega
  have e := Nat.le_mul_of_pos_right ((grand u)^2) atLeast
  simp only [Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm (grand u)] at m e high ⊢
  omega

#print axioms nativeContest
#print axioms tournament
end Alarm
end WordRAM.Native
