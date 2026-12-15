import WordAuditMark
namespace WordAudit.Nest
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen (tip)
open Reopen.Gauge (Docket)
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Ingest (dir bit)
open WordWide (lit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
variable {P:Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {w:Books P} {i j k l n b m d p q r N:Nat} {xs ys:List Nat}
    {ρ:Env b} {h a y s t:Mem b} {z:Int}


def event:=Cmd.loop .inner check pick
def list:=Cmd.both reset (.loop .outer tally event)
def fee (N:Nat):=314+187*N

theorem turn (v:Tabs h N w) (c:State ρ N k) (slot:atReg ρ .outer i)
    (key:w.cs[i]?=some j) (r:Record h N k w xs) (ord:w.cs=xs++j::ys)
    (d:Docket w) (mk:k∈w.cs) :
    ∃y q,Exec h ρ event y q ∧ Kept h y ∧
       Record y N k w (xs++[j]) ∧ q≤237+flag (asks w k j)*fee N:=by
  obtain ⟨p,observe,price⟩:=execute v c slot key mk r.cover d ord
  cases e:asks w k j
  · rw [e] at observe
    have no:Eval h ρ check (0:Nat) p:=observe
    refine ⟨h,_,.loop no .start,.id,⟨?_,?_⟩,by simp [flag];omega⟩
    · simpa [List.filter_append,e] using r.output
    intro t lt
    simpa [advance d mk ord,e] using r.cover _ lt
  rw [e] at observe
  have yes:Eval h ρ check (1:Nat) p:=observe
  have start:State (bind ρ .inner 0) N k:=⟨⟨c.one,c.neg,c.space⟩,c.width,c.parent⟩
  have idx:atReg (bind ρ .inner 0) .outer i:=slot
  obtain ⟨y,q,run,frame,mark,bill⟩:=append v start idx key r ord d mk e
  exact ⟨y,_,.loop yes (.step .start small_zero run),frame,mark,by simp [flag,fee];omega⟩

theorem sweep (v:Tabs h N w) (c:State ρ N k)
    (d:Docket w) (mk:k∈w.cs) (init:Record h N k w []) (hn:n≤w.cs.length):
    ∃y q,Steps h ρ .outer event n y q ∧ Kept h y ∧ Record y N k w (w.cs.take n) ∧
      q≤1+240*n+((w.cs.take n).filter (asks w k)).length*fee N := by
  induction n with
  | zero=>exact ⟨h,_,.start,.id,init,by simp⟩
  | succ i ih=>
    obtain ⟨a,q,run,frame,base,limit⟩:=ih (by omega)
    have le:i<w.cs.length:=hn
    have sm:Small b w.cs.length:=by
      have ok:Fits b w.cs.length:=by rw [←v.count];exact Subtype.property _
      exact ok
    have si:=sm.down (Nat.le_of_lt le)
    have state:State (bind ρ .outer i) N k:=⟨⟨c.one,c.neg,c.space⟩,c.width,c.parent⟩
    have slot:atReg (bind ρ .outer i) .outer i:=one_bound si
    have ord:= (List.take_append_drop i w.cs).symm
    rw [List.drop_eq_getElem_cons le] at ord
    obtain ⟨b,p,step,hold,next,price⟩:=turn (v.transport c.space frame) state slot
      (List.getElem?_eq_getElem le) base ord d mk
    rw [List.take_succ_eq_append_getElem le]
    refine ⟨b,_,.step run si step,frame.trans hold,next,?_⟩
    have one:([w.cs[i]].filter (asks w k)).length=flag (asks w k w.cs[i]):=by
      cases eq:asks w k w.cs[i] <;> simp [eq,flag]
    rw [List.filter_append,List.length_append,one,Nat.add_mul]
    omega

def budget (N keys cnt:Nat):=108+68*N+240*keys+cnt*fee N

theorem generate (v:Tabs h N w) (c:State ρ N k)
    (d:Docket w) (mk:k∈w.cs) :
    ∃y q,Exec h ρ list y q ∧ Kept h y ∧
      Output y (w.cs.reverse.filter (asks w k)).reverse ∧
      q≤budget N w.cs.length (w.cs.reverse.filter (asks w k)).length := by
  obtain ⟨a,p,run,stay,empty,le⟩:=clear c w h
  have next:=v.transport c.space stay
  have size:Eval a ρ tally w.cs.length 32:=by
    rw [←next.count]
    exact .load (c.literal 5 (by decide)) zero_read (c.literal 9 (by decide))
  obtain ⟨y,q,steps,frame,result,bill⟩:=sweep next c d mk empty (Nat.le_refl _)
  rw [List.take_length] at result bill
  rw [List.filter_reverse,List.reverse_reverse,List.length_reverse]
  exact ⟨y,_,.both run (.loop size steps),stay.trans frame,result.output,by unfold budget;omega⟩

#print axioms generate
end WordAudit.Nest
