import PortIndexPacketAll
import PortIndexExtractGap

/-! Preserve the untouched interval between the final clone and the stack. -/
namespace PortIndexPacketAll
open PortIndexPacket (program score scoreRun stored_extract deadline price)
open Lean.Grind PortChart ParityCode ParityMachine
open FiveScanIndex (Tree extract depth)
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered)
open ParityPrice (Lex)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem runWithFrameGap {t : Tree Nat Nat} {cutoff k : Nat} {f : Nat → Nat}
    (sender : Nat) (direct : Bool) (en : Entered cutoff k f t [] x)
    (good : FiveScanIndex.Good f t) (alloc : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+4*depth t≤x.index 87) (ptr : 100≤sender) (inArena : sender<cutoff)
    (source : 100≤x.index sender) :
    ∃ y, Runs sc u (program sender direct) x y (80*depth t+16) ∧
      y.index 83=(extract f k t).1.getD 0 ∧
      (∃ more≤4*depth t, y.index 60=cutoff+more ∧
        Resident (cutoff+more) f y.index (extract f k t).2 (y.index 86)) ∧
      (∀ j, (extract f k t).1=some j → PortIndexThreshold.limit y=deadline x (x.index sender) j direct) ∧
      (∀ i, i<50 ∨ 100≤i ∧ (i<cutoff ∨ x.index 87+2*depth t≤i ∨ cutoff+4*depth t≤i ∧ i<x.index 87) → y.index i=x.index i) ∧
      (∀ i, i≠8 → i≠9 → y.value i=x.value i) ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨a,run,received,space,back,frame,val,field,res,outside⟩ :=
    PortIndexExtractAll.runGap (sc:=sc) (u:=u) en alloc top room
  have broad (i : Nat) (guarded : i<50 ∨ 100≤i ∧ (i<cutoff ∨ x.index 87+2*depth t≤i ∨ cutoff+4*depth t≤i ∧ i<x.index 87)) :
      a.index i=x.index i := by
    rcases guarded with low|⟨hi,l|r|m⟩
    · exact outside _ (by omega)
    · exact frame i hi (.inl l)
    · exact outside _ (by omega)
    · exact frame i hi (.inr m)
  obtain ⟨more,cap,ar,tail⟩ := space
  let b := after sc a [.lit 65 0]
  have keep (i : Nat) (ne : i≠65) : b.index i=a.index i := by simp [b,after,act,setI,put,ne]
  have zero : b.index 65=0 := by simp [b,after,act,setI,put]
  have command := run.seq (straight sc u a [.lit 65 0])
  have st : Resident (cutoff+more) f b.index (extract f k t).2 (b.index 86) := by
    rw [keep _ (by decide)]
    exact tail.transport (fun i lo _ => keep i (by omega))
  have tag := (keep 83 (by decide)).trans received
  cases win : (extract f k t).1 with
  | none =>
    have here : test b (.le 83 65) := by simp [test,tag,win,zero]
    refine ⟨b,(command.seq (Runs.yes here (Runs.skip sc u b) (score sender direct))).mono (by simp <;> omega),
      by simp [tag,win],⟨more,cap,(keep _ (by decide)).trans ar,by simpa [win] using! st⟩,?_,
      (fun i safe => (keep _ (by omega)).trans (broad i safe)),
      (fun i _ _ => congrFun val i),field,res⟩
    intro j impossible
    contradiction
  | some j =>
    have orig : j∈FiveScanIndex.items t := by
      have eq := (FiveScanIndex.popped f k good).2.1
      rw [win] at eq
      have m : j∈FiveScanIndex.remaining f k t := by
        cases candidates : FiveScanIndex.remaining f k t with
        | nil => simp [candidates] at eq
        | cons v vs =>
          have e : j=v := by simpa [candidates] using! eq
          simp [candidates,e]
      exact (List.mem_filter.mp m).1
    have ⟨lo,lim⟩ := stored_extract en.cur orig
    have exactPtr : b.index 83=j := by simpa [win] using! tag
    have no : ¬test b (.le 83 65) := by simp [test,exactPtr,zero];omega
    have xsrc : b.index sender=x.index sender := (keep _ (by omega)).trans (frame _ ptr (.inl inArena))
    obtain ⟨y,travel,cost,mem,ym,yf,yr⟩ :=
      scoreRun (sc:=sc) (u:=u) (x:=b) sender direct ptr (by rwa [xsrc]) (by rwa [exactPtr])
    refine ⟨y,(command.seq (Runs.no no travel skip)).mono (by simp <;> omega),?_,?_,?_,
      (fun i safe => (mem i (by simp; omega)).trans ((keep i (by omega)).trans (broad i safe))),
      (fun i a b => (ym i a b).trans (congrFun val i)),yf.trans field,yr.trans res⟩
    · rw [mem _ (by decide),exactPtr];rfl
    · refine ⟨more,cap,?_,?_⟩
      · rw [mem _ (by decide),keep _ (by decide),ar]
      · rw [mem _ (by decide)]
        exact st.transport (fun i hi _ => mem _ (by simp <;> omega))
    · intro label h
      have e : label=j := Option.some.inj h.symm
      subst label
      have vb : b.value=x.value := val
      simpa [deadline,price,xsrc,exactPtr,vb] using! cost

#print axioms runWithFrameGap

end PortIndexPacketAll
