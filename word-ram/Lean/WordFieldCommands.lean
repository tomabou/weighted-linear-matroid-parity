import WordFieldBatch
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
open WordOrbit
open PortChart.Exit.Chronicle (reward dust tileRequest removals)
open PortChart.Exit.RoundState.Rotor
open PortLedger (Record)
open WordAudit (Issued Tick)
variable {x y₀ z₀ : Sheet F P} {a : Ready sc u x} {bill : Bill} {D E G : Record}
  {ticket : Tick F P} {ts : List (Tick F P)} {ls : List (Invoice F P)} {bs : List Bill}


open WordRAM.Native (eventSlots)
variable {sl : Slip} {δ : Lex P}

variable {xs : List Nat} {N : Nat}
theorem cueOK (v : Visit sc u w s i z) (h : Model s name top S) (e : stage s i=some r)
    (lo : top≤N) : Gate.Command P N S ((rename name (card s i r)).code F) := by
  obtain ⟨⟨plus,pr,key⟩,_⟩:=stageEq.mp e
  have st:=v.beforeStation
  have a:=st.armed.ready.live
  have hd : live s (s.desk.s.entry i) := (st.escrow.marks _ _ key).1
  have hi : live s i := a.live plus
  have hr : live s r := a.live (a.book.parent _ _ plus pr).1
  exact .shear (axisCol s i) (Nat.lt_of_lt_of_le (h.lt _ hd) lo)
    (Nat.lt_of_lt_of_le (h.lt _ hr) lo) (Nat.lt_of_lt_of_le (h.lt _ hi) lo)

theorem scanBatch (p : Pass sc u w s xs z) (h : Model s name top S) (b : Nat) (lo : top≤N) :
    ∃ T,Counted b S T (code F name (deck s xs)) 0 (2*xs.length) ∧ Gate.Batch P N b S (code F name (deck s xs)) T ∧ Model z name top T := by
  induction p generalizing S with
  | stop => exact ⟨_,Counted.nil _ _,.stop _,h⟩
  | @more s y z i xs v trail ih =>
    rw [deck]
    cases e : stage s i with
    | none =>
      have eq := v.missed e
      subst y
      obtain ⟨T,done,g,post⟩:=ih h
      exact ⟨T,done.le (Nat.le_refl _) (by rw [List.length_cons];omega),g,post⟩
    | some r =>
      obtain ⟨U,do1,post1⟩:=issue v h e b
      obtain ⟨T,do2,g,post⟩:=ih post1
      rw [deckEq v.structural.1 v.structural.2.1] at do2 g
      have cmd:=Gate.Batch.one (cueOK v h e lo) do1
      exact ⟨T,(do1.plus do2).le (Nat.le_refl _) (by rw [List.length_cons];omega),cmd.app g,post⟩

theorem passBatch (p : Pass sc u w s (order s) z) (h : Model s name top S) (b : Nat) (lo : top≤N) :
    ∃ T,Counted b S T (code F name (deck s (order s))) 0 (2*s.width) ∧ Gate.Batch P N b S (code F name (deck s (order s))) T ∧ Model z name top T := by
  simpa only [order,List.length_mergeSort,Frontline.width] using scanBatch p h b lo


theorem releaseBatch {next : Nat→Nat} {high : Nat}
    (opn : MaskOpening s z i j d k) (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (nz : s.desk.shelf.M i j≠0) (md : live s d)
    (a : Agree s z name next top high) (sz : high≤N) (b : Nat) :
    ∃ es T,Counted b S T es (4+2*k) 0 ∧ Gate.Batch P N b S es T ∧ Model z next high T := by
  obtain ⟨y,p,lost,sp,here,both,del,post,able,donors,bound⟩:=opn
  have subset (l : Nat) (m : live y l) : live s l:=((here l).mp m).1
  have hold : Agree s y name name top top :=
    ⟨⟨fun i m=>h.lt _ (subset i m),fun i j m n=>h.inj _ _ (subset i m) (subset j n)⟩,
      Nat.le_refl _,fun _ _ _=>rfl,fun i no m=>False.elim (no (subset i m))⟩
  have switch : Agree y z name next top high :=
    ⟨a.toIndexed,a.ge,fun i m n=>a.keep _ (subset i m) n,
      fun i no n=>a.new _ (fun e=>no (both i n e)) n⟩
  obtain ⟨_,U,bare,cmd,mid⟩:=Gate.changeBatch h v hold del
    (.inr ⟨⟨nz,fun q=>by contradiction⟩,Painter.release _ _ _ _⟩) (by simpa using md) (Nat.le_trans a.ge sz) b
  obtain ⟨_,T,hot,cmd',final⟩:=Gate.changeBatch mid sp switch post able donors sz b
  exact ⟨_,T,(bare.plus hot).le (by rw [List.length_cons,List.length_nil];omega) (Nat.le_refl _),
    cmd.app cmd',final⟩

def LocalPlan (x y : Sheet F P) (name : Nat→Nat) (top : Nat) (S : Store F)
    (inv : Invoice F P) (b N : Nat) :=
  ∃ es T,Counted b S T es (4*eventSlots inv) (2*x.line.width) ∧ Gate.Batch P N b S es T ∧
    Model y.line (advance x y name top) (top+(fresh x y).length) T

theorem ordinaryBatch (act : Gate.One x.line y₀.line D E)
    (v : x.line.desk.shelf.Sparse) (h : Model x.line name top S)
    (sz : top+(fresh x y₀).length≤N) (price : reward E≤reward D+2*sl.hide.length+2) :
    LocalPlan x y₀ name top S ⟨sl,ticket,δ⟩ b N := by
  obtain ⟨p,ds,c,able,donors,cost⟩:=act
  obtain ⟨_,T,yes,cmd,endAt⟩ := Gate.changeBatch h v (link (toFits h)) c able donors sz b
  exact ⟨_,T,yes.le (by simp only [eventSlots];omega) (Nat.zero_le _),cmd,endAt⟩

theorem plan (p : Debit a D y₀ E bill) (issue : Issued u x bill D E ticket)
    (log : Actual sc u x y₀ bill sl)
    (h : Model x.line name top S) (b : Nat) (δ : Lex P) (sz : top+(fresh x y₀).length≤N) :
    LocalPlan x y₀ name top S ⟨sl,ticket,δ⟩ b N := by
  have st:=a.state.mounted.st
  have v:=st.armed.ready.live.sparse
  have lo : top≤N:=by omega
  have fits:=toFits h
  have memo:=log.2.2
  cases p.event with
  | edit selected paid =>
    simp only [Bill.edit,ite_true] at memo
    exact ordinaryBatch (Gate.oneEdit st selected paid) v h sz (blotCost paid memo.2)
  | join hit same fr paid =>
    simp only [Bill.edit,ite_true] at memo
    exact ordinaryBatch (Gate.oneJoin st hit same fr paid) v h sz (blotCost paid memo.2)
  | rise no hit => exact ordinaryBatch (D:=D) (E:=D) ⟨_,_,rise _ _ _,.inl rfl,by simp,by simp⟩ v h sz (by omega)
  | @pulse δ closed trail clean pay =>
    obtain ⟨T,done,cmd,et⟩:=passBatch trail h b lo
    let y:=x.pre.shift δ
    have ax : y.line.desk.shelf.axes=x.pre.line.desk.shelf.axes := rfl
    have same : y.line.desk.shelf.axes=x.line.desk.shelf.axes := trail.structural.2.2.2.1
    have eq (i : Nat) (m : live y.line i) : advance x y name top i=name i :=
      atOld _ _ _ (by change i∈axes x;unfold axes;rw [←same];exact m)
    refine ⟨_,T,done.le (Nat.zero_le _) (Nat.le_refl _),cmd,?_⟩
    change Model y.line (advance x y name top) _ _
    refine ⟨(link (y:=y) fits).toIndexed,?_,fun i j q=>et.blank _ _ (by omega),?_⟩
    · intro i m j n
      rw [eq _ m,eq _ n];exact et.eq _ m _ n
    apply et.own.mono
    rintro i d ⟨j,k,m,n,rfl,rfl,c⟩
    exact ⟨j,k,m,n,eq _ m,eq _ n,c⟩
  | @release δ l q t d k E closed trail clean same names evt cap old paid =>
    obtain ⟨T,done,cmd,et⟩:=passBatch trail h b lo
    obtain ⟨nz,opening⟩:=old.fieldMask evt same names
    have units : ticket.units=(tileRequest u x.pre.line x.pre.book x.pre.routes x.pre.pages k).units := by
      rcases issue.origin with ⟨_,off⟩|⟨j,δ',eq,_,win,_⟩
      · contradiction
      have jk : j=k := Option.some.inj (win.symm.trans old.selected)
      subst j;rw [eq];rfl
    let y:=a.spent closed l δ t q
    have sameAxes : axes x.pre=axes x := trail.structural.2.2.2.1
    have agree:=link (y:=y) fits
    have shift : Agree x.pre.line y.line name (advance x y name top) top
        (top+(fresh x y).length) := by
      refine ⟨agree.toIndexed,agree.ge,?_,?_⟩
      · intro i m;apply agree.keep;change i∈axes x;rw [←sameAxes];exact m
      intro i n;apply agree.new;change i∉axes x;rw [←sameAxes];exact n
    have sta:=(a.before closed).state.mounted.st
    obtain ⟨ops,U,applyOp,cmd2,post⟩:=releaseBatch opening et sta.armed.ready.live.sparse nz
      (sta.escrow.toNetwork.stalk old.mature.1).1 shift sz b
    exact ⟨_,U,(done.plus applyOp).le (by simp only [eventSlots,units];omega)
      (Nat.le_refl _),cmd.app cmd2,post⟩



#print axioms plan
end WordField
