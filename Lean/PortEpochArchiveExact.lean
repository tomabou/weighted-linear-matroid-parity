import PortGrowthPC
/-! The PC can actually invoke a registered normal birth, replay only the
computed sweep and enter a bounded continuation — no mutation ledger is supplied. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable
open PortChart (Cmd Runs)
open PortChart.Exit (Books Station)
open PortChart.Exit.Sweeper hiding run
open PortChart.Exit.Sweeper.Driver (price)
open PortClip (Circuit Encounter pending noted released issued action)
open PortBill (physical lines cost)
open PortPrefix (Book Certified Extends diff spent size)
open PortPulse (Archive)
open PortPulseRetire (retired)
open PortTracked (front back)
open PortNativePC (beginAt)
open PortPivot (Bid)
open PortRoster (Roster)
open PortChart (Labels)
open RollKernel (Recipe)
open StencilPort (header)
open TensorBlocks (Table)
open BoardCalendar (Log History)
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 7200

variable {F P L : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {t : Table} {f : Frontline F P} {w : Books P}
  {s : FiveStore.Store F} {v : Book F P} {archive : Archive} {q : Log F P}
  {A : L→Nat→F} {rs : List L} {E stock : List Nat} {r : PortRoster.Roster} {d : Bid} {S : Labels}
  {K i j R c deg : Nat} {x : Ctrl F P}
open PortGrowth (Filed Shift Steady)
open PortSeat (Locator Locked freshMask)
open PortGauge.Trim.Yard.Files.Repair (Registry Bounded)
open PortGauge.Trim.Yard (vault)
open PortChart.Exit.Reopen.Gauge.Stack (extend)
variable {k δ : Nat} {routes : Nat→List Nat} {y z : Ctrl F P}

open FiveStore (dense eval Store)
open StencilClipSpec (fresh preserve preserveCol)

theorem sweptZero {n l : Nat} {es : List Cue} {postS : Store F}
    (h : fresh (eval s) l l) (played : Plays n s es postS) :
    fresh (eval postS) l l := by
  induction played with
  | stop => exact h
  | @fire st mid last e rest legal hit _ ih =>
    apply ih
    rw [FiveStore.step_exact hit]
    obtain ⟨p,q⟩ := h
    cases a : e.column
    · simp only [Cue.code,StencilGraft.op,a,Bool.false_eq_true,if_false]
      constructor
      · intro j
        simp only [dense,FiveStore.rowCoeff,p,Field.div_eq_mul_inv]
        grind
      intro j
      simp only [dense,q]
      grind
    simp only [Cue.code,StencilGraft.op,a,if_true]
    constructor
    · intro j
      simp only [dense,p]
      grind
    intro j
    simp only [dense,FiveStore.colCoeff,q,Field.div_eq_mul_inv]
    grind

theorem arrearsZero {n l : Nat} {ds : List Nat} {postS : Store F}
    (h : Evict.Trace n s ds postS l) : eval postS=eval s := by
  induction h with
  | stop => rfl
  | next row col _ ih =>
    rw [ih,(FiveStoreBudget.tick_spec col).1,(FiveStoreBudget.tick_spec row).1]
    rfl

theorem fuseArchiveExact (a : Recipe .rect (2*K) (4*K+1)) (seed : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (start : Encounter a.tab u R d S v s x r q stock archive sc A rs E f w i j)
    (ready : Invoiced u v (pending u archive))
    (owns : ActiveClaims f.desk f.mark (v.log.edits.foldl FiveStoreLayout.record FiveStoreLayout.empty))
    (wide : 128≤header a.tab) (old : PortRole.Words u.n R x f.desk)
    (prices : PortRefresh.Prices a.tab u x f.desk) (signed : PortShadow.Signed u.n R x f.desk w)
    (reg : Registry x (physical u.n) R (vault u.n R) δ)
    (loc : Locator x u.n R) (locks : Locked x u.n R w routes)
    (extra : Cmd) (J : Nat)
    (Q : Nat→List Nat→Book F P→FiveStore.Store F→Ctrl F P→Prop)
    (exec : ∀k ys new out y,stock=k::ys→
      Birth a.tab u R d S new out x y r q ys archive sc A rs E f w i j k routes→
      ∃z,Runs sc u extra y z (J*physical u.n) ∧ Q k ys new out (jump z done))
    (pc : x.pc=beginAt a seed left) (hc : archiveMinimum a J≤c) (deg : Nat) :
    let program := archiveSite a seed left done right (PortScrub.cmd a.tab) extra
    ∃ k ys o pre b mid γ out,
      let new := sweptBook u (f.fuseAt i j (2*k) (2*k+1)) (retired (PortClip.append v o b) (released u f i j) γ)
      stock=k::ys ∧ FiveStoreBudget.credit o=1 ∧ FiveStoreBudget.tick (FiveBound.width u.n) s o=some (pre,b) ∧
      Evict.Trace (FiveBound.width u.n) pre (released u f i j) mid γ ∧
      size v<size new ∧
      (∀ l,2*k+1<l → StencilClipSpec.fresh (FiveStore.eval s) l l →
        StencilClipSpec.fresh (FiveStore.eval out) l l) ∧ PortNative.Step a ret (front a seed reject program)
        (back a seed reject ret program gap tail) sc u c deg v new
        (diff (spent u.n new) (spent u.n v)) x
        (fun y=>y.pc=done ∧ Q k ys new out y) := by
  intro program
  have short : minimum a≤c:=Nat.le_trans (Nat.le_add_right _ _) hc
  obtain ⟨k,ys,p,pre,b,mid,γ,y,size0,stem,press,tick,retire,cert,⟨_,circuit⟩,freshPrice,freshShadow,before,changed,recorded⟩ :=
    PortShadow.pressFilesRun a start wide old prices signed reg loc locks
  let o := action s q f i j k p
  let z := f.fuseAt i j (2*k) (2*k+1)
  let w₁ := w.fuse f i j (2*k) (2*k+1)
  let note := PortPulse.renameAt (lines u.m u.n) archive f.desk (f.desk.indexedFork i j)
  have one : FiveStoreBudget.credit o=1 := rfl
  have cert0 := start.linked.certified start.prepared.resident.old
  have high := start.prepared.loaded.stock.high
  have block := start.owners.slots.bounded
  rw [start.session.desk] at block high
  have fresh : f.desk.shelf.Fresh (f.desk.tag (f.desk.indexedFork i j) (2*k) (2*k+1)) := by
    have st := start.prepared.loaded.stock.toReady
    rw [size0] at st
    have live := (st.fresh (f.desk.indexedFork i j)).1
    rw [start.session.desk] at live
    exact live
  have calm := calmFresh start.phase start.clear start.hit start.same fresh
  have carry := foldedClaims (s:=s) (q:=q) (p:=p) (b:=b) (γ:=γ)
    start.phase start.clear start.hit start.same fresh (fun _ m=>block _ (high _ m)) owns
  have invoice := invoicedFold (b:=b) (γ:=γ) start ready one
  obtain ⟨ready2,path,progress,words,_,_⟩ := PortRole.current circuit
  obtain ⟨rOut,endStore,work,plays,endPrice,endShadow,after',quiet,end'⟩ :=
    PortShadow.repairFiles ready2 wide calm words freshPrice freshShadow
  have small := ready2.prepared.resident.buffer.small
  obtain ⟨billed,tail'',outOwn⟩ := payWindow ready2.phase.base plays invoice ready2.prepared.resident.old small carry
  obtain ⟨q',out,history,clear,role⟩ := end' billed
  have owners : ActiveClaims (sweep z).desk (sweep z).mark
      ((sweptBook u z (retired (PortClip.append v o b) (released u f i j) γ)).log.edits.foldl
        FiveStoreLayout.record FiveStoreLayout.empty) :=
    outOwn.pass (doneOnce ready2.phase.base calm).1
  have outState : SweepReturn a.tab u R d S _ endStore rOut _ q ys note sc A rs E (sweep z) w₁ :=
    ⟨⟨q',out,path.thenDo history⟩,clear,role,owners,tail''⟩
  have paid : (deck z (order z)).length=0 ∨ price a.tab (FiveBound.width u.n) (deck z (order z)).length≤
      cost (diff (spent u.n (sweptBook u z (retired (PortClip.append v o b) (released u f i j) γ)))
        (spent u.n (retired (PortClip.append v o b) (released u f i j) γ)))
        (PortResidual.tariff a c deg u.n) := by
    by_cases h : deck z (order z)=[]
    · exact .inl (by simp [h])
    right
    have margin : StencilShearLoop.factor a.tab≤c := Nat.le_trans (Nat.le_max_right _ _) short
    have hn := Nat.lt_of_lt_of_le start.prepared.loaded.space.legal.1 start.prepared.loaded.space.legal.2
    have bound := billed.tariff a.tab c deg (StencilRepeat.fee a (physical u.n)) hn margin h
    let bill := diff (spent u.n (sweptBook u z (retired (PortClip.append v o b) (released u f i j) γ)))
      (spent u.n (retired (PortClip.append v o b) (released u f i j) γ))
    change price a.tab (FiveBound.width u.n) (deck z (order z)).length ≤
      cost bill (PortFuel.prices u.n c deg (StencilRepeat.fee a (physical u.n))) at bound
    change _ ≤ cost bill (PortResidual.tariff a c deg u.n)
    rw [PortResidual.tariff,PortDispatchSteps.split]
    unfold PortDispatchLedger.kernel
    exact Nat.le_trans bound (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hn := Nat.lt_of_lt_of_le start.prepared.loaded.space.legal.1 start.prepared.loaded.space.legal.2
  have dir:=(start.clear.structural start.phase start.hit start.same).1
  have branch:=stem
  change q.desk.s.before (f.desk.indexedFork i j)=some p at branch
  rw [start.session.desk] at branch
  have armed : Birth a.tab u R d S _ endStore x rOut r q ys archive sc A rs E f w i j k routes :=
    ⟨endPrice,endShadow,before.trans after',changed.thenDo quiet,recorded.transfer quiet,
      dir,⟨p,branch⟩,(doneOnce ready2.phase.base calm).1.structural.2.1,outState⟩
  obtain ⟨last,hExec,ok⟩:=exec _ _ _ _ _ size0 armed
  obtain ⟨newSize,step⟩ := archiveRepair a seed (PortScrub.cmd a.tab) extra
    reject ret done left right gap tail
    cert0 cert billed.certified billed.extends0 pc press (deck z (order z)).length work J hExec one hn hc deg paid
    (post:=fun y=>y.pc=done ∧ Q k ys _ endStore y) ⟨rfl,ok⟩
  refine ⟨k,ys,o,pre,b,mid,γ,endStore,size0,one,tick,retire,newSize,?_,step⟩
  intro l hi e
  apply sweptZero _ plays
  rw [arrearsZero retire,(FiveStoreBudget.tick_spec tick).1]
  unfold PortClip.action PortClip.edit PortClip.key
  split
  · exact ⟨preserve e.1 (show l≠2*k by omega),preserveCol e.2 (show l≠2*k+1 by omega)⟩
  exact ⟨preserve e.1 (show l≠2*k+1 by omega),preserveCol e.2 (show l≠2*k by omega)⟩

#print axioms fuseArchiveExact

end PortCue

