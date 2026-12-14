import PortShadowPaid

/-! The whole PC-placed ordinary normal and its synchronous sweep
return the exact physical endpoint prices for the next charged scan. -/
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

theorem fuseCreditedPC (a : Recipe .rect (2*K) (4*K+1)) (seed : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (start : Encounter a.tab u R d S v s x r q stock archive sc A rs E f w i j)
    (ready : Invoiced u v (pending u archive))
    (owns : ActiveClaims f.desk f.mark (v.log.edits.foldl FiveStoreLayout.record FiveStoreLayout.empty))
    (wide : 128≤header a.tab) (old : PortRole.Words u.n R x f.desk)
    (prices : PortRefresh.Prices a.tab u x f.desk) (signed : PortShadow.Signed u.n R x f.desk w)
    (pc : x.pc=beginAt a seed left) (hc : minimum a≤c) (deg : Nat) :
    let program := signedSite a seed left done right (PortScrub.cmd a.tab)
    ∃ k ys o pre b mid γ out,
      let new := sweptBook u (f.fuseAt i j (2*k) (2*k+1)) (retired (PortClip.append v o b) (released u f i j) γ)
      stock=k::ys ∧ FiveStoreBudget.credit o=1 ∧ FiveStoreBudget.tick (FiveBound.width u.n) s o=some (pre,b) ∧
      Evict.Trace (FiveBound.width u.n) pre (released u f i j) mid γ ∧
      size v<size new ∧ PortNative.Step a ret (front a seed reject program)
        (back a seed reject ret program gap tail) sc u c deg v new
        (diff (spent u.n new) (spent u.n v)) x
        (fun y=>y.pc=done ∧ PortRefresh.Prices a.tab u y (sweep (f.fuseAt i j (2*k) (2*k+1))).desk ∧
          PortShadow.Signed u.n R y (sweep (f.fuseAt i j (2*k) (2*k+1))).desk
            (w.fuse f i j (2*k) (2*k+1)) ∧ PortShadow.Static u.n R x y ∧
          SweepReturn a.tab u R d S new out y (PortClip.painted q f i j k r) q ys
          (PortPulse.renameAt (lines u.m u.n) archive f.desk (f.desk.indexedFork i j))
          sc A rs E (sweep (f.fuseAt i j (2*k) (2*k+1))) (w.fuse f i j (2*k) (2*k+1))) := by
  intro program
  have cap : PortArmPay.minimum a≤c := by
    have := Nat.le_trans (Nat.le_max_left _ _) hc
    omega
  obtain ⟨k,ys,p,pre,b,mid,γ,y,size0,stem,press,tick,retire,cert,⟨_,circuit⟩,freshPrice,freshShadow,before⟩ :=
    PortShadow.pressRun a start wide old prices signed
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
  obtain ⟨rOut,endStore,work,plays,endPrice,endShadow,after',end'⟩ :=
    PortShadow.repair ready2 wide calm words freshPrice freshShadow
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
    have margin : StencilShearLoop.factor a.tab≤c := Nat.le_trans (Nat.le_max_right _ _) hc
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
  obtain ⟨newSize,step⟩ := signedRepair a seed (PortScrub.cmd a.tab) reject ret done left right gap tail
    cert0 cert billed.certified billed.extends0 pc press (deck z (order z)).length work one hn hc deg paid
    (post:=fun y=>y.pc=done ∧ PortRefresh.Prices a.tab u y (sweep z).desk ∧
      PortShadow.Signed u.n R y (sweep z).desk w₁ ∧ PortShadow.Static u.n R x y ∧
      SweepReturn a.tab u R d S _ endStore y _ q ys note sc A rs E
      (sweep z) w₁) ⟨rfl,endPrice,endShadow,before.trans after',PortScrub.relocate done outState⟩
  exact ⟨k,ys,o,pre,b,mid,γ,endStore,size0,one,tick,retire,newSize,step⟩

#print axioms fuseCreditedPC

end PortCue
