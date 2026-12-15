import WordFieldContactCardLoop
import WordFieldContactDeckGates
import WordFieldContactCardLedger
namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src Found Plan)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
open WordRAM.Native.Low32.Flat (fromCut)
open WordRAM.FieldCPU.DonorScan.Deck (read)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (Source Stable loader loaderLength)
open WordBootGate (save ownEnv)
open WordBootAuxCPU (atPC jumpAt)
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (Reach contactAt)
open PortBill (physical)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false

def fee (N : Nat) := 2167+193*N

def FileHeld (H Z : File b) : Prop :=
  Z.main=H.main ∧ Z.aux=H.aux ∧
    ∀ r : Reg, r ≠ .outer → r ≠ .hit → r ≠ .inner → Z.env r=H.env r

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {X : Ctrl F P} {b f n J M E A p base j : Nat}
  {H : File b} {C : Codec F f} {c : Cursor sc u} {T : TensorBlocks.Table}

structure Actual (c : Cursor sc u) (H : File b) : Prop where
  plan : Plan H.env c
  found : Found H.main c
  copied : ∀i<physical u.n,get H.main .gram 31 CopyMap.slot i=((src c).ledger.copied (src c).front.desk.vacant i:Int)+1
  room : ∀i<physical u.n,(src c).ledger.copied (src c).front.desk.vacant i<physical u.n
  cut : ∀k∈(src c).board.old++(src c).board.new,∀i<physical u.n,get H.main .gram 7 k (i+1)=
      FlagBank.bit ((src c).ledger.sets k i)

theorem Actual.keep {Z : File b} (a : Actual c H) (same : FileHeld H Z) : Actual c Z := by
  rcases same with ⟨bank,aux,e⟩
  have old := a.plan
  refine ⟨⟨⟨?_,?_,old.space⟩,?_,?_,old.wide⟩,?_,?_,a.room,?_⟩
  · simpa only [atReg,e .labels (by decide) (by decide) (by decide)] using old.one
  · simpa only [atReg,e .scale (by decide) (by decide) (by decide)] using old.neg
  · simpa only [atReg,e .ti (by decide) (by decide) (by decide)] using old.size
  · simpa only [atReg,e .tj (by decide) (by decide) (by decide)] using old.cuts
  · rw [bank];exact a.found
  · rw [bank];exact a.copied
  rw [bank];exact a.cut

theorem loopLastCode (front back : List Code) :
    (loopImage front back maskE).getD (headPC (stub front)+14) (.ordinary .abort)=
      .ordinary (.jump front.length) := by
  let lead:=afterCard (stub front)++loader maskE (headPC (stub front))
  have le : lead.length=headPC (stub front)+14 := by simp [lead,headLen,loaderLength]
  have eq:loopImage front back maskE=lead++(.ordinary (.jump front.length))::back := by
    simp only [loopImage,cardImage,lead,List.append_assoc]
  rw [eq,←le]
  simp [List.getD]

theorem lap (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach T sc u (contactAt c).x) (contact : (src c).Contact sc u)
    (data : Actual c H) (hj : j<count c)
    (start : Start (loopImage front back maskE) u (jump X front.length) n)
    (pc : loopAfter front≤n) (word : Small b (n+fee (physical u.n))) (low : 37≤J)
    (cursor : X.index 25=j+1) (dst : X.index 24=J) (ptr : X.index 30=p)
    (scratch : X.index 35=M) (addr : X.index 27=base) (blank : X.index 29=0)
    (width : X.index 36=physical u.n)
    (above : M+physical u.n≤J) (before : J+7≤E) (endpoints : E<p ∧ p+physical u.n≤A)
    (ptrFit : Small b (p+physical u.n)) :
    ∃Y B q,Run C ⟨image b C u,weights⟩ (loopImage front back maskE)
        (state C H (jump X front.length)) (.step (state C B (jump Y front.length))) q ∧
      q≤fee (physical u.n) ∧ Start (loopImage front back maskE) u (jump Y front.length) (n+q) ∧
      Y.index 25=j ∧ Y.index 24=J+7 ∧ Y.index 30=p+physical u.n ∧
      Made (physical u.n) M A E Y J p ((src c).board.active (fromCut c j)) ∧
      (∀i,(i<30∨34<i)→i≠24→i≠25→(i<J∨J+7≤i)→(i<p∨p+physical u.n≤i)→Y.index i=X.index i) ∧
      Y.field=X.field ∧ Y.value=X.value ∧ Y.result=X.result ∧ FileHeld H B := by
  let prog:=loopImage front back maskE
  let σ:=lower b C X
  let Z:=save (save H .outer j) .hit 0
  let N:=physical u.n
  have fit : Small b n := word.down (by unfold fee;omega)
  have sm : Small b 66 := data.plan.space
  have hpc : front.length+4≤n := by
    unfold loopAfter headPC at pc
    rw [fieldsLen,stubLen] at pc
    omega
  have rd (i : Nat) (l : i≤66) : read σ i=X.index i := DonorScan.stateIndex C (sm.down l) (fit.down (start.moves.2 _))
  obtain ⟨pre,at25,ix,mem,out⟩:=
    readNext (C:=C) (I:=⟨image b C u,weights⟩) (σ:=σ) (H:=H) (front:=front) (back:=back)
      maskE (fit.down hpc) sm ((rd 25 (by decide)).trans cursor) ((rd 29 (by decide)).trans blank)
  let τ:=WordBootCursor.write σ 25 j
  let S:=Alumni.reload X τ
  have change0 : Alumni.Changes σ τ p N := ⟨fun i si low _=>ix _ si (by omega),mem,out⟩
  obtain ⟨step,st⟩:=Alumni.reloadRun start (show (stub front).length≤n by rw [stubLen];exact hpc) pre change0
  have stable (i : Nat) (ne : i≠25) : S.index i=X.index i := by
    by_cases si:Small b i
    · rw [Alumni.reload_eq _ _ si,ix _ si ne]
      exact DonorScan.stateIndex C si (fit.down (start.moves.2 i))
    exact ite_eq_right si
  have HZ : FileHeld H Z := ⟨rfl,rfl,fun r a b _=>by simp [Z,save,bind,a,b]⟩
  have actual := data.keep HZ
  have jm : Small b j := data.plan.cuts.small.down (by omega)
  have selected : atReg Z.env .outer j := ownEnv H .outer (nat_fits jm)
  have m : fromCut c j∈(src c).board.old++(src c).board.new := by
    rw [←exactDeck c,←nextSlot c (count c) hj]
    exact List.getElem_mem _
  have sector := gateZone contact hj
  have wds := archiveWords actual.plan selected hj actual.found legal re actual.copied actual.room
    (actual.cut _ m) sector
  obtain ⟨tip,bud,mode⟩:=wds
  have row := rawPair actual.plan selected hj actual.found legal re
  have legalRange : ((src c).board.active (fromCut c j)).row<N ∧ ((src c).board.active (fromCut c j)).col<N :=
    ⟨row.1.choose_spec.2.2,row.2.choose_spec.2.2⟩
  have mask := maskFromArchive actual.plan selected hj actual.found actual.copied actual.room (actual.cut _ m) sector
  have starts : Start (cardImage (stub front) (.ordinary (.jump front.length)::back) maskE)
      u (jump S (stub front).length) (n+8) := st
  have format : Small b (n+8+2153+26*N) := word.down (by unfold fee;omega)
  obtain ⟨Y,B,k,write,bill,ended,at24,at30,pointer,bare,polish,keep,fld,vals,res,env⟩:=
    once sc (X:=S) (H:=Z) weights (stub front) (.ordinary (.jump front.length)::back) maskE 150 starts
      (by unfold loopAfter at pc;omega) format sm actual.plan.wide low
      ((stable 24 (by decide)).trans dst) ((stable 30 (by decide)).trans ptr) ((stable 35 (by decide)).trans scratch)
      ((stable 27 (by decide)).trans addr) ((stable 29 (by decide)).trans blank) ((stable 36 (by decide)).trans width)
      legalRange mask actual.plan.neg (by simp [Z,save,bind]) tip bud mode above before endpoints ptrFit
  have ret:=jumpAt (C:=C) (I:=⟨image b C u,weights⟩) (σ:=lower b C Y) (H:=B)
    (dest:=front.length) (fit.down (by unfold loopAfter at pc;omega)) (loopLastCode front back)
  have tail : Run C ⟨image b C u,weights⟩ prog (state C B (jump Y (headPC (stub front)+14)))
    (.step (state C B (jump Y front.length))) 1 := .one ret
  have now : S.index 25=j := (Alumni.reload_eq _ _ (sm.down (by decide))).trans at25
  have inv : Y.index 25=j := (keep _ (.inl (by decide)) (by decide) (.inl (by omega)) (.inl (by omega))).trans now
  refine ⟨Y,B,8+(k+1),step.append (write.append tail),by unfold fee;omega,?_,inv,at24,at30,
    ⟨bare,polish,pointer⟩,?_,fld,vals,res,?_⟩
  · refine ⟨⟨by change front.length≤n+(8+(k+1));omega,
        fun i=>Nat.le_trans (ended.moves.2 i) (by omega)⟩,
      Nat.le_trans ended.prog (by omega),Nat.le_trans ended.rows (by omega),
      Nat.le_trans ended.pairs (by omega),Nat.le_trans ended.columns (by omega)⟩
  · exact fun i v a b off no=>(keep _ v a off no).trans (stable _ b)
  exact ⟨env.1.symm.trans HZ.1,env.2.1.symm.trans HZ.2.1,
    fun r a b d=>(env.2.2 r d b).symm.trans (HZ.2.2 r a b d)⟩

#print axioms lap
end WordRAM.FieldCPU.ContactSeed.CardWords
