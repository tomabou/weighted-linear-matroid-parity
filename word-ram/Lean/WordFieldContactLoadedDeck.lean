import WordFieldContactDeckImage
import WordFieldContactActualJoin
import WordFieldContactResidentJoin
import WordFieldContactDeckCharge
import WordGaugeLayoutLaunch

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Layout (Loaded Point)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag (CopyKeeps)
open WordRAM.FieldCPU.DonorScan.Deck (read)
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv sameEnv)
open WordRelative.Source (Reach contactAt)
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortBill (physical)
open PortClip (Live)
open StencilPort (header)
open StencilStartup (directory)
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {X : Ctrl F P} {b f n : Nat}
  {H A₀ : File b} {C : Codec F f} {c : Cursor sc u} {t : TensorBlocks.Table}

theorem loadedDeck (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach t sc u (contactAt c).x) (contact : (src c).Contact sc u)
    (loaded : Alumni.Flag.Layout.Loaded t c X) (point : Alumni.Flag.Layout.Point X.index t c)
    (plan : Alumni.Plan H.env c) (found : Alumni.Found H.main c)
    (old : Low32.Chrono.Index A₀.main (physical u.n) (src c).ledger)
    (history : CopyMap.History A₀.main (src c).ledger (physical u.n))
    (same : ∀i j,get H.main .gram 7 i j=get A₀.main .gram 7 i j)
    (copy : ∀i<physical u.n,get H.main .gram 7 (physical u.n+1) i=
      ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1)
    (axes : (rack (src c).board).rows.length+(rack (src c).board).cols.length≤physical u.n)
    (area : (region t u (src c)).A≤X.index (header t+1))
    (dim : X.index (header t)=physical u.n)
    (nHead : loopAfter (beforeDeck t front)+1≤n)
    (start : Start (afterDeck t front back) u (jump X front.length) n)
    (space : Small b (n+(13+99*physical u.n)+3+count c*fee (physical u.n)))
    (high : Small b (physical u.n+1)) :
    ∃Y B q,Run C ⟨image b C u,weights⟩ (afterDeck t front back)
      (state C H (jump X front.length)) (.step (state C B (jump Y (loopAfter (beforeDeck t front)+1)))) q ∧
      q≤20+99*physical u.n+count c*fee (physical u.n) ∧
      Start (afterDeck t front back) u (jump Y (loopAfter (beforeDeck t front)+1)) (n+q) ∧
      Formed t u (src c) Y ∧ CopyKeeps H B ∧
      (∀i,(i<30∨34<i)→i≠24→i≠25→(i<(region t u (src c)).B∨(region t u (src c)).E≤i)→
        (i<(region t u (src c)).R∨(region t u (src c)).R+physical u.n*((src c).board.old++(src c).board.new).length≤i)→
        Y.index i=X.index i) ∧ Y.field=X.field ∧ Y.value=X.value ∧ Y.result=X.result := by
  let N:=physical u.n
  let z:=region t u (src c)
  let P:=beforeDeck t front
  let suf:=[Code.compute false .hit (.reg .seen)]++back
  let prog:=afterDeck t front back
  let σ:=lower b C X
  have fit:Small b n:=space.down (by omega)
  have bound (i : Nat) (m : i≤4) : Small b (front.length+i) := fit.down (by
    have num:=nHead;unfold loopAfter headPC at num;rw [fieldsLen,stubLen,beforeDeckLen] at num;omega)
  have hh : 36<header t := by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have hn : Small b (header t) := fit.down (by
    have a : header t≤z.A := by
      unfold z region
      dsimp
      rw [PortGauge.Reroll.controlEq]
      omega
    exact (a.trans area).trans (start.moves.2 _))
  have phys : labelAt σ (.reg (header t))=N := (DonorScan.stateIndex C hn (fit.down (start.moves.2 _))).trans dim
  obtain ⟨trail,split⟩:=beforeStub t front back
  have codeEq : prog=front++CopyMap.close (header t)++([.compute false .seen (.reg .hit)]++trail) := by
    unfold prog
    rw [split,beforeDeck]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have loc : DonorScan.Deck.Site prog b front.length (CopyMap.close (header t)) :=
    ⟨bound 3 (by decide),by rw [codeEq];exact WordBootCell.embedded _ _ _⟩
  obtain ⟨F',lift,copied,ret,aux,env⟩:=CopyMap.recover (C:=C) (I:=⟨image b C u,weights⟩) (σ:=σ)
    loc plan.toConst phys high copy
  let stash:=save F' .seen (H.env .hit).val
  have eqHit : F'.env .hit=H.env .hit := env _ (by decide) (by decide)
  have hz : atReg F'.env .hit (H.env .hit).val := by unfold atReg;rw [eqHit]
  have hv : Fits b (H.env .hit).val := (H.env .hit).property
  have instStash : prog.getD (front.length+3) (.ordinary .abort)=.compute false .seen (.reg .hit) := by
    rw [codeEq]
    have h : (front++CopyMap.close (header t)).length=front.length+3 := by simp [CopyMap.close]
    rw [←h]
    have op := WordBootCell.embedded (front++CopyMap.close (header t))
      [Code.compute false .seen (.reg .hit)] trail 0 (show 0<1 by decide)
    rw [List.append_assoc] at op
    exact op.trans rfl
  have stashOp:=DonorScan.Deck.compute (C:=C) (I:=⟨image b C u,weights⟩) (σ:=σ) (H:=F') (dst:=.seen)
    (bound 3 (by decide)) instStash (var_read hz) hv
  have entry : Run C ⟨image b C u,weights⟩ prog (state C H (jump X front.length)) (.step (state C stash (jump X P.length))) ((13+99*N)+3) := by
    change Run C _ _ (atPC σ H front.length) (.step (atPC σ stash P.length)) _
    rw [show P.length=front.length+4 from beforeDeckLen t front]
    exact lift.append (.one stashOp)
  have mid : Start (loopImage P suf maskE) u (jump X P.length) (n+((13+99*N)+3)) := by
    refine ⟨⟨?_,fun i=>Nat.le_trans (start.moves.2 i) (by omega)⟩,Nat.le_trans start.prog (by omega),
      Nat.le_trans start.rows (by omega),Nat.le_trans start.pairs (by omega),Nat.le_trans start.columns (by omega)⟩
    change P.length≤_
    rw [show P.length=front.length+4 from beforeDeckLen t front]
    have := nHead
    unfold loopAfter headPC at this
    rw [fieldsLen,stubLen,beforeDeckLen] at this
    omega
  have regs (r : Reg) (a:r≠.seen) (b:r≠.terms) : stash.env r=H.env r := by
    exact (Subtype.ext (WordBootGate.sameEnv F' a _)).trans (env r a b)
  have keepCfg : Alumni.Plan stash.env c := by
    refine ⟨⟨?_,?_,plan.space⟩,?_,?_,plan.wide⟩
    · simpa only [atReg,regs .labels (by decide) (by decide)] using plan.one
    · simpa only [atReg,regs .scale (by decide) (by decide)] using plan.neg
    · simpa only [atReg,regs .ti (by decide) (by decide)] using plan.size
    · simpa only [atReg,regs .tj (by decide) (by decide)] using plan.cuts
  have sameMem (a : Bank) (i j k : Nat) (no : a≠.gram ∨ (idx b i).val≠31 ∨ (idx b j).val≠CopyMap.slot) :
      get stash.main a i j k=get H.main a i j k :=
    congrArg (fun v : Word b=>v.val) (ret.keep _ _ _ _ no)
  have gram (p : Nat) (hp:p≤15) (i j : Nat) : get stash.main .gram p i j=get H.main .gram p i j :=
    sameMem .gram p i j (.inr (.inl (by rw [idx_eq (plan.space.down (by omega))];omega)))
  have journal : ∀k i,get stash.main .gram 7 k i=get A₀.main .gram 7 k i :=
    fun i j=>(gram 7 (by decide) i j).trans (same i j)
  have known : Alumni.Found stash.main c := ⟨
    fun i hi=>(gram 15 (by decide) _ _).trans (found.anchors _ hi),
    fun i hi=>(gram 5 (by decide) _ _).trans (found.key _ hi),
    fun i hi=>(gram 5 (by decide) _ _).trans (found.turn _ hi),
    fun i hi=>(gram 5 (by decide) _ _).trans (found.copy _ hi),
    fun i hi=>(gram 5 (by decide) _ _).trans (found.roster _ hi)⟩
  have input := selfActual contact history journal old keepCfg known copied
  have pos := placed (h:=src c) (u:=u) (t:=t) axes
  have cardCount : count c=((src c).board.old++(src c).board.new).length := by
    rw [total,List.length_append]
  have depth : z.E=z.B+7*count c := by rw [cardCount];exact pos.endAt
  have routeLimit : z.R+N*count c≤z.A := by rw [cardCount];exact pos.fit
  have routeFits := fit.down (routeLimit.trans (area.trans (start.moves.2 _)))
  have fence : 37≤z.B := by
    have lo : header t+1≤PortGauge.Reroll.control t u.n := by rw [PortGauge.Reroll.controlEq];omega
    have l := pos.lower
    have q := pos.maps
    change PortGauge.Reroll.control t u.n+16≤z.T at l
    change z.T+2*N≤z.B at q
    omega
  have scratch : z.M+N≤z.B := by
    obtain ⟨c₀,a,b⟩:=PortTwin.Seed.space t u legal.1 legal.2.1
    have p : z.M+N=PortChart.positions t u := PortTwin.Seed.scratchStop t u
    have x : z.M+N≤PortGauge.Reroll.control t u.n := (Nat.le_of_eq p).trans (c₀.trans (a.trans b))
    have q : PortGauge.Reroll.control t u.n+16≤z.T:=pos.lower
    have r : z.T+2*N≤z.B:=pos.maps
    omega
  have reachDepth : z.E<z.R := by unfold z region;dsimp;omega
  have readyBudget : Small b (n+((13+99*N)+3)+count c*fee N) := space
  obtain ⟨Y,B,k,ran,kfee,out,_,_,_,all,frame,field,val,res,held⟩:=
    runDeck (C:=C) (M:=z.M) (E:=z.E) (A:=z.A) (base:=0) weights P suf legal re contact
      (count c) (n+((13+99*N)+3)) z.B z.R X stash input (Nat.le_refl _) mid
      (by
        change loopAfter P+1≤n at nHead
        exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) nHead) (Nat.le_add_right _ _)) readyBudget fence point.cursor point.dst point.ptr point.scratch
      point.addr point.blank point.width scratch (Nat.le_of_eq depth.symm) ⟨reachDepth,routeLimit⟩ routeFits
  rw [realizedGates contact] at all
  have cap : CopyKeeps H (save B .hit (H.env .hit).val) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i si j k
      have e : i≤15 := si.1
      exact (congrArg (fun v:Mem b=>get v .gram i j k) held.1).trans (gram i e j k)
    · intro i j
      exact (congrArg (fun v:Mem b=>get v .gram 8 i j) held.1).trans (gram 8 (by decide) i j)
    · have dig : stash.main .digit=H.main .digit := by
        funext i j k
        exact ret.keep _ _ _ _ (.inl (by decide))
      exact (congrArg (fun v:Mem b=>v .digit) held.1).trans dig
    · exact held.2.1.trans aux
    intro r m
    by_cases h:r=.hit
    · subst r
      apply Subtype.ext
      exact WordRAM.decode hv
    refine (Subtype.ext (sameEnv B h _)).trans ?_
    have ns : r≠.seen := by intro e;subst r;simp at m
    have nt : r≠.terms := by intro e;subst r;simp at m
    have nr : r≠.outer := by intro e;subst r;simp at m
    have ni : r≠.inner := by intro e;subst r;simp at m
    exact (held.2.2 _ nr h ni).trans (regs _ ns nt)
  have stored : atReg B.env .seen (H.env .hit).val := by
    unfold atReg
    rw [held.2.2 _ (by decide) (by decide) (by decide)]
    exact ownEnv F' .seen hv
  have dstPC : Small b (loopAfter P) := fit.down (by change loopAfter P+1≤n at nHead;omega)
  have returnOp:=DonorScan.Deck.compute (C:=C) (I:=⟨image b C u,weights⟩)
    (σ:=lower b C Y) (H:=B) (dst:=.hit) dstPC (fullLog t front back) (var_read stored) hv
  let G:=save B .hit (H.env .hit).val
  have retRun : Run C ⟨image b C u,weights⟩ prog (state C B (jump Y (loopAfter P)))
    (.step (state C G (jump Y (loopAfter P+1)))) 3 := .one returnOp
  have off (i : Nat) (wide:i<30∨34<i) (a:i≠24) (b:i≠25) (l:i<z.B∨z.E≤i)
      (s:i<z.R∨z.R+N*((src c).board.old++(src c).board.new).length≤i) : Y.index i=X.index i := by
    exact frame _ wide a b (by rw [←depth];exact l) (by rw [cardCount];exact s)
  have formed : Formed t u (src c) Y :=
    formedAfterDeck pos area loaded.controlAt loaded.previousAt loaded.vector loaded.sentinel all
      (fun i h=>off _ (.inr (by omega)) (by omega) (by omega))
  refine ⟨Y,G,((13+99*N)+3)+(k+3),entry.append (ran.append retRun),by omega,?_,formed,cap,off,field,val,res⟩
  exact ⟨⟨by change loopAfter P+1≤_;change loopAfter P+1≤n at nHead;omega,
      fun i=>Nat.le_trans (out.moves.2 i) (by omega)⟩,
    Nat.le_trans out.prog (by omega),Nat.le_trans out.rows (by omega),
    Nat.le_trans out.pairs (by omega),Nat.le_trans out.columns (by omega)⟩

#print axioms loadedDeck
end WordRAM.FieldCPU.ContactSeed.CardWords
