import WordFieldRestartWarm
import WordFieldRestartWords
import WordGaugePaidTail

namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRelative.Source (Reach contactAt after cycle)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortBill (physical)
open PortClip (Live)
open StencilPort (header)
open StencilStartup (directory)
open FiveBound (width)
open RollCode (Tape pack)
open RollKernel (Recipe)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (Stowed)
open WordRAM.Native.Consult.Track.Flow (Hold)
open Count (readCounts targets)
open WordRAM.Native.Consult.Track.Flow.Bank (series price)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false

def throughCount (front : List Code) := front++readCounts
def intoWarm (front : List Code) :=
  throughCount front++series targets (throughCount front).length
def entryCode (T : TensorBlocks.Table) (front back : List Code) (dest : Nat) :=
  ChartNative.code (warm T) (intoWarm front) dest back

theorem countsLen (front : List Code) : (throughCount front).length=front.length+3 := by
  rw [throughCount,List.length_append];rfl
theorem bankLen (front : List Code) : (intoWarm front).length=(throughCount front).length+15 := by
  rw [intoWarm,List.length_append]
  rfl

theorem siteShape (T : TensorBlocks.Table) (front back : List Code) (dest : Nat) :
    ∃ tail, entryCode T front back dest=intoWarm front++tail := by
  unfold entryCode ChartNative.code
  rw [List.append_assoc]
  exact ⟨_,rfl⟩

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {b f n dest l R w K : Nat} {X : Ctrl F P} {H : File b} {C : Codec F f} {S : FiveStore.Store F}

theorem entry (a : Recipe .rect (2*l) (4*l+1)) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x) (next : Reach a.tab sc u (after c))
    (live : Live a.tab u S X)
    (buf : StencilRelink.Buffer a.tab S (physical u.n) (width u.n) (directory a.tab u.n) (PortChart.tape X))
    (fresh : ContactSeed.Returning.Fresh sc u c H R w K)
    (deck : Stowed a.tab X c (Alumni.room a.tab u) (Alumni.block a.tab u))
    (agree : StencilClipSpec.agrees (tray c).M (FiveStore.eval S) (tray c).rows (tray c).cols)
    (pre : Start (entryCode a.tab front back dest) u (jump X front.length) n)
    (len : (intoWarm front).length≤n) (ret : dest≤n)
    (wide : Small b (n+warmFee a.tab u.n)) :
    ∃Y J k₁ k₂ k₃,Run C ⟨image b C u,weights⟩ (entryCode a.tab front back dest)
      (state C H (jump X front.length)) (.step (state C J (jump Y dest))) (k₁+(k₂+(k₃+1))) ∧
      k₁≤15+190*physical u.n ∧ k₂≤price targets (physical u.n) ∧ k₃≤warmFee a.tab u.n ∧
      Live a.tab u (FiveStore.initial (WordField.base (after c).line)) Y ∧
      WordField.Model (after c).line (WordOrbit.Address.initial (after c))
        (WordOrbit.Address.axes (after c)).length (FiveStore.initial (WordField.base (after c).line)) ∧
      Start (entryCode a.tab front back dest) u (jump Y dest) (n+warmFee a.tab u.n) ∧
      H.main=J.main ∧ H.aux=J.aux ∧
      (∀ r : Reg, r ≠ .terms → r ≠ .ti → r ≠ .tj → J.env r = H.env r) ∧
      X.index (header a.tab+1)+physical u.n*physical u.n≤Y.index (header a.tab+1) ∧
      Y.value=X.value ∧ Y.result=X.result ∧
      atReg J.env .ti (after c).line.desk.shelf.rows.length ∧
      atReg J.env .tj (WordOrbit.Address.axes (after c)).length ∧
      (∀i,PortGauge.Deck.key a.tab u.n≤i →
        (i<Maps.rowAt a.tab u.n∨Maps.colAt a.tab u.n+physical u.n≤i) →
        i<X.index (header a.tab+1) → Y.index i=X.index i) := by
  let I:InputROM b f:=⟨image b C u,weights⟩
  let σ:=lower b C X
  let p:=(throughCount front).length
  let q:=(intoWarm front).length
  let code:=entryCode a.tab front back dest
  have small : Small b n := wide.down (by omega)
  have pl : p≤n := by
    have e:=bankLen front
    change q≤n at len
    change q=p+15 at e
    omega
  obtain ⟨tail,eq⟩:=siteShape a.tab front back dest
  have codeEq : code=(front++readCounts)++(series targets p++tail) := by
    unfold code
    rw [eq,intoWarm,throughCount,List.append_assoc];rfl
  have countSite : DonorScan.Deck.Site code b front.length readCounts := by
    refine ⟨small.down (by simpa only [p,throughCount,List.length_append] using pl),?_⟩
    intro i hi
    rw [codeEq]
    exact WordBootCell.embedded front readCounts (series targets p++tail) i hi
  have bankSite : WordRAM.Native.Probe.Lines b p (series targets p) code := by
    refine ⟨?_,?_⟩
    · have z : (series targets p).length=15 := by rfl
      rw [z,←bankLen]
      exact small.down len
    intro i hi
    rw [codeEq,←List.append_assoc]
    exact WordBootCell.embedded _ _ _ _ hi
  let g:=(after c).line.desk.shelf
  have cfg : Low32.Const H.env:=fresh.openAt.constants
  have N1 : labelAt σ (.reg 1)=physical u.n := by
    exact (DonorScan.stateIndex C (cfg.space.down (show 1≤66 by decide))
      (small.down (pre.moves.2 1))).trans live.live.factors.dim
  have Nfit : Small b (physical u.n) := N1 ▸ (σ.ix (idx b 1)).isLt
  have all : ∀ i∈g.axes,i<physical u.n := (WordOrbit.Packed.high legal next).2
  have covers : g.rows⊆g.axes := fun _ hi=>List.mem_append_left _ hi
  have sp := (cycle c).2.2.2.2.1.state.mounted.st.armed.ready.table.sparse
  obtain ⟨B,k₁,countRun,bill₁,_,rlen,alen,cn,gm,ga,regs⟩:=
    Count.native (C:=C) (I:=I) countSite cfg N1 Nfit fresh.metadata.active covers
      (fun i hi=>by rw [(fresh.metadata.rows i hi).row];simp [Low32.Chrono.Decode.side,g]) sp.1 (List.nodup_append.mp sp.1).1 all
  have rowShort : g.rows.length≤physical u.n := by
    rw [←Count.exactCount g.rows (List.nodup_append.mp sp.1).1 (fun _ h=>all _ (covers h))]
    exact Count.countLe _ _
  have axShort : g.axes.length≤physical u.n := by rw [sameAxes];exact Alumni.fits legal next
  have np : physical u.n≤n := by rw [←live.live.factors.dim];exact pre.moves.2 1
  have start : Start code u (pack X (PortChart.tape X) p) n :=
    ⟨⟨pl,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  obtain ⟨A,J,k₂,setRun,bill₂,r20,r21,mem,indices,hold,st,buf'⟩:=
    Count.ordinary (a:=a) C I bankSite cn rlen alen rowShort axShort np start buf (by rw [←bankLen];exact len) small
  let Z:=pack X A q
  have pcq : q=p+15 := bankLen front
  have f : Z.field=X.field := mem
  have live' : Live a.tab u S Z := by
    apply Arena.preserve (Y:=PortChart.tape Z) live _ f
    intro i pin
    change i<7 ∨ i=9 ∨ (header a.tab≤i ∧ i<directory a.tab u.n+physical u.n*9) ∨ X.index (header a.tab+1)≤i at pin
    have hd:36<header a.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
    have hl : header a.tab≤directory a.tab u.n := by unfold directory;omega
    have hr : 36<X.index (header a.tab+1) :=
      Nat.lt_of_lt_of_le (by omega) live.directory.eligible.2.1
    exact indices _ (by omega) (by omega)
  have deck' : Stowed a.tab Z c (Alumni.room a.tab u) (Alumni.block a.tab u) := by
    have lower:36<Alumni.room a.tab u:=by
      have h:=deck.low
      have hl : header a.tab≤directory a.tab u.n := by unfold directory;omega
      have hd:36<header a.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
      omega
    exact deck.held (fun i lo hi=>indices _ (by omega) (by omega))
      (Nat.le_of_eq (indices _ (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)
        (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)).symm)
  change Start code u (pack X A (p+15)) n at st
  rw [←pcq] at st
  obtain ⟨Y,k₃,warm,bill₃,st',liveY,model,top,keep,value,result⟩:=
    warmNative (C:=C) (T:=a.tab) weights (intoWarm front) back legal re next live'
      r20 (r21.trans (sameAxes c)) deck' agree st ret wide
  have first : Run C I code (state C H (jump X front.length)) (.step (state C B (jump X p))) k₁ := by
    unfold p;rw [countsLen];exact countRun
  change Run C I code (state C B (jump X p)) (.step (state C J (pack X A (p+15)))) k₂ at setRun
  rw [←pcq] at setRun
  have old : Z.index (header a.tab+1)=X.index (header a.tab+1) :=
    indices _ (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)
      (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)
  refine ⟨Y,J,k₁,k₂,k₃,first.append (setRun.append warm),bill₁,bill₂,bill₃,liveY,model,st',
    gm.trans hold.main.symm,ga.trans hold.aux.symm,
    fun r a b c=>(hold.same r a).trans (regs r a b c),?_,value,result,?_,?_,?_⟩
  · rw [old] at top
    exact top
  · change atReg J.env .ti g.rows.length
    unfold atReg
    rw [hold.same .ti (by decide)]
    exact rlen
  · change atReg J.env .tj g.axes.length
    unfold atReg
    rw [hold.same .tj (by decide)]
    exact alen
  intro i h m lim
  have hd : 36<header a.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have lo : 36<PortGauge.Deck.key a.tab u.n := by have e:=PortGauge.Deck.floor a.tab u.n;omega
  apply Eq.trans (keep i h m (by rw [old];exact lim))
  exact indices _ (by omega) (by omega)

#print axioms entry
end WordRAM.FieldCPU.Restart

