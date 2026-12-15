import WordFieldContactMapSetup
import WordFieldContactRebase

namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge
open WordRAM.Native.Low32 (Const)
open WordRAM.Native.Low32.Chrono (Present)
open WordRAM.Native.Low32.Chrono.Decode (Data)
open WordRAM.FieldCPU.DonorScan.Deck (read)
open WordBootGate (captureAt save ownEnv)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortClip (Live)
set_option maxRecDepth 9500
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

def setupExit (t : TensorBlocks.Table) (front : List Code) :=
  front.length+(mapSetup t).size+1
def setupFront (t : TensorBlocks.Table) (front : List Code) :=
  ChartNative.code (mapSetup t) front (setupExit t front) []

theorem setupLen (t : TensorBlocks.Table) (front : List Code) : (setupFront t front).length=setupExit t front := by
  simp [setupFront,ChartNative.code,ChartNative.body,PortChart.Cmd.length,setupExit,Nat.add_assoc]

def signedFront (t : TensorBlocks.Table) (front : List Code) :=
  setupFront t front++[.capture .terms (.reg 36)]

theorem signedLen (t : TensorBlocks.Table) (front : List Code) : (signedFront t front).length=setupExit t front+1 := by
  simp [signedFront,setupLen]

def liveCanonImage (t : TensorBlocks.Table) (front back : List Code) (ret : Nat) :=
  canonImage t (signedFront t front) back ret

theorem canonSetupSite (t : TensorBlocks.Table) (front back : List Code) (ret : Nat) :
    ∃ tail,liveCanonImage t front back ret=ChartNative.code (mapSetup t) front (setupExit t front) tail ∧
      (liveCanonImage t front back ret).getD (setupExit t front) (.ordinary .abort)=.capture .terms (.reg 36) := by
  let tail:=[Code.capture .terms (.reg 36)]++(mapCode (signedFront t front).length++
    (ChartNative.body (Reroll.cmd t) (afterMap (signedFront t front)).length++[.ordinary (.jump ret)]++back))
  have eq : liveCanonImage t front back ret=setupFront t front++tail := by
    simp only [liveCanonImage,canonImage,ChartNative.code,afterMap,signedFront,tail,List.append_assoc,List.cons_append,List.nil_append]
  have ln := setupLen t front
  refine ⟨tail,?_,?_⟩
  · simpa only [setupFront,ChartNative.code,List.append_assoc,List.append_nil,List.cons_append,List.nil_append] using eq
  rw [eq,←ln]
  simp [List.getD,tail]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {s : ForestLine.Executable.Frontline F P}
  {S : FiveStore.Store F} {X : Ctrl F P} {g : Nat→Nat} {b f n ret top : Nat} {H : File b}

theorem canonicalLive (sc : Scalars P) (t : TensorBlocks.Table) (C : Codec F f) (weights : Ix b→Word b) (front back : List Code)
    (live : Live t u S X) (model : WordField.Model s g top S) (boxed : s.desk.shelf.Box)
    (names : ∀i∈s.desk.shelf.axes,Data H.main s g i) (active : activeSlots H.main (physical u.n) s)
    (cfg : Const H.env) (size : top≤physical u.n)
    (area : mapArea t u.n+physical u.n≤X.index (header t+1))
    (pre : Start (liveCanonImage t front back ret) u (jump X front.length) n)
    (pcHi : (signedFront t front).length+16≤n) (retOk : ret≤n)
    (fit : Small b n) (room : Small b (n+mapSetupFee u.n+(mapFee (physical u.n)+Reroll.cost t u.n))) :
    ∃ Y B steps,Run C ⟨image b C u,weights⟩ (liveCanonImage t front back ret)
        (state C H (jump X front.length)) (.step (state C B (jump Y ret))) steps ∧
      steps≤mapSetupFee u.n+mapFee (physical u.n)+Reroll.cost t u.n+5 ∧
      Live t u (FiveStore.initial s.desk.shelf.M) Y ∧
      X.index (header t+1)+physical u.n*physical u.n≤Y.index (header t+1) ∧
      DonorScan.Deck.Bits.Stable (save H .terms (physical u.n)) B ∧ Y.result=X.result ∧ Y.value=X.value ∧
      (∀i,PortGauge.Deck.key t u.n≤i→i<X.index (header t+1)→
        i<mapArea t u.n∨mapArea t u.n+physical u.n≤i→Y.index i=X.index i) ∧
      Start (liveCanonImage t front back ret) u (jump Y ret) (n+mapSetupFee u.n+(mapFee (physical u.n)+Reroll.cost t u.n)) := by
  obtain ⟨tail,split,slot⟩:=canonSetupSite t front back ret
  obtain ⟨Z,run,keep,p27,p30,z29,n36,base,same,res,val,setupFar⟩:=mapSetupRun (sc:=sc) t live
  rw [split] at pre
  have pc0 : setupExit t front≤n := by rw [signedLen] at pcHi;omega
  obtain ⟨k,fee,last,first⟩:=ChartNative.run C H weights front tail (setupExit t front) _
    (mapSetupClean t) run pre (room.down (by omega))
  rw [←split] at first last
  let H₁:=save H .terms (physical u.n)
  have sm36 : Small b (Z.index 36) := room.down
    (Nat.le_trans (last.moves.2 _) (by omega))
  have actual36 : labelAt (lower b C Z) (.reg 36)=physical u.n :=
    (DonorScan.stateIndex C (cfg.space.down (by decide)) sm36).trans n36
  have capture:=captureAt (C:=C) (I:=⟨image b C u,weights⟩) (σ:=lower b C Z) (H:=H) (dst:=.terms)
    (a:=.reg 36) (fit.down pc0) slot
  rw [actual36,←signedLen] at capture
  have r2 : Run C ⟨image b C u,weights⟩ (liveCanonImage t front back ret)
      (state C H (jump Z (setupExit t front))) (.step (state C H₁ (jump Z (signedFront t front).length))) 3 :=
    .one capture
  let fuel:=n+mapSetupFee u.n
  have grow (v : Nat) (hi : v≤n+k) : v≤fuel := by unfold fuel;omega
  have cert : Start (liveCanonImage t front back ret) u (jump Z (signedFront t front).length) fuel :=
    ⟨⟨by change (signedFront t front).length≤fuel;unfold fuel;omega,fun i=>grow _ (last.moves.2 i)⟩,
      grow _ last.prog,grow _ last.rows,grow _ last.pairs,grow _ last.columns⟩
  have rf (i : Nat) (l : i≤66) : read (lower b C Z) i=Z.index i :=
    DonorScan.stateIndex C (cfg.space.down l) (room.down (show Z.index i≤_ from
      Nat.le_trans (cert.moves.2 i) (by unfold fuel;omega)))
  obtain ⟨Y,B,j,run',paid,ready,raised,env',out,vals,far,start⟩:=
    rebase (H:=H₁) sc t C weights (signedFront t front) back keep model boxed names active
      (show Const H₁.env from ⟨cfg.one,cfg.neg,cfg.space⟩)
      (ownEnv H .terms (nat_fits (n36 ▸ sm36))) size
      ((rf 27 (by decide)).trans p27) ((rf 29 (by decide)).trans z29)
      ((rf 30 (by decide)).trans p30) ((rf 36 (by decide)).trans n36)
      (by unfold mapArea;omega) (by rw [base];exact area) cert (by unfold fuel;omega)
      (by unfold fuel;omega) (room.down (by unfold fuel;omega)) (by simpa only [fuel,Nat.add_assoc] using room)
  rw [base] at raised
  have off (i : Nat) (l : PortGauge.Deck.key t u.n≤i) (u0 : i<X.index (header t+1))
      (sep : i<mapArea t u.n∨mapArea t u.n+physical u.n≤i) : Y.index i=X.index i := by
    have flo:=PortGauge.Deck.floor t u.n
    exact (far _ l (by rw [base];exact u0) sep).trans (setupFar _ (by omega))
  refine ⟨Y,B,k+1+(3+j),first.append (r2.append run'),by omega,ready,raised,env',out.trans res,vals.trans val,off,?_⟩
  simpa only [liveCanonImage,fuel,Nat.add_assoc] using start

#print axioms canonicalLive
end WordRAM.FieldCPU.ContactSeed
