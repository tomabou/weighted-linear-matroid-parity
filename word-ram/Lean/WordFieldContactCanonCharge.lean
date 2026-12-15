import WordFieldContactRebaseLive
import WordFieldContactCharged
import WordGaugeAwake

namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge
open WordRAM.Native.Low32.Chrono (tracks)
open WordRAM.Native.Low32.Chrono.Tint (number)
open WordRAM.Native.Low32.Chrono.Decode (Data)
open WordRAM.FieldCPU.Gift (Charged)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordBootGate (save sameEnv ownEnv)
open ContactPolish (recoverGrand)
open WordRelative.Source (contactAt)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortClip (Live)
set_option maxRecDepth 9500
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

theorem activeTracks {F P : Type} {s : ForestLine.Executable.Frontline F P} {b N : Nat} {H : File b}
    (active : tracks H.main 0 N (number s.desk)) : activeSlots H.main N s := by
  intro i hi
  rw [active i hi,number]
  by_cases in0:i∈s.desk.shelf.axes
  · simp [in0]; omega
  · simp [in0]

def stash : List Code := [.compute false .outer (.reg .hit)]
def unStash : List Code := [.compute false .hit (.reg .outer)]
def canonFront (front : List Code) := front++stash

def rebaseEnd (t : TensorBlocks.Table) (front : List Code) :=
  (afterMap (signedFront t (canonFront front))).length+(Reroll.cmd t).size+1

def stashImage (t : TensorBlocks.Table) (front back : List Code) :=
  liveCanonImage t (canonFront front) (unStash++back) (rebaseEnd t front)

theorem stashSites {b : Nat} (t : TensorBlocks.Table) (front back : List Code)
    (a : Small b (front.length+1)) (z : Small b (rebaseEnd t front+1)) :
    DonorScan.Deck.Site (stashImage t front back) b front.length stash ∧
    DonorScan.Deck.Site (stashImage t front back) b (rebaseEnd t front) unStash := by
  let lead:=afterMap (signedFront t (canonFront front))
  let after:=lead++ChartNative.body (Reroll.cmd t) lead.length++[Code.ordinary (.jump (rebaseEnd t front))]
  have len : after.length=rebaseEnd t front := by simp [after,ChartNative.body,PortChart.Cmd.length,rebaseEnd,lead,Nat.add_assoc]
  have all : stashImage t front back=after++unStash++back := by
    simp only [stashImage,liveCanonImage,canonImage,ChartNative.code,after,lead,List.append_assoc,List.cons_append,List.nil_append]
  have pref : ∃ tail,after=front++stash++tail := by
    unfold after lead afterMap signedFront setupFront ChartNative.code canonFront
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  refine ⟨⟨a,?_⟩,⟨z,?_⟩⟩
  · obtain ⟨tail,e⟩:=pref
    rw [all,e]
    simpa only [List.append_assoc] using WordBootCell.embedded front stash (tail++unStash++back)
  rw [all,←len]
  exact WordBootCell.embedded after unStash back

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {S : FiveStore.Store F} {X : Ctrl F P} {g : Nat→Nat}
  {b f n top R w K : Nat} {H A : File b} {L : Nat→Nat→Int}

theorem paidRebase (t : TensorBlocks.Table) (C : Codec F f) (weights : Ix b→Word b) (front back : List Code)
    (live : Live t u S X) (model : WordField.Model (contactAt c).x.line g top S)
    (boxed : (contactAt c).x.line.desk.shelf.Box)
    (names : ∀i∈(contactAt c).x.line.desk.shelf.axes,Data H.main (contactAt c).x.line g i)
    (tracks : tracks H.main 0 (physical u.n) (number (contactAt c).x.line.desk))
    (charged : Charged c A H L R w K) (size : top≤physical u.n)
    (area : mapArea t u.n+physical u.n≤X.index (header t+1))
    (pre : Start (stashImage t front back) u (jump X front.length) n)
    (pcHi : (signedFront t (canonFront front)).length+16≤n) (next : rebaseEnd t front+1≤n)
    (fit : Small b n) (room : Small b (n+mapSetupFee u.n+(mapFee (physical u.n)+Reroll.cost t u.n))) :
    ∃ Y B steps,Run C ⟨image b C u,weights⟩ (stashImage t front back)
        (state C H (jump X front.length)) (.step (state C B (jump Y (rebaseEnd t front+1)))) steps ∧
      steps≤mapSetupFee u.n+mapFee (physical u.n)+Reroll.cost t u.n+11 ∧
      Live t u (FiveStore.initial (contactAt c).x.line.desk.shelf.M) Y ∧
      X.index (header t+1)+physical u.n*physical u.n≤Y.index (header t+1) ∧
      Charged c A B L R w K ∧ B.main=H.main ∧ B.aux=H.aux ∧ Y.result=X.result ∧ Y.value=X.value ∧
      (∀i,PortGauge.Deck.key t u.n≤i→i<X.index (header t+1)→
        i<mapArea t u.n∨mapArea t u.n+physical u.n≤i→Y.index i=X.index i) ∧
      Start (stashImage t front back) u (jump Y (rebaseEnd t front+1))
        (n+mapSetupFee u.n+(mapFee (physical u.n)+Reroll.cost t u.n)) := by
  let m:=WordRoll.Buckets.shiftEnd (contactAt c).x.harvest u
  let H₀:=save H .outer m
  let H₁:=save H₀ .terms (physical u.n)
  have a : front.length+1≤n := by
    unfold canonFront signedFront setupFront ChartNative.code at pcHi
    simp only [List.length_append,List.length_cons,List.length_nil] at pcHi
    omega
  obtain ⟨pStash,pRestore⟩:=stashSites t front back (fit.down a) (fit.down next)
  have saved := DonorScan.Deck.compute (C:=C) (I:=⟨image b C u,weights⟩) (σ:=lower b C X) (H:=H) (dst:=.outer)
    (fit.down (by omega)) (pStash.line 0 (by decide)) (var_read charged.reg.dst) charged.reg.dst.fit
  have entry : Run C ⟨image b C u,weights⟩ (stashImage t front back)
      (state C H (jump X front.length)) (.step (state C H₀ (jump X (canonFront front).length))) 3 := by
    simpa only [DonorScan.stateJump,canonFront,stash,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero] using (Run.one saved)
  have start : Start (stashImage t front back) u (jump X (canonFront front).length) n :=
    ⟨⟨by change (canonFront front).length ≤ n; simpa only [canonFront,stash,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using a,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  have cfg : WordRAM.Native.Low32.Const H₀.env := ⟨charged.reg.fixed.one,charged.reg.fixed.neg,charged.reg.fixed.space⟩
  obtain ⟨Y,B,j,copy,fee,out,raised,env,res,val,far,ready⟩:=
    canonicalLive (H:=H₀) (s:=(contactAt c).x.line) sc t C weights (canonFront front) (unStash++back)
      live model boxed names (activeTracks tracks) cfg size area start pcHi (by omega) fit room
  let Z:=save B .hit m
  have outer : atReg B.env .outer m := by
    have kept := env.2.2 .outer (by decide) (by decide)
    change (H₁.env .outer)=(B.env .outer) at kept
    unfold atReg
    rw [←kept]
    exact ownEnv H .outer charged.reg.dst.fit
  have fix := DonorScan.Deck.compute (C:=C) (I:=⟨image b C u,weights⟩) (σ:=lower b C Y) (H:=B) (dst:=.hit)
    (fit.down (by omega)) (pRestore.line 0 (by decide)) (var_read outer) outer.fit
  have copy' : Run C ⟨image b C u,weights⟩ (stashImage t front back)
      (state C H₀ (jump X (canonFront front).length)) (.step (state C B (jump Y (rebaseEnd t front)))) j := copy
  have fix' : Run C ⟨image b C u,weights⟩ (stashImage t front back)
      (state C B (jump Y (rebaseEnd t front))) (.step (state C Z (jump Y (rebaseEnd t front+1)))) 3 := .one fix
  have main : Z.main=H.main := env.1.symm
  have aux : Z.aux=H.aux := env.2.1.symm
  have bank := charged.keepCore main aux (fun r mr=>by
    by_cases eq:r=.hit
    · subst r;exact (ownEnv B .hit outer.fit).trans charged.reg.dst.symm
    have a:r≠.inner := by intro e;subst r;simp at mr
    have o:r≠.outer := by intro e;subst r;simp at mr
    have t0:r≠.terms := by intro e;subst r;simp at mr
    rw [sameEnv B eq,←env.2.2 r a eq]
    exact (sameEnv H₀ t0 _).trans (sameEnv H o _))
  exact ⟨Y,Z,3+(j+3),entry.append (copy'.append fix'),by omega,out,raised,bank,main,aux,res,val,far,
    ⟨⟨by change rebaseEnd t front+1≤_;omega,ready.moves.2⟩,ready.prog,ready.rows,ready.pairs,ready.columns⟩⟩

#print axioms paidRebase
end WordRAM.FieldCPU.ContactSeed
