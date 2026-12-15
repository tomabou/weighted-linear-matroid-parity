import WordGaugeBitmapPocket
namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase)
open PortChart.Exit (Harvest)
open PortClip (Live)
open PortTwin.Seed (Form Arrival total)
open StencilClipSpec (agrees)
open FiveBound (width)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilStartup (directory)
open StencilPort (header)
open ContactPeel (afterPeel peelLength bitmapNative bitmapImage bitmapCost)
set_option maxRecDepth 9200
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l b f n ret A J : Nat}

open Native.Low32.Chrono.Tint.Alumni
open WordRelative.Source (contactAt Reach)
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortController (grand)
open Gift (Charged)
variable {c: Cursor sc u} {L₀:Nat→Nat→Int} {R w K:Nat} {name:Nat→Nat}

open WordRAM.Native.Low32.Chrono (tracks)
open WordRAM.Native.Low32.Chrono.Tint (number)
open PortGauge
variable {T:TensorBlocks.Table} {H:File b} {top:Nat} {Y:Ctrl F P}

def rebaseFee (t:TensorBlocks.Table) (n:Nat) :=
  mapSetupFee n + (mapFee (physical n)+Reroll.cost t n)

theorem rebasePocket (C:Codec F f) (weights:Ix b→Word b) (front back:List Code)
    (legal:u.Legal) (live:Live T u S X) (model:WordField.Model (contactAt c).x.line name top S)
    (p:Pocket T c X H name L₀ R w K) (size:top≤physical u.n) (high:HighAt T u X)
    (pre:Start (rebased T front++back) u (jump X front.length) n)
    (len:(rebased T front).length≤n) (room:Small b (n+rebaseFee T u.n)):
    let L:=rebased T front
    ∃ Y B j,Run C ⟨Ordinary.image b C u,weights⟩ (L++back)
        (state C H (jump X front.length)) (.step (state C B (jump Y L.length))) j ∧
      j≤rebaseFee T u.n+11 ∧ Start (L++back) u (jump Y L.length) (n+rebaseFee T u.n) ∧
      Live T u (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      X.index (header T+1)+physical u.n*physical u.n≤Y.index (header T+1) ∧
      HighAt T u Y ∧ Pocket T c Y B name L₀ R w K ∧ B.main=H.main ∧ B.aux=H.aux:=by
  intro L
  rw [←rebaseShape] at pre
  rw [rebaseLength] at len
  have start:(signedFront T (canonFront front)).length+16≤n:=by
    unfold rebaseEnd afterMap at len
    rw [List.length_append,mapLen] at len;omega
  rw [rebaseFee,←Nat.add_assoc] at room
  obtain ⟨Y,B,j,run,fee,buf,hgt,ch,main,aux,_,_,off,st⟩:=
    paidRebase T C weights front back live model (boxed c) p.panel.decoder p.current
      p.charged size (mapFigures legal high).1 pre start len (room.down (by omega)) room
  rw [rebaseShape,←rebaseLength] at run st
  rw [Nat.add_assoc n] at st
  rw [Nat.add_assoc (mapSetupFee _)] at fee
  exact ⟨Y,B,j,run,fee,st,buf,hgt,Nat.le_trans high (Nat.le_trans (Nat.le_add_right ..) hgt),
    p.move legal high ch main off,main,aux⟩
#print axioms rebasePocket

end WordRAM.FieldCPU.ContactSeed

