import WordGaugeBitmapCanonical
import WordFieldContactCanonCharge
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


/-- Fixed native relocation suffix, including the high price count save and reload. -/
def rebaseCode (t:TensorBlocks.Table) (front:List Code):List Code:=
  let src₀:=canonFront front
  let p:=afterMap (signedFront t src₀)
  stash ++ ChartNative.body (mapSetup t) src₀.length ++
    [.ordinary (.jump (setupExit t src₀)), .capture .terms (.reg 36)] ++
    mapCode (signedFront t src₀).length ++ ChartNative.body (Reroll.cmd t) p.length ++
    [Code.ordinary (.jump (rebaseEnd t front))] ++ unStash

def rebased (t:TensorBlocks.Table) (front:List Code):=front++rebaseCode t front

theorem rebaseShape (t:TensorBlocks.Table) (front back:List Code):
    stashImage t front back=rebased t front++back:=by
  simp only [stashImage,liveCanonImage,canonImage,afterMap,signedFront,setupFront,
    ChartNative.code,canonFront,rebased,rebaseCode,List.append_assoc,List.cons_append,List.nil_append]
theorem rebaseLength (t:TensorBlocks.Table) (front:List Code):
    (rebased t front).length=rebaseEnd t front+1:=by
  simp [rebased,rebaseCode,stash,unStash,rebaseEnd,afterMap,mapLen,signedLen,
    setupExit,ChartNative.body,PortChart.Cmd.length,canonFront,Nat.add_assoc]
  omega

/-- Live physical flags, counter, signed aliases, and both sealed dimensions. -/
structure Pocket (T:TensorBlocks.Table) (c:Cursor sc u) (X:Ctrl F P) (H:File b)
    (name:Nat→Nat) (L₀:Nat→Nat→Int) (R w K:Nat):Prop where
  charged:Charged c H H L₀ R w K
  hints:Hints H.main (src c)
  route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x
  current:tracks H.main 0 (physical u.n) (number (contactAt c).x.line.desk)
  panel:Flag.Panels H.main c name
  flags:PortBitmap.Marked (physical u.n) (queueBase T u) (src c).board.X (src c).board.Y (tape X)
  countAt:X.index (StencilPivotCursor.key (directory T u.n) (physical u.n)+3)=count u
  archive:Seal.kept (directory T u.n) (physical u.n) u (tape X)

def HighAt (t:TensorBlocks.Table) (u:Input F P) (X:Ctrl F P):Prop:=
  directory t u.n+physical u.n*physical u.n≤X.index (header t+1)

theorem mapFigures (legal:u.Legal) (high:HighAt T u X):
    mapArea T u.n+physical u.n≤X.index (header T+1) ∧
    Seal.slot (directory T u.n) (physical u.n)+1<X.index (header T+1):=by
  have pos:=legal.1
  have len:=legal.2.1
  have large:128≤physical u.n:=by unfold physical Input.n at *;omega
  have wide:=Nat.mul_le_mul_right (physical u.n) large
  unfold HighAt at high; unfold mapArea Seal.slot;omega

theorem Pocket.move {B:File b} (p:Pocket T c X H name L₀ R w K)
    (legal:u.Legal) (high:HighAt T u X)
    (charged:Charged c H B L₀ R w K) (main:B.main=H.main)
    (off:∀i,Deck.key T u.n≤i→i<X.index (header T+1)→
      i<mapArea T u.n∨mapArea T u.n+physical u.n≤i→Y.index i=X.index i):
    Pocket T c Y B name L₀ R w K:=by
  obtain ⟨base,high₁⟩:=mapFigures legal high
  have start:Deck.key T u.n≤queueBase T u:=by
    unfold queueBase PortChart.flags PortChart.archive Deck.key directory physical;omega
  have stop:=Flag.sizeRoom T legal
  have low:=legal.1
  have dim:=legal.2.1
  have hh:64≤physical u.n:=by unfold physical;omega
  unfold Flag.limit at stop
  unfold mapArea at off base
  have preserve (i:Nat) (l:queueBase T u≤i) (r:i<queueBase T u+2*physical u.n):Y.index i=X.index i:=
    off _ (Nat.le_trans start l) (by omega) (.inl (by omega))
  refine ⟨{charged with history:=fun _ _ _ _=>rfl},?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  · rw [main];exact p.hints
  · rw [main];exact p.route
  · rw [main];exact p.current
  · rw [main];exact p.panel
  · intro i mi
    exact (show Y.index _≠0 ↔ _ from by
      rw [preserve (queueBase T u+i) (by omega) (by omega)];exact p.flags.rows i mi)
  · intro i mi
    exact (show Y.index _≠0 ↔ _ from by
      rw [preserve (queueBase T u+physical u.n+i) (by omega) (by omega)];exact p.flags.cols i mi)
  · refine (off _ ?_ ?_ (.inl ?_)).trans p.countAt
    all_goals simp only [StencilPivotCursor.key,Deck.key] at *;omega
  · refine (off _ ?_ ?_ (.inr ?_)).trans p.archive.1
    all_goals simp only [Seal.slot,Deck.key] at *;omega
  · refine (off _ ?_ high₁ (.inr ?_)).trans p.archive.2
    all_goals simp only [Seal.slot,Deck.key] at *;omega

#print axioms Pocket.move

end WordRAM.FieldCPU.ContactSeed

