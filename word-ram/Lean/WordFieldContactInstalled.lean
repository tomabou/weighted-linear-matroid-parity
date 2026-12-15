import WordFieldContactInstalledLayout
import WordGaugeDeckContactFrame

namespace WordRAM.FieldCPU.ContactPeel
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit (rack)
open PortChart (setI set_eq set_ne initialLabels)
open PortController (grand)
open ParityPriceDigits (count)
open PortBill (physical)
open StencilPort (header)
open FiveBound (width)
open PortClip (Live)
open StencilClipSpec (agrees)
open WordRelative.Source (contactAt after Reach)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.FieldCPU.Gift (Charged)
open ContactPolish (parkGrandRun recoverGrandCtrl)
open DonorScan (rackInput stateIndex stateJump visited)
set_option maxRecDepth 9500
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [OrderedAdd P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f l d W R₀ w₀ halt : Nat}
  {X : Ctrl F P} {S : FiveStore.Store F} {p₀ : PortGauge.Trim.Region}
  {A H : File b} {L : Nat→Nat→Int}

def installedNumericFee (a : Recipe .rect (2*l) (4*l+1)) (c : Cursor sc u) (R j : Nat) :=
  boundConstant a.tab R*(u.n*u.n*width u.n)+
  (PortGauge.Reroll.amount a.tab u.n+PortGauge.Polish.fee a u.n
    ((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) j)

theorem contactFromInstalled (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (weights : Ix b→Word b)
    (front back : List Code) (n coefficient exponent R : Nat)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x) (next : Reach a.tab sc u (after c))
    (ok : (Alumni.src c).Contact sc u)
    (range : ∀i∈(Alumni.src c).board.src++((Alumni.src c).board.beforeCols++(Alumni.src c).board.T),i<physical u.n)
    (installed : StencilClipSpec.agrees ((Alumni.src c).board.installed (Alumni.src c).board.matching)
      (FiveStore.eval S) (Alumni.src c).board.src ((Alumni.src c).board.beforeCols++(Alumni.src c).board.T))
    (flags : PortBitmap.Marked (physical u.n) (PortChart.queueBase a.tab u)
      ((Alumni.src c).board.X++(Alumni.src c).board.C) ((Alumni.src c).board.Y++(Alumni.src c).board.T) (PortChart.tape X))
    (countAt : (PortChart.tape X).ix (StencilPivotCursor.key (StencilStartup.directory a.tab u.n) (physical u.n)+3)=count u)
    (countN : count u≤physical u.n)
    (slots : 5*((Alumni.src c).board.X++(Alumni.src c).board.C).length+1≤2*physical u.n)
    (inputLive : Live a.tab u S X)
    (resident : PortGauge.Trim.Resident a.tab u (Alumni.src c).board p₀ X)
    (w : W≤(u.n+2)^d) (charged : Charged c A H L R₀ w₀ (WordRenewRoom.cap u W))
    (hints : Alumni.Hints A.main (Alumni.src c))
    (routes : Low32.Chrono.Record.Data A.main (physical u.n) (contactAt c).x)
    (sealed : X.index 16=grand u)
    (start : Start (installedImage a d front back halt) u (jump X front.length) n)
    (length : (installedImage a d front back halt).length≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)) :
    ∃ y Y S' j t,Run C ⟨Ordinary.image b C u,weights⟩ (installedImage a d front back halt)
      (state C H (jump X front.length)) (.step (state C Y (jump y halt))) t ∧
      t≤20+13*grand u+installedNumericFee a c R j+Alumni.contactFee a.tab c d coefficient exponent R ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame H Y ∧ Reentry.Chart (after c) Y.main (physical u.n+1) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (installedImage a d front back halt) u (jump y halt)
        (max halt (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R j)) 0)) := by
  let prog := installedImage a d front back halt
  let H₁:=WordBootGate.save H .terms (grand u)
  have safe : Small b 66 := charged.reg.fixed.space
  have inputFits : (rackInput front).length≤n := by
    obtain ⟨tail,eq⟩:=installedPivot a d front back halt
    obtain ⟨q,src⟩:=firstPrefix a (rackInput front) tail (renewedRack a front).length
    rw [eq,src,List.length_append] at length
    omega
  have pc₀ : front.length+1≤n := by simpa [rackInput,ContactPolish.parkGrand] using inputFits
  have gSmall : grand u≤n := sealed ▸ start.moves.2 16
  have GR : DonorScan.Deck.read (lower b C X) 16=grand u :=
    (stateIndex C (safe.down (by decide)) (fit.down (start.moves.2 16))).trans sealed
  obtain ⟨first,gr⟩:=parkGrandRun (C:=C) (I:=⟨Ordinary.image b C u,weights⟩) (σ:=lower b C X) (H:=H)
    (installedPark a d front back halt (fit.down pc₀)) GR
  have first' : Run C ⟨Ordinary.image b C u,weights⟩ prog (state C H (jump X front.length))
      (.step (state C H₁ (jump X (rackInput front).length))) 3 := by
    simpa only [stateJump,rackInput,List.length_append,show ContactPolish.parkGrand.length=1 by rfl] using first
  have mid : Start prog u (jump X (rackInput front).length) n :=
    ⟨⟨inputFits,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  have exitFits : (renewedInput a front).length≤n := by
    obtain ⟨tail,eq⟩:=installedSuffix a d front back halt
    rw [eq,List.length_append] at length
    omega
  obtain ⟨tail,eq⟩:=installedPivot a d front back halt
  rw [show prog=installedImage a d front back halt from rfl,eq] at mid
  have pos: (renewedRack a front).length≤n := by rw [renewedInputLen] at exitFits;omega
  have pos' : (beforeRack a (rackInput front)).length≤n := by
    rw [renewedLen,exitPC] at pos;omega
  have positive:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  obtain ⟨z,B,j,k,run,fee,mat,live,bound,rate,_,atExit⟩:=
    pivotRackNative a C H₁ weights (rackInput front) tail legal ok range installed flags countAt countN
      slots inputLive resident mid pos pos' positive R rect budget
      (fun j hj=>(room j hj).1.down (by unfold Alumni.contactStart installedNumericFee;omega))
  rw [←eq] at run atExit
  simp only [Nat.add_assoc] at atExit
  let fuel:=n+installedNumericFee a c R j
  change Start prog u (jump z (renewedRack a front).length) fuel at atExit
  have hj : j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) := by omega
  obtain ⟨H₂,third,st,bl,ma,au,ev⟩:=
    recoverGrandCtrl (C:=C) (I:=⟨Ordinary.image b C u,weights⟩)
      (installedRecover a d front back halt (fit.down (by rw [←renewedInputLen];exact exitFits)))
      safe (show atReg H₁.env .scale (-1) from charged.reg.fixed.neg) gr
      (show atReg H₁.env .hit _ from charged.reg.dst) live atExit
      (by rw [←renewedInputLen];unfold fuel;omega) (gSmall.trans (Nat.le_add_right ..))
  let Z:=setI z 16 (grand u)
  have charged' := charged.keepOuterTerms (show H₂.main=H.main from ma) (show H₂.aux=H.aux from au)
    (fun r o e=>(ev r o).trans (WordBootGate.sameEnv H e _))
  have gd : Z.index 16=grand u := set_eq ..
  have phys : Z.index (header a.tab)=physical u.n := bl.live.dim
  have bnd : Alumni.block a.tab u+physical u.n≤Z.index (header a.tab+1) := by
    rw [set_ne _ _ (by have:=StencilQuiet.low a.tab;omega)]
    exact bound
  have theRack : agrees (rack (Alumni.src c).board).M (FiveStore.eval B)
      (rack (Alumni.src c).board).rows (rack (Alumni.src c).board).cols := by rw [mat]; intro i _ j _;rfl
  rw [←renewedInputLen] at third st
  obtain ⟨y,Y,S',t,last,pay,new,stow,model,data,cur,frame,chart,_,restart⟩:=
    Alumni.contactFrame (halt:=halt) a C weights (renewedInput a front) back fuel coefficient exponent R
      legal re next w charged' hints routes gd phys bl bnd st theRack (length.trans (Nat.le_add_right ..))
      space sp (room j hj).2 cost (Nat.le_of_lt bl.small) rect
  have frame' : Reentry.Frame H Y := ⟨frame.aux.trans au, by rw [←show H₂.main=H.main from ma];exact frame.digit,
    by rw [←show H₂.main=H.main from ma];exact frame.high⟩
  refine ⟨y,Y,S',j,3+(k+((16+13*grand u)+t)),first'.append (run.append (third.append last)),
    by unfold installedNumericFee at *;omega,new,stow,model,data,cur,frame',chart,hj,restart⟩

#print axioms contactFromInstalled
end WordRAM.FieldCPU.ContactPeel

