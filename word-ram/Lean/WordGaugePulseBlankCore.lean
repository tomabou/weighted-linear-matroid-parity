import WordGaugePulseLoop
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

theorem repairedNativeBlank (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (w₀:Charged c H H L₀ R w K) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u S X)
    (matrix : agrees (src c).front.desk.shelf.M (FiveStore.eval S)
     (src c).front.desk.shelf.rows (src c).front.desk.shelf.cols)
    (range : ∀i∈(src c).board.X++(src c).board.Y,i<physical u.n)
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (vacant : PortTwin.Vacant (FiveStore.eval S) (src c).board.newGates)
    (slots : 5*(src c).board.X.length+1≤2*physical u.n)
    (pre : Start (afterRepair a front++back) u (jump X front.length) n)
    (high : (afterRepair a front).length≤n)
    (room : ∀j,j*width u.n≤FiveStore.width S+2*(src c).board.newGates.length →
      Small b (n+repairBase a c j+Flag.Recover.fee a.tab true u)) :
    let L:=afterRepair a front
    let h:=src c
    let reg:=region a.tab u h
    ∃ mid dst y B S' j steps k, Run C ⟨image b C u,weights⟩ (L++back)
        (state C H (jump X front.length)) (.step (state C B (jump y L.length))) (steps+k) ∧
      steps≤repairBase a c j+4 ∧ k≤Flag.Fresh.fullFee a.tab true c ∧
      Arrival a.tab u S reg.A reg.J X mid h ∧
      PortTwin.Built a.tab u S S' (PortTwin.Seed.scratch a.tab u) reg.A reg.J mid dst h j ∧
      (∀i<h.board.newGates.length,dst.index (reg.J+7*i+3)=X.index (reg.J+7*i+3)) ∧
      agrees (h.board.installed h.board.matching) (FiveStore.eval S') h.board.src (h.board.beforeCols++h.board.T) ∧
      Start (L++back) u (jump y L.length) (n+repairBase a c j+k) ∧
      Live a.tab u S' y ∧
      y.index (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u ∧
      queueBase a.tab u+2*physical u.n≤y.index (header a.tab+1) ∧
      PortBitmap.Marked (physical u.n) (queueBase a.tab u)
        (h.board.X++h.board.C) (h.board.Y++h.board.T) (tape y) ∧
      Charged c B B L₀ R w K ∧ B.main=H.main ∧ B.aux=H.aux ∧
      Hints B.main h ∧ Low32.Chrono.Record.Data B.main (physical u.n) (contactAt c).x ∧
      (∀i,PortGauge.Reroll.control a.tab u.n≤ i→y.index i=dst.index i) ∧
      y.index (header a.tab+1)=dst.index (header a.tab+1) ∧
      y.field=dst.field ∧ y.value=dst.value ∧ y.result=X.result ∧ y.index 16=grand u:=by
  intro L h reg
  have contact:h.Contact sc u:=(WordRelative.Source.cycle c).1.restart.contact
  have countN:count u≤physical u.n:=by
    have z:=legal.2.1;unfold physical ParityPriceDigits.count;unfold Input.n at *;omega
  have hi:(afterInstall a front).length+89≤n:=by
    rw [afterRepair,Flag.Fresh.patchLen] at high;exact high
  have next:(afterCopies a.tab front).length≤n:=by rw [afterInstallLen] at hi;omega
  obtain ⟨sal,lim,fix⟩:=indexRoom (h:=h) a.tab legal
  have va:reg.J<reg.A:=Nat.lt_of_le_of_lt (Nat.le_add_right ..) form.stop
  have area:=Nat.le_trans (Nat.le_trans lim va.le) form.bound
  obtain ⟨tail,shape⟩:=beforeRepair a front back
  rw [shape] at pre
  obtain ⟨mid,dst,S',j,t,run,cost,arr,built,pointers,ag,st⟩:=
    installedRetain a C H weights front tail legal contact live matrix range flags countAt countN area
      form vacant slots pre next (by omega) (fun j mj=>by
        rw [Nat.add_assoc n];exact (room j mj).down (Nat.le_add_right ..))
  rw [←shape] at run st
  rw [Nat.add_assoc n] at st
  have bj:=built.budget
  have small:=room j (Nat.le_trans (Nat.le_add_right ..) bj)
  have width₀:reg.A≤dst.index (header a.tab+1):=built.cursor.gap.top
  have sx:Small b (Flag.Recover.atCell a.tab true u):=by
    rw [Flag.Recover.sealed]
    exact small.down (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans sal.le va.le) width₀)
      (st.moves.2 (header a.tab+1))) (Nat.le_add_right ..))
  have cell:=Flag.Recover.installed (slot:=true) legal form arr built (fun _=>sal)
    (by rw [Flag.Recover.sealed];exact seedSeal)
  obtain ⟨B,Y,k,run₂,cost₂,st₂,bf,key,ar,marks,z,main,aux,keep,mem,g⟩:=
    Flag.Fresh.repaired (codec:=C) (I:=⟨image b C u,weights⟩) (ctrl:=dst)
      (X:=tape dst) true (afterInstall a front) back legal re w₀ s built.cursor.live
        cell sx (Nat.le_trans (Nat.le_trans lim va.le) width₀) st (Nat.le_trans hi (Nat.le_add_right ..)) small
  let y:=pack dst Y L.length
  refine ⟨mid,dst,y,B,S',j,t,k,run.append run₂,cost,cost₂,arr,built,pointers,ag,st₂,bf,key,ar,marks,z,
    main,aux,?_,?_,?_,?_,mem,rfl,built.guard.result.trans arr.frame.result,g⟩
  · rw [main];exact hints
  · rw [main];exact route
  · intro i big
    obtain ⟨lo,ne,no,away⟩:=fix i big
    exact keep i (.inr lo) ne no (.inr away)
  have low:=legal.1
  have dim:=legal.2.1
  refine keep _ (.inr ?_) ?_ ?_ (.inl ?_)
  all_goals
    simp only [Flag.register,queueBase,PortChart.flags,PortChart.archive,physical,header,
        RollRowRoute.fence,RollRowRoute.bank]
    omega

end WordRAM.FieldCPU.ContactSeed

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


theorem contactBlankInstalled (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (weights : Ix b→Word b)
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
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ y.result=X.result ∧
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
  obtain ⟨z,B,j,k,run,fee,mat,live,bound,rate,b0,atExit⟩:=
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
  obtain ⟨y,Y,S',t,last,pay,new,stow,model,data,cur,frame,chart,slab0,pulse,restart⟩:=
    Alumni.contactSigned (halt:=halt) a C weights (renewedInput a front) back fuel coefficient exponent R
      legal re next w charged' hints routes gd phys bl bnd st theRack (length.trans (Nat.le_add_right ..))
      space sp (room j hj).2 cost (Nat.le_of_lt bl.small) rect
  have frame' : Reentry.Frame H Y := ⟨frame.aux.trans au, by rw [←show H₂.main=H.main from ma];exact frame.digit,
    by rw [←show H₂.main=H.main from ma];exact frame.high⟩
  refine ⟨y,Y,S',j,3+(k+((16+13*grand u)+t)),first'.append (run.append (third.append last)),
    by unfold installedNumericFee at *;omega,new,stow,model,data,cur,frame',chart,(by rw [←show H₂.main=H.main from ma];exact pulse),slab0.result.trans b0,hj,restart⟩

end WordRAM.FieldCPU.ContactPeel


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

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactBlankInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
variable {W d halt : Nat}
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

theorem resolvedContactBlank (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u S X)
    (matrix : agrees (src c).front.desk.shelf.M (FiveStore.eval S)
     (src c).front.desk.shelf.rows (src c).front.desk.shelf.cols)
    (next:Reach a.tab sc u (after c))
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (vacant : PortTwin.Vacant (FiveStore.eval S) (src c).board.newGates)
    (resolve:ResolvedRetain a.tab u S X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (repairImage a d front back halt) u (jump X front.length) n₀)
    (size : (repairImage a d front back halt).length≤n₀)
    (expand : ∀j,j*width u.n≤FiveStore.width S+2*(src c).board.newGates.length →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (repairImage a d front back halt)
      (state C H (jump X front.length)) (.step (state C Y (jump y halt))) t ∧
      m₀*width u.n≤FiveStore.width S+2*(src c).board.newGates.length ∧
      t≤repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame H Y ∧ Reentry.Chart (after c) Y.main (physical u.n+1) ∧
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ y.result=X.result ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (repairImage a d front back halt) u (jump y halt)
        (max halt (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0)) := by
  have ok:(src c).Contact sc u:=(WordRelative.Source.cycle c).1.restart.contact
  obtain ⟨bound,slots,more⟩:=aperture legal re next
  obtain ⟨suffix,eq⟩:=repairSuffix a d front back halt
  have hi:(afterRepair a front).length≤n₀:=by
    rw [eq,List.length_append] at size;omega
  have room₀ (j) (mj:j*width u.n≤FiveStore.width S+2*(src c).board.newGates.length):
      Small b (n₀+repairBase a c j+Flag.Recover.fee a.tab true u):=by
    have h:=expand _ mj
    unfold Flag.Fresh.fullFee at h
    exact fit.down (by omega)
  rw [eq] at pre
  obtain ⟨mid,dst,y,B,S',m₀,t,k,first,price,charge,arr,built,pointers,ag,st,live',key,_,marks,money,main,aux,
      h,r,fixed,height,_,_,b1,sealedIn⟩:=repairedNativeBlank a C H weights front suffix legal re w₀ s hints route live
    matrix bound flags countAt seedSeal form vacant slots pre hi room₀
  rw [←eq] at first st
  have used:=Nat.le_trans (Nat.le_add_right ..) built.budget
  have bound₀:=expand _ used
  have cap:n₀≤n:=by omega
  have rs:=(resolve arr built pointers).plug
  let zone:=region a.tab u (src c)
  let G:=assign dst (src c).board.p zone.B ((src c).board.old++(src c).board.new)
  let y':={y with value:=G.value}
  have ix:G.index=dst.index:=(locals _).2.1
  have res:PortGauge.Trim.Resident a.tab u (src c).board zone y':=
    restore (h:=src c) rs (fun i m=>(fixed i m).trans (congrFun ix.symm i))
      (height.trans (congrFun ix.symm _)) rfl
  have countN:count u≤physical u.n:=by
    have z:=legal.2.1;unfold physical ParityPriceDigits.count;unfold Input.n at *;omega
  have init:Start (repairImage a d front back halt) u (jump y' (afterRepair a front).length) n:=
    by
      have p:=raiseStart st (show n₀+repairBase a c m₀+k≤n by omega)
      exact ⟨⟨p.moves.1,p.moves.2⟩,p.prog,p.rows,p.pairs,p.columns⟩
  obtain ⟨z,Y,V,j,due,last,bill,buf,deck,model,route',zero,frame,chart,pulse,b2,jb,finished⟩:=
    contactBlankInstalled (X:=y') (halt:=halt) a C weights (afterRepair a front) back n coefficient exponent R₁
      legal re next ok (freshRange legal re arr) ag marks key countN more live' res ww money h r sealedIn init
      (Nat.le_trans size cap) fit budget room space sp cost rect
  have before:Reentry.Frame H B:=⟨aux,by rw [main],by rw [main];intros;rfl⟩
  exact ⟨z,Y,V,j,_,m₀,first.append last,used,Nat.add_le_add (Nat.add_le_add price charge) bill,
    buf,deck,model,route',zero,before.trans frame,chart,(by rw [←main];exact pulse),b2.trans b1,jb,finished⟩

end WordRAM.FieldCPU.ContactSeed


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

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactBlankInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
variable {W d halt : Nat}
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000


theorem onCanonicalBlank (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X)
    (next:Reach a.tab sc u (after c))
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (resolve:ResolvedRetain a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (repairImage a d front back halt) u (jump X front.length) n₀)
    (size : (repairImage a d front back halt).length≤n₀)
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (repairImage a d front back halt)
      (state C H (jump X front.length)) (.step (state C Y (jump y halt))) t ∧
      m₀*width u.n≤freshLimit c ∧
      t≤repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame H Y ∧ Reentry.Chart (after c) Y.main (physical u.n+1) ∧
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ y.result=X.result ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (repairImage a d front back halt) u (jump y halt)
        (max halt (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0)) := by
  have present:agrees (src c).front.desk.shelf.M
      (FiveStore.eval (FiveStore.initial (src c).front.desk.shelf.M))
      (src c).front.desk.shelf.rows (src c).front.desk.shelf.cols:=by
    rw [FiveStore.initial_exact];intro _ _ _ _;rfl
  have q:=resolvedContactBlank a C H weights front back legal re w₀ s hints route live present next flags
    countAt seedSeal form (canonicalFree c) resolve n₀ n coefficient exponent R₁ ww pre size
    (fun j mj=>expand _ (by rw [←freshExact];exact mj)) fit budget room space sp cost rect
  rw [freshExact] at q
  exact q

end WordRAM.FieldCPU.ContactSeed




#print axioms WordRAM.FieldCPU.ContactSeed.onCanonicalBlank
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

theorem rebaseIntact (C:Codec F f) (weights:Ix b→Word b) (front back:List Code)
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
      HighAt T u Y ∧ Pocket T c Y B name L₀ R w K ∧ B.main=H.main ∧ B.aux=H.aux ∧ Y.result=X.result:=by
  intro L
  rw [←rebaseShape] at pre
  rw [rebaseLength] at len
  have start:(signedFront T (canonFront front)).length+16≤n:=by
    unfold rebaseEnd afterMap at len
    rw [List.length_append,mapLen] at len;omega
  rw [rebaseFee,←Nat.add_assoc] at room
  obtain ⟨Y,B,j,run,fee,buf,hgt,ch,main,aux,res,_,off,st⟩:=
    paidRebase T C weights front back live model (boxed c) p.panel.decoder p.current
      p.charged size (mapFigures legal high).1 pre start len (room.down (by omega)) room
  rw [rebaseShape,←rebaseLength] at run st
  rw [Nat.add_assoc n] at st
  rw [Nat.add_assoc (mapSetupFee _)] at fee
  exact ⟨Y,B,j,run,fee,st,buf,hgt,Nat.le_trans high (Nat.le_trans (Nat.le_add_right ..) hgt),
    p.move legal high ch main off,main,aux,res⟩

end WordRAM.FieldCPU.ContactSeed


namespace WordRAM.Native.Consult.Track
open ParityRectRun (jump)
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}

open FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart contactStart meeting)
variable {resume halt alt : Nat} {init extra : List Code} {ex₀ : Exits}
set_option maxRecDepth 9500


open Cross (FrameIn)
open WordRelative.Source (contactAt after account)
open WordSize (maxPrice)
open PortController (grand)
open Linear (RoomFor)
open FieldCPU.Gift.Restore (ceiling allowance)
open FieldCPU.Gift (Charged)
variable {c : PortChart.Exit.RoundState.Rotor.Cursor sc inp} {W : Nat}

open Low32.Chrono.Tint.Alumni (Hints src)
open FieldCPU.DonorScan (stateIndex)
open Low32.Chrono.Tint.Alumni



open FieldCPU.ContactSeed (rebaseCode rebased rebaseFee rebaseIntact Pocket HighAt)


open FieldCPU.Gift.Restore (visit regenerateSaved Open)

theorem directIntact (r:Open T C inp sc (contactAt c).x name S x X σ H n Q V M D₀ m K)
    (weights:Ix b→Word b)
    (pos:σ.pc.val=front.length)
    (rows:tracks H.main 0 (physical inp.n) (number (contactAt c).x.line.desk))
    (routes:Low32.Chrono.Record.Data H.main (physical inp.n) (contactAt c).x)
    (start:Start (directEnd T front++back) inp (pack x X front.length) n)
    (len:(directEnd T front).length≤n)
    (room:Small b 66)
    (space₁:Small b (ceiling T inp front n m+8484*inp.n+154+Flag.charge T c+rebaseFee T inp.n))
    (head₁:Small b (header T+5)) (busy:0<(after c).debt inp)
    (input:WordSize.Axis.Integers sc inp W)
    (room₁:grand inp*(maxPrice inp W+maxPrice inp W)≤K)
    (baseHigh:directory T inp.n+physical inp.n*physical inp.n≤X.ix (header T+1))
    (safe:RoomFor b 3 1 K (highWidth inp) 1 1):
    let fuel:=ceiling T inp front n m
    let R:=directEnd T front
    ∃(B:File b) (Y:Ctrl F P) (i j t:Nat) (L₀:Nat→Nat→Int),
      Run C (env C inp weights) (R++back) ⟨σ,H⟩ (.step (state C B (jump Y R.length))) (i+j+t) ∧
      i≤allowance inp m+350000*(grand inp*grand inp*highWidth inp)+Signals.cap c ∧
      j≤Flag.charge T c ∧ t≤rebaseFee T inp.n+11 ∧
      Start (R++back) inp (jump Y R.length) (fuel+8484*inp.n+154+Flag.charge T c+rebaseFee T inp.n) ∧
      PortClip.Live T inp (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      HighAt T inp Y ∧ X.ix (header T+1)+physical inp.n*physical inp.n≤Y.index (header T+1) ∧
      Pocket T c Y B name L₀ (highRows inp) (highWidth inp) K ∧
      (∀i j,get B.main .gram 7 i j=get H.main .gram 7 i j) ∧
      (∀i,get B.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ Y.result=x.result:=by
  intro fuel R
  let L:=directStep T front
  let D:=directMark T front
  let early:=FieldCPU.Gift.Restore.exit T front
  let f₀:=fuel+8484*inp.n+154
  let prog₀:=R++back
  have sp:Small b f₀:=space₁.down (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  have long:L.length+104≤f₀:=by
    have e:D.length=L.length+104:=Flag.afterLength _ _ _
    have h:D.length≤R.length:=by unfold R directEnd rebased;rw [List.length_append];exact Nat.le_add_right ..
    unfold f₀ fuel Gift.Restore.ceiling;change R.length≤n at len;omega
  have length:L.length=early.length+6:=by rw [show L=early++Signals.code T by rfl,List.length_append,Signals.length]
  obtain ⟨post,e⟩:=directLayout T front back
  rw [e] at start
  obtain ⟨B,Y,i,L₀,run,price,pre,z,trail,bf,_,ix,_,_,d2,_,ds,d5,kept⟩:=
    regenerateSaved r pos start sp head₁ weights busy input room₁ safe
  rw [←e] at run pre
  have here:=stateIndex (x:=pack x Y early.length) C (room.down (show 16≤66 by decide))
    (sp.down (pre.moves.2 16))
  have dim:=stateIndex (x:=pack x Y early.length) C (head₁.down (show header T≤header T+5 by omega))
    (sp.down (pre.moves.2 (header T)))
  have tail:∃tail,prog₀=early++Signals.code T++tail:=by
    simp only [prog₀,R,directEnd,rebased,directMark,Flag.afterMark,directStep,early,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨tail,eq⟩:=tail
  obtain ⟨Y',n',added,paid,keep,charge,hints,route⟩:=Signals.install (codec:=C) (I:=env C inp weights)
    early tail (sp.down (show early.length+5≤f₀ by omega)) r.en.legal r.en.reached z trail
    rows r.bank.mask routes (here.trans d2) (dim.trans d5)
  rw [←eq,←length] at added
  have landed:Start prog₀ inp (pack x Y L.length) f₀:=
    ⟨⟨by change L.length≤_;omega,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  have frame:=Signals.other keep.main room
  have g:Gift.Trail c H Y':=by
    constructor
    · intro j i;rw [frame 8 (by decide),trail.live]
    intro i mi;rw [frame 11 (by decide),trail.runs _ mi]
  have bound:Y.ix (header T+1)=X.ix (header T+1):=by
    have hi:=head₁.down (show header T+1≤header T+5 by omega)
    rw [ix _ hi (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)]
    exact r.shown.keep _ hi (by unfold Arena.pinned directory;omega)
  have ext:=Flag.extent (X:=Y) (T:=T) r.en.legal (by rw [bound];exact baseHigh)
  let postMark:=rebaseCode T D++back
  have postEq:prog₀=D++postMark:=by unfold prog₀ R directEnd rebased postMark;rw [List.append_assoc]
  rw [postEq] at landed
  obtain ⟨top,model,small⟩:=r.model
  obtain ⟨A,Z,j,ev,fee,st,b₁,key,_,flags,zz,z₁,z₂,f,p,off,_,_⟩:=
    Flag.native16 (codec:=C) (I:=env C inp weights) true L postMark
      r.en.legal r.en.reached charge hints g rows ds model.toIndexed route bf d2 ext landed
      (by unfold f₀;omega) long sp
  change Run _ _ (D++postMark) _ _ _ at ev
  change Start (D++postMark) _ _ _ at st
  rw [←postEq] at ev st
  let U:=pack x Z D.length
  have panel:Pocket T c U A name L₀ (highRows inp) (highWidth inp) K:=by
    refine ⟨zz,z₁,z₂,?_,p,?_,key,Flag.Outside.kept r.en.legal off kept⟩
    · intro k mk
      rw [f.main.gr 8 (room.down (by decide)) 0 (room.down (by decide)) (by decide),g.live]
      exact rows _ mk
    simp [Flag.address] at flags
    exact flags
  have ext₀:Z.ix (header T+1)=X.ix (header T+1):=
    (off _ (Flag.Outside.headerAt T inp)).trans bound
  have high:HighAt T inp U:=by unfold HighAt;change _≤Z.ix _;rw [ext₀];exact baseHigh
  have le:R.length≤f₀+Flag.charge T c:=by unfold f₀ fuel Gift.Restore.ceiling;change R.length≤n at len;omega
  obtain ⟨W,B',t,r₂,cost,s₂,live,raised,hh,same,main,_,res⟩:=rebaseIntact (X:=U) C weights D back
    r.en.legal b₁ model panel small high (DonorScan.raiseStart st (Nat.add_le_add_left fee _)) le space₁
  refine ⟨B',W,_,j,t,L₀,((run.append added).append ev).append r₂,Nat.add_le_add price paid,
    fee,cost,s₂,live,hh,?_,same,?_,?_,res⟩
  · rw [←ext₀];exact raised
  · intro u v;rw [main,Flag.whole f.main room 7 (by decide),frame 7 (by decide),z.history 7 (.inl rfl)]
  intro i;rw [main,f.main.gr 8 (room.down (by decide)) 4 (room.down (by decide)) (by decide),g.live]

end WordRAM.Native.Consult.Track

namespace WordRAM.Native.Consult.Track
open ParityRectRun (jump)
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}

open FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart contactStart meeting)
variable {resume halt alt : Nat} {init extra : List Code} {ex₀ : Exits}
set_option maxRecDepth 9500


open Cross (FrameIn)
open WordRelative.Source (contactAt after account)
open WordSize (maxPrice)
open PortController (grand)
open Linear (RoomFor)
open FieldCPU.Gift.Restore (ceiling allowance)
open FieldCPU.Gift (Charged)
variable {c : PortChart.Exit.RoundState.Rotor.Cursor sc inp} {W : Nat}

open Low32.Chrono.Tint.Alumni (Hints src)
open FieldCPU.DonorScan (stateIndex)
open Low32.Chrono.Tint.Alumni



open FieldCPU.ContactSeed (rebaseCode rebased rebaseFee rebaseIntact Pocket HighAt)


open FieldCPU.Gift.Restore (visit regenerateSaved Open)


open WordAudit.Clock.Agenda
open Bias.Pay.Cycle (closeCount)
variable {maxRows dest:Nat} {L U:Nat→Nat}

theorem Sent.rebaseClean (r:Sent T C inp sc (contactAt c).x name S x X σ H n m K prog front)
    (empty:x.result=[])
    (pulse:Low32.Chrono.Relay.Table H.main)
    (weights:Ix b→Word b) (site:∃suffix,prog=sendAt T front++suffix) (le:prog.length≤n)
    (room:Small b 66)
    (space₁:Small b (ceiling T inp front n m+8484*inp.n+154+Flag.charge T c+rebaseFee T inp.n))
    (head₁:Small b (header T+5)) (busy:0<(after c).debt inp)
    (input:WordSize.Axis.Integers sc inp W)
    (room₁:grand inp*(maxPrice inp W+maxPrice inp W)≤K)
    (baseHigh:directory T inp.n+physical inp.n*physical inp.n≤X.ix (header T+1))
    (safe:RoomFor b 3 1 K (highWidth inp) 1 1):
    let fuel:=ceiling T inp front n m
    let R:=sendAt T front
    ∃(B:File b) (Y:Ctrl F P) (i j t:Nat) (L₀:Nat→Nat→Int),
      Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C B (jump Y R.length))) (i+j+t) ∧
      i≤allowance inp m+350000*(grand inp*grand inp*highWidth inp)+Signals.cap c ∧
      j≤Flag.charge T c ∧ t≤rebaseFee T inp.n+11 ∧
      Start prog inp (jump Y R.length) (fuel+8484*inp.n+154+Flag.charge T c+rebaseFee T inp.n) ∧
      PortClip.Live T inp (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      HighAt T inp Y ∧ X.ix (header T+1)+physical inp.n*physical inp.n≤Y.index (header T+1) ∧
      Pocket T c Y B name L₀ (highRows inp) (highWidth inp) K ∧
      Chrono.Index H.main (physical inp.n) (src c).ledger ∧
      ContactSeed.CopyMap.History H.main (src c).ledger (physical inp.n) ∧
      (∀i j,get B.main .gram 7 i j=get H.main .gram 7 i j) ∧
      (∀i<physical inp.n,get B.main .gram 7 (physical inp.n+1) i=
        ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1) ∧ Low32.Chrono.Relay.Table B.main ∧ Y.result=[]:=by
  intro fuel R
  obtain ⟨_,_,_,_,z⟩:=r.openAt
  obtain ⟨tail,eq⟩:=site
  have st:=r.start
  rw [eq] at st le
  rw [List.length_append] at le
  obtain ⟨B,Y,i,j,t,L₀,ev,b₁,b₂,b₃,h,live,high,h₁,pack₁,same,guarded,res⟩:=
    directIntact (back:=tail) z weights r.pos r.rows r.routes st (Nat.le_trans (Nat.le_add_right ..) le)
      room space₁ head₁ busy input room₁ baseHigh safe
  rw [eq]
  refine ⟨B,Y,i,j,t,L₀,ev,b₁,b₂,b₃,h,live,high,h₁,pack₁,z.bank.mask,r.history,same,?_,fun i hi=>by rw [guarded];exact pulse i hi,res.trans empty⟩
  intro i hi
  exact (same _ _).trans (r.copy _ hi)

end WordRAM.Native.Consult.Track


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open _root_.WordAudit.Clock.Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}



open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {s:Machine b f} {advanceCost:Invoice F P → Nat}

open Low32.Chrono.Tint.Alumni (src)
open Low32.Chrono.Tint.Alumni
open ParityRectRun (jump)
open Consult.Track (sendAt)
open FieldCPU.DonorScan (raiseStart)
open WordSize (maxPrice)
open Gift.Restore (ceiling)
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000


variable {time space:Nat}
theorem phaseBusyBlank (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code)
    (allow:Allow b a.tab u W K) (wt:WordSize.Axis.Integers sc u W)
    (limit:grand u*(maxPrice u W+maxPrice u W)≤K)
    (head:Small b (header a.tab+5)) (busy:0<(after c).debt u):
    let f:=campusFront a ex resume halt alt init middle through
    let pc:=f.length
    let front:=Consult.Track.crossed a.tab (f++block a pc rise seedPc) q
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    rise≤prog.length →
    ArrivedRelay C weights prog a.tab sc u c s (successAt a pc) K time space →
    let fuel:=Gift.Restore.ceiling a.tab u front space (hardMax u)+8484*u.n+154+Flag.charge a.tab c+rebaseFee a.tab u.n
    Small b fuel →
    ∃(B A₀:File b) (Y:Ctrl F P) (i:Nat) (name:Nat→Nat) (L₀:Nat→Nat→Int),
      Run C (env C u weights) prog s (.step (FieldCPU.state C B (jump Y (sendAt a.tab front).length))) i ∧
      i≤time+(Gift.Restore.allowance u (hardMax u)+350000*(grand u*grand u*highWidth u)+Signals.cap c+
        Flag.charge a.tab c+(rebaseFee a.tab u.n+11)) ∧
      Start prog u (jump Y (sendAt a.tab front).length) fuel ∧
      PortClip.Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      HighAt a.tab u Y ∧
      directory a.tab u.n+physical u.n*physical u.n+physical u.n*physical u.n≤Y.index (header a.tab+1) ∧
      Pocket a.tab c Y B name L₀ (highRows u) (highWidth u) K ∧
      Chrono.Index A₀.main (physical u.n) (src c).ledger ∧
      ContactSeed.CopyMap.History A₀.main (src c).ledger (physical u.n) ∧
      (∀i j,get B.main .gram 7 i j=get A₀.main .gram 7 i j) ∧
      (∀i<physical u.n,get B.main .gram 7 (physical u.n+1) i=
        ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1) ∧ Low32.Chrono.Relay.Table B.main ∧ Y.result=[]:=by
  intro f pc front prog no landed fuel budget
  obtain ⟨o,j,z,run,h,g,bound⟩:=landed
  have plan:=probePlan a d ex resume halt alt q dest rise seedPc init middle through back no
  obtain ⟨_,_,_,_,_,e,pre,tail⟩:=onClock a d ex resume halt alt q dest rise seedPc init middle through back
  obtain ⟨control,B,Z,name,S,l,eq,visit,high,empty,blank,len,lim,pulse⟩:=h.sent (front:=front) plan e
  rw [eq] at run
  have up:Gift.Restore.allowance u l≤Gift.Restore.allowance u (hardMax u):=by
    unfold Gift.Restore.allowance
    omega
  have mono:Gift.Restore.ceiling a.tab u front z l≤Gift.Restore.ceiling a.tab u front space (hardMax u):=by
    unfold Gift.Restore.ceiling
    omega
  have le:Gift.Restore.ceiling a.tab u front z l+8484*u.n+154+Flag.charge a.tab c+rebaseFee a.tab u.n≤fuel:=by
    unfold fuel
    omega
  obtain ⟨J,y,t,r,v,L₀,fin,fee,mask,comp,st,live,hi,lift,post⟩:=
    visit.rebaseClean empty pulse weights pre len (allow.wide.digitSum.down (by decide)) (budget.down le) head
      busy wt limit high allow.triple
  refine ⟨J,B,y,j+(t+r+v),name,L₀,run.append fin,Nat.add_le_add g ?_,raiseStart st le,
    live,hi,Nat.le_trans (Nat.add_le_add_right high _) lift,post⟩
  exact Nat.add_le_add (Nat.add_le_add (fee.trans (by omega)) mask) comp


end WordAudit.Clock.Agenda.Send

#print axioms WordAudit.Clock.Agenda.Send.phaseBusyBlank
namespace WordRAM.FieldCPU.ContactSeed.Returning
open WordRAM.FieldCPU.ContactSeed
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

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactFromInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
open _root_.WordRAM.Native.Bias.Account

open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read)
open PortController (grand)
open WordOrbit.Address (axes)
open WordRelative.Source
set_option maxHeartbeats 2600000
variable {W d halt:Nat}
variable {H Z:File b} {T:TensorBlocks.Table} {p q r:Nat}

open WordSize (maxPrice)
open WordOrbit.Raw (LowBank)
open _root_.WordRAM.Native.Low32.Salary.Gather (desc)
open _root_.WordRAM.Native.Bias (Focused)
open _root_.WordRAM.Native.Bias.Pay.Cycle (Fixed)
open _root_.WordRAM.Native.Bias.Account (Ledger)
open _root_.WordRAM.Native.Centers (Archived)
open ContactPeel (afterBitmap)
variable {C:Codec F f} {I:InputROM b f} {Q:File b} {price:Nat}


variable {σ:Ordinary.State b f}


/-- A single code image carries charged price registers across field compaction,
then reconstructs the active Gram table and both logical and physical side data.
There is no post-compaction price or storage premise. -/
theorem canonicalBlank (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (dest:Nat) (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W)
    (priceRoom:Seeds.Room b w (WordRenewRoom.cap u W) R (2000*grand u+10) price)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X)
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (resolve:ResolvedRetain a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (built a d front back dest) u (jump X (front.length+177)) n₀)
    (size : (built a d front back dest).length≤n₀)
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (built a d front back dest)
      (state C H (jump X (front.length+177))) (.step (state C Y (jump y dest))) t ∧
      m₀*width u.n≤freshLimit c ∧
      t≤176+(repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁))+348+Rise.returnCost c R w price ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y R w (WordRenewRoom.cap u W) ∧
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ y.result=X.result ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (built a d front back dest) u (jump y dest)
        (max dest (max front.length (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))) := by
  let hd:=front++frame a.tab front.length dest
  let prog:=built a d front back dest
  have len:hd.length=front.length+178:=by unfold hd;rw [List.length_append,length]
  obtain ⟨tail,e⟩:=frontAt a d front back dest
  have h:front.length+178≤n₀:=by
    have k:=size;rw [e,List.length_append,List.length_append,length] at k;omega
  have earlier:n₀≤n:=by have k:=expand 0 (by simp);omega
  have pc:Small b (front.length+177):=fit.down (by omega)
  have getpark:prog.getD (front.length+177) (.ordinary .abort)=.execute true Reentry.park:=by
    rw [show prog=_ from e];exact parkAt _ _ _ _
  obtain ⟨B,first,wb,saved,eq⟩:=parked (C:=C) (I:=⟨Ordinary.image b C u,weights⟩) (X:=X)
    w₀ pc getpark
  have pre':Start prog u (jump X hd.length) n₀:=
    ⟨⟨show hd.length≤n₀ by omega,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  have next:Reach a.tab sc u (after c):=(en.reenter busy).reached
  obtain ⟨y,Y,S',j,t,m₀,tr,old,charge,al,st,ag,data,_,kept,chart,pulse,rst,jb,stop⟩:=
    onCanonicalBlank (halt:=front.length) (d:=d) a C B weights hd back en.legal en.reached wb
      (by rw [eq];exact s) (by rw [eq];exact hints) (by rw [eq];exact route) live next flags countAt
      seedSeal form resolve n₀ n coefficient exponent R₁ ww pre' size expand fit budget room space sp cost rect
  have big:3*maxPrice u W≤WordRenewRoom.cap u W:=by
    have g:1≤grand u:=by have z:=en.legal.1;unfold grand;omega
    exact Nat.mul_le_mul_right _ (show 3≤32*grand u by omega)
  have atN:Small b (header a.tab):=sp.down (by unfold Alumni.peak Alumni.block directory;omega)
  have safe:Small b (max front.length (visited a c (Alumni.block a.tab u)
      (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0)):=by
    have q:=(room j jb).2
    unfold Small at pc q ⊢;omega
  change Start (built a d front back dest) u _ _ at stop
  rw [e] at stop
  obtain ⟨D,q,run,fee,res,cell,lv,sto,fin⟩:=dispatchSigned (C:=C) (I:=⟨Ordinary.image b C u,weights⟩)
    front tail dest pc en busy input big priceRoom wb saved kept chart data st al stop safe atN
  rw [←e] at run fin
  rw [len] at tr
  refine ⟨_,D,S',j,_,m₀,first.append (tr.append run),old,?_,lv,sto,ag,res,(fun i=>by rw [cell,pulse,eq]),rst,jb,fin⟩
  omega


end WordRAM.FieldCPU.ContactSeed.Returning


namespace WordRAM.FieldCPU.ContactSeed.Returning
open WordRAM.FieldCPU.ContactSeed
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

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactFromInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
open _root_.WordRAM.Native.Bias.Account

open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read)
open PortController (grand)
open WordOrbit.Address (axes)
open WordRelative.Source
set_option maxHeartbeats 2600000
variable {W d halt:Nat}
variable {H Z:File b} {T:TensorBlocks.Table} {p q r:Nat}

open WordSize (maxPrice)
open WordOrbit.Raw (LowBank)
open _root_.WordRAM.Native.Low32.Salary.Gather (desc)
open _root_.WordRAM.Native.Bias (Focused)
open _root_.WordRAM.Native.Bias.Pay.Cycle (Fixed)
open _root_.WordRAM.Native.Bias.Account (Ledger)
open _root_.WordRAM.Native.Centers (Archived)
open ContactPeel (afterBitmap)
variable {C:Codec F f} {I:InputROM b f} {Q:File b} {price:Nat}


variable {σ:Ordinary.State b f}

theorem historyBlank (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (left right back : List Code)
    (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W)
    (priceRoom:Seeds.Room b w (WordRenewRoom.cap u W) R (2000*grand u+10) price)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X)
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (resolve:ResolvedRetain a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (historical a d left right back) u (jump X ((stair a.tab left right).length+177)) n₀)
    (size : (historical a d left right back).length≤n₀)
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (historical a d left right back)
      (state C H (jump X ((stair a.tab left right).length+177))) (.step (state C Y (jump y (left.length+2)))) t ∧
      m₀*width u.n≤freshLimit c ∧
      t≤176+(repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁))+348+Rise.returnCost c R w price+(43+(physical u.n-(after c).book.cs.length)*87) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y R w (WordRenewRoom.cap u W) ∧
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ y.result=X.result ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (historical a d left right back) u (jump y (left.length+2))
        (max left.length (max (stair a.tab left right).length (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))) := by
  let front:=stair a.tab left right
  obtain ⟨y,Y,S',j,t,m₀,tr,old,charge,al,st,ag,data,pulse,rst,jb,stop⟩:=
    canonicalBlank (d:=d) a C H weights front back left.length en busy input priceRoom w₀ s hints route live
      flags countAt seedSeal form resolve n₀ n coefficient exponent R₁ ww pre size expand fit budget room
      space sp cost rect
  obtain ⟨tail,layout⟩:=frontAt a d front back left.length
  have len:front.length=left.length+2+right.length:=by
    unfold front stair;rw [List.length_append,List.length_append];rfl
  have ee:built a d front back left.length=left++Return.Inactive.program a.tab++
      (right++frame a.tab front.length left.length++tail):=by
    rw [layout];simp only [front,stair,List.append_assoc]
  have h:left.length+2≤n₀:=by
    have k:=size;change (built a d front back left.length).length≤n₀ at k
    rw [layout,List.length_append,List.length_append,len] at k;omega
  have earlier:n₀≤n:=by have k:=expand 0 (by simp);omega
  have atN:Small b (header a.tab):=sp.down (by unfold Alumni.peak Alumni.block directory;omega)
  have phys:Small b (physical u.n):=sp.down (by unfold Alumni.peak;omega)
  have hdr:Probe.index (lower b C y) (header a.tab)=physical u.n:=
    (DonorScan.stateIndex C atN (show Small b (y.index (header a.tab)) by change Small b ((tape y).ix (header a.tab));rw [al.live.dim];exact phys)).trans al.live.dim
  obtain ⟨D,run,fresh,hist,ret,_⟩:=Return.Inactive.fresh (codec:=C) (I:=⟨Ordinary.image b C u,weights⟩)
    a.tab left (right++frame a.tab front.length left.length++tail) (fit.down (by omega))
    hdr phys en.legal (en.reenter busy).reached data
  rw [←ee] at run
  refine ⟨y,D,S',j,_,m₀,tr.append run,old,Nat.add_le_add charge (Nat.le_refl _),al,st,ag,fresh,fun i=>(ret.gr 8 (w₀.reg.fixed.space.down (by decide)) (by decide) 4 i).trans (pulse i),rst,hist,jb,?_⟩
  have s₀:left.length+2≤front.length:=by omega
  exact ⟨⟨s₀.trans ((le_max_left _ _).trans (le_max_right _ _)),stop.moves.2⟩,
    stop.prog,stop.rows,stop.pairs,stop.columns⟩


end WordRAM.FieldCPU.ContactSeed.Returning



namespace WordRAM.FieldCPU.ContactSeed.Returning
open WordRAM.FieldCPU.ContactSeed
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

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactFromInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
open _root_.WordRAM.Native.Bias.Account

open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read)
open PortController (grand)
open WordOrbit.Address (axes)
open WordRelative.Source
set_option maxHeartbeats 2600000
variable {W d halt:Nat}
variable {H Z:File b} {T:TensorBlocks.Table} {p q r:Nat}

open WordSize (maxPrice)
open WordOrbit.Raw (LowBank)
open _root_.WordRAM.Native.Low32.Salary.Gather (desc)
open _root_.WordRAM.Native.Bias (Focused)
open _root_.WordRAM.Native.Bias.Pay.Cycle (Fixed)
open _root_.WordRAM.Native.Bias.Account (Ledger)
open _root_.WordRAM.Native.Centers (Archived)
open ContactPeel (afterBitmap)
variable {C:Codec F f} {I:InputROM b f} {Q:File b} {price:Nat}


variable {σ:Ordinary.State b f}



theorem paidLinkBlank (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (base right back : List Code)
    (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W)
    (priceRoom:Seeds.Room b w (WordRenewRoom.cap u W) R (2000*grand u+10) price)
    (pre : Pocket a.tab c X H name L₀ R w (WordRenewRoom.cap u W))
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X)
    (done : _root_.WordRAM.FieldCPU.ContactSeed.CardWords.Formed a.tab u (src c) X)
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (start : Start (ramp a d base right back) u (jump X base.length) n₀)
    (size : (ramp a d base right back).length≤n₀)
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (ramp a d base right back)
      (state C H (jump X base.length)) (.step (state C Y (jump y (base.length+3)))) t ∧
      m₀*width u.n≤freshLimit c ∧
      t≤1+176+(repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁))+348+Rise.returnCost c R w price+(43+(physical u.n-(after c).book.cs.length)*87) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y R w (WordRenewRoom.cap u W) ∧
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ y.result=X.result ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (ramp a d base right back) u (jump y (base.length+3))
        (max (stepIn base right).length (max (stair a.tab (stepIn base right) right).length (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))) := by
  let left:=stepIn base right
  let prog:=ramp a d base right back
  have num:n₀≤n:=by have e:=expand 0 (by simp);omega
  have pos:=(rampStart a d base right back).1
  have pc:(stair a.tab left right).length+177≤n₀:=pos.trans size
  have p:base.length≤n₀:=by
    rw [rampLength] at pos
    exact Nat.le_trans (by omega) size
  have jumpRun:=entryJump (C:=C) (I:=⟨Ordinary.image b C u,weights⟩) (H:=H) (X:=X)
    a d base right back (fit.down (p.trans num))
  have newStart:Start prog u (jump X ((stair a.tab left right).length+177)) n₀:=
    ⟨⟨pc,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  have resolve:ResolvedRetain a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X (src c):=by
    intro z U W j arr build keep
    exact _root_.WordRAM.FieldCPU.ContactSeed.CardWords.physicalInstalledRetained en.legal done arr build keep
  obtain ⟨y,Y,S',j,t,m₀,tr,used,bill,buf,wired,agree,fresh,gu,rst,hist,bound,st⟩:=
    historyBlank (d:=d) a C H weights left right back en busy input priceRoom pre.charged pre.panel
      pre.hints pre.route live pre.flags pre.countAt pre.archive.2 done.blanks resolve n₀ n
      coefficient exponent R₁ ww newStart size expand fit budget room space sp cost rect
  have out:left.length+2=base.length+3:=by unfold left;rw [stepLength]
  rw [out] at tr st
  change Run _ _ prog _ _ _ at tr jumpRun
  exact ⟨y,Y,S',j,_,m₀,jumpRun.append tr,used,by omega,buf,wired,agree,fresh,gu,rst,hist,bound,st⟩

end WordRAM.FieldCPU.ContactSeed.Returning

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Layout (Loaded Point totalLen extent)
open WordRAM.Native.Low32.Chrono.Tint.Alumni (dimensions)
open WordRelative.Source (Reach contactAt after)
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortBill (physical)
open PortClip (Live)
open StencilPort (header)
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {X : Ctrl F P} {b f n : Nat}
  {H A₀ : File b} {C : Codec F f} {c : Cursor sc u} {t : TensorBlocks.Table}
  {name : Nat→Nat} {L : Nat→Nat→Int} {R w K : Nat} {S : FiveStore.Store F}

theorem deckNextBlank (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach t sc u (contactAt c).x) (contact : (src c).Contact sc u)
    (loaded : Alumni.Flag.Layout.Loaded t c X) (point : Alumni.Flag.Layout.Point X.index t c) (pre : Pocket t c X H name L R w K)
    (live : Live t u S X) (room : HighAt t u X)
    (plan : Alumni.Plan H.env c)
    (old : Low32.Chrono.Index A₀.main (physical u.n) (src c).ledger)
    (history : CopyMap.History A₀.main (src c).ledger (physical u.n))
    (same : ∀i j,get H.main .gram 7 i j=get A₀.main .gram 7 i j)
    (copy : ∀i<physical u.n,get H.main .gram 7 (physical u.n+1) i=
      ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1)
    (axes : (rack (src c).board).rows.length+(rack (src c).board).cols.length≤physical u.n)
    (area : (region t u (src c)).A≤X.index (header t+1))
    (len : (deckFront t front).length≤n)
    (start : Start (deckFront t front++back) u (jump X front.length) n)
    (space : Small b (n+(13+99*physical u.n)+3+count c*fee (physical u.n)))
    (high : Small b (physical u.n+1)) :
    ∃Y B q,Run C ⟨image b C u,weights⟩ (deckFront t front++back)
      (state C H (jump X front.length)) (.step (state C B (jump Y (deckFront t front).length))) q ∧
      q≤20+99*physical u.n+count c*fee (physical u.n) ∧
      Start (deckFront t front++back) u (jump Y (deckFront t front).length) (n+q) ∧
      Formed t u (src c) Y ∧ Pocket t c Y B name L R w K ∧ Live t u S Y ∧ HighAt t u Y ∧ (∀i,get B.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ Y.result=X.result := by
  rw [←afterDeckEq] at start
  rw [deckFrontLen] at len
  obtain ⟨Y,B,q,run,cost,done,formed,bank,frame,field,_,rst⟩:=
    loadedDeck (C:=C) weights front back legal re contact loaded point plan pre.panel.old old history same copy
      axes area live.live.dim len start space high
  obtain ⟨ready,lv,hg⟩:=Pocket.afterDeck legal pre live room bank field area frame
  rw [afterDeckEq,←deckFrontLen] at run done
  exact ⟨Y,B,q,run,cost,done,formed,ready,lv,hg,bank.names 4,rst⟩


end WordRAM.FieldCPU.ContactSeed.CardWords

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Layout (landed landedLen allowance)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
open WordRelative.Source (Reach contactAt after)
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortBill (physical)
open PortClip (Live)
set_option maxHeartbeats 1200000
set_option maxRecDepth 9300
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b f n : Nat} {X : Ctrl F P} {H A₀ : File b} {C : Codec F f}
  {name : Nat→Nat} {L : Nat→Nat→Int} {R w K : Nat} {S : FiveStore.Store F}

/-- Once the signed contact layout and old cuts are retained, the native
continuation creates its own seven-word cards and masks before installing
a resumed search. The code may be appended to any real contact prefix. -/
theorem layoutDeckBlank (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach T sc u (contactAt c).x) (next : Reach T sc u (after c))
    (contact : (src c).Contact sc u)
    (pre : Pocket T c X H name L R w K) (live : Live T u S X) (high : HighAt T u X)
    (old : Low32.Chrono.Index A₀.main (physical u.n) (src c).ledger)
    (history : CopyMap.History A₀.main (src c).ledger (physical u.n))
    (same : ∀i j,get H.main .gram 7 i j=get A₀.main .gram 7 i j)
    (copy : ∀i<physical u.n,get H.main .gram 7 (physical u.n+1) i=
      ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1)
    (pc : (deckFront T (landed T front)).length≤n)
    (fit : Small b (n+2*allowance T u.n+((13+99*physical u.n)+3+count c*fee (physical u.n))))
    (space : Small b (physical u.n+1))
    (start : Start (deckFront T (landed T front)++back) u (jump X front.length) n) :
    let base := deckFront T (landed T front)
    ∃Y B j q,Run C ⟨image b C u,weights⟩ (base++back)
      (state C H (jump X front.length)) (.step (state C B (jump Y base.length))) (j+q) ∧
      j≤2*allowance T u.n ∧ q≤20+99*physical u.n+count c*fee (physical u.n) ∧
      Start (base++back) u (jump Y base.length) (n+j+q) ∧
      Formed T u (src c) Y ∧ Pocket T c Y B name L R w K ∧ Live T u S Y ∧ HighAt T u Y ∧ (∀i,get B.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ Y.result=X.result := by
  intro base
  let D:=landed T front
  let sf:=deckSuffix T D++back
  have code : base++back=D++sf := by
    have e : base=D++deckSuffix T D := deckSuffixEq T D
    rw [e,List.append_assoc]
  have len : front.length+253≤n := by
    rw [←landedLen T front]
    exact Nat.le_trans (by
      change D.length≤base.length
      rw [show base=D++deckSuffix T D from deckSuffixEq T D,List.length_append]
      exact Nat.le_add_right _ _) pc
  rw [code] at start
  obtain ⟨Z,A,j,lay,bill,st,now,hi,pocket,main,_,plan,_,loaded,point,_,_,rst₀⟩:=
    Alumni.Flag.Layout.landing (codec:=C) (I:=⟨image b C u,weights⟩)
      (front:=front) (back:=sf) legal re next pre live high start len (fit.down (by omega))
  have old' : ∀i j,get A.main .gram 7 i j=get A₀.main .gram 7 i j := by
    rw [main]
    exact same
  have copy' : ∀i<physical u.n,get A.main .gram 7 (physical u.n+1) i=
      ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1 := by
    rw [main]
    exact copy
  change Run _ _ (D++sf) _ _ _ at lay
  change Start (D++sf) u (jump Z D.length) _ at st
  rw [←code] at lay st
  obtain ⟨l,h⟩:=loadBounds legal next hi
  have word : Small b (n+j+(13+99*physical u.n)+3+count c*fee (physical u.n)) :=
    fit.down (by omega)
  obtain ⟨Y,B,q,run,t,upd,formed,final,live',high',pulse,rst₁⟩:=
    deckNextBlank (C:=C) weights D back legal re contact loaded point pocket now hi plan old history old' copy'
      l h (Nat.le_trans pc (Nat.le_add_right _ _)) st word space
  exact ⟨Y,B,j,q,lay.append run,bill,t,upd,formed,final,live',high',(by rw [←main];exact pulse),rst₁.trans rst₀⟩

end WordRAM.FieldCPU.ContactSeed.CardWords

namespace WordRAM.FieldCPU.ContactSeed.Returning
open WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase)
open PortChart.Exit (Harvest Contact)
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

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactFromInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
open _root_.WordRAM.Native.Bias.Account

open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read)
open PortController (grand)
open WordOrbit.Address (axes)
open WordRelative.Source
set_option maxHeartbeats 2600000
variable {W d halt:Nat}
variable {H Z:File b} {T:TensorBlocks.Table} {p q r:Nat}

open WordSize (maxPrice)
open WordOrbit.Raw (LowBank)
open _root_.WordRAM.Native.Low32.Salary.Gather (desc)
open _root_.WordRAM.Native.Bias (Focused)
open _root_.WordRAM.Native.Bias.Pay.Cycle (Fixed)
open _root_.WordRAM.Native.Bias.Account (Ledger)
open _root_.WordRAM.Native.Centers (Archived)
open ContactPeel (afterBitmap)
variable {C:Codec F f} {I:InputROM b f} {Q:File b} {price:Nat}


variable {σ:Ordinary.State b f}




open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Layout (landed allowance)
variable {A₀ : File b} {S₀ : FiveStore.Store F}
/-- One fixed suffix: signed archive and copied card materialization, exact
old-pair peel/twin install, sparse price normalization, and live return.
The last word executed is an actual jump to the caller's common reentry. -/
theorem paidTailBlank (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (weights : Ix b→Word b) (front back : List Code) (dest : Nat)
    (en : Enabled a.tab sc u (contactAt c).x) (busy : 0<(after c).debt u) (contact : (src c).Contact sc u)
    (input : WordSize.Axis.Integers sc u W)
    (priceRoom : Seeds.Room b w (WordRenewRoom.cap u W) R (2000*grand u+10) price)
    (pre : Pocket a.tab c X H name L₀ R w (WordRenewRoom.cap u W))
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X) (high : HighAt a.tab u X)
    (old : Low32.Chrono.Index A₀.main (physical u.n) (src c).ledger)
    (hist : CopyMap.History A₀.main (src c).ledger (physical u.n))
    (same : ∀i j,get H.main .gram 7 i j=get A₀.main .gram 7 i j)
    (copy : ∀i<physical u.n,get H.main .gram 7 (physical u.n+1) i=
      ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1)
    (n₀ endRoom coefficient exponent R₁ : Nat)
    (ww : W≤(u.n+2)^d)
    (deckBudget : Small b (n+2*allowance a.tab u.n+
      ((13+99*physical u.n)+3+Archive.count c*CardWords.fee (physical u.n))))
    (deckHigh : Small b (physical u.n+1))
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤endRoom)
    (fit : Small b endRoom)
    (budget : Small b (endRoom+boundConstant a.tab R₁*(u.n*u.n*width u.n)))
    (room : ∀j,j*width u.n≤2*((src c).board.old.length+2*(src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (endRoom+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (endRoom+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    let base:=_root_.WordRAM.FieldCPU.ContactSeed.CardWords.deckFront a.tab (landed a.tab front)
    let code:=ramp a d base (resumeCode dest) back
    base.length≤n → code.length≤n₀ →
    (n+2*allowance a.tab u.n)+(20+99*physical u.n+Archive.count c*CardWords.fee (physical u.n))≤n₀ →
    Start code u (jump X front.length) n →
    ∃ (y : Ctrl F P) (Y : File b) (S' : FiveStore.Store F) (j r t m₀ k : Nat),
      Run C ⟨Ordinary.image b C u,weights⟩ code (state C H (jump X front.length))
        (.step (state C Y (jump y dest))) ((j+r)+t+1) ∧
      j≤2*allowance a.tab u.n ∧ r≤20+99*physical u.n+Archive.count c*CardWords.fee (physical u.n) ∧
      m₀*width u.n≤freshLimit c ∧
      t≤1+176+(repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+
        installedNumericFee a c R₁ k+Alumni.contactFee a.tab c d coefficient exponent R₁))+
        348+Rise.returnCost c R w price+(43+(physical u.n-(after c).book.cs.length)*87) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y R w (WordRenewRoom.cap u W) ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ y.result=X.result ∧
      k*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start code u (jump y dest) (max dest (max code.length
          (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c
            (endRoom+installedNumericFee a c R₁ k)) 0))) := by
  intro base code pc size quota initial
  let right:=resumeCode dest
  obtain ⟨slotLen,tail,tailEq⟩:=rampStart a d base right back
  have codeEq : code=base++(hurdle base right++tail) := tailEq.trans (List.append_assoc ..)
  rw [codeEq] at initial
  obtain ⟨x,Z,j,r,run,cost₁,cost₂,atDeck,formed,pocket,now,_,pulse,rst₀⟩:=
    _root_.WordRAM.FieldCPU.ContactSeed.CardWords.layoutDeckBlank (C:=C) weights front (hurdle base right++tail) en.legal en.reached
      (en.reached.renew busy) contact pre live high old hist same copy pc deckBudget deckHigh initial
  change Run _ _ (base++(hurdle base right++tail)) _ _ _ at run
  change Start (base++(hurdle base right++tail)) u (jump x base.length) _ at atDeck
  rw [←codeEq] at run atDeck
  have stage : Start code u (jump x base.length) n₀ := raiseStart atDeck (by omega)
  obtain ⟨y,Y,S',k,t,m₀,paid,jb,bill,lv,stowed,matrix,fresh,cell,rst₁,history,kb,cursor⟩:=
    paidLinkBlank (d:=d) a C Z weights base right back en busy input priceRoom pocket now formed
      n₀ endRoom coefficient exponent R₁ ww stage size expand fit budget room space sp cost rect
  have jumpFits : Small b (base.length+3) := by
    have lower : base.length+180+right.length≤code.length :=
      (rampLength a.tab base right ▸ slotLen)
    have le : n₀≤endRoom := by have z:=expand 0 (by simp);omega
    exact fit.down (by omega)
  have go := resumeOnce (C:=C) (I:=⟨Ordinary.image b C u,weights⟩) (H:=Y) (X:=y)
    a d base back dest jumpFits
  refine ⟨y,Y,S',j,r,t,m₀,k,run.append (paid.append go),cost₁,cost₂,jb,bill,lv,
    stowed,matrix,fresh,history,fun i=>(cell i).trans (pulse i),rst₁.trans rst₀,kb,?_⟩
  let baseBound:=max (stepIn base right).length (max (stair a.tab (stepIn base right) right).length
    (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (endRoom+installedNumericFee a c R₁ k)) 0))
  let finalBound:=max dest baseBound
  have le : baseBound≤finalBound := le_max_right _ _
  have out : Start code u (jump y dest) finalBound :=
    ⟨⟨le_max_left _ _,fun i=>(cursor.moves.2 i).trans le⟩,
      cursor.prog.trans le,cursor.rows.trans le,cursor.pairs.trans le,cursor.columns.trans le⟩
  have low : (stair a.tab (stepIn base right) right).length+177≤code.length:=slotLen
  have eq:=rampLength a.tab base right
  apply raiseStart out
  unfold finalBound baseBound
  rw [stepLength]
  omega

end WordRAM.FieldCPU.ContactSeed.Returning


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open _root_.WordAudit.Clock.Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}



open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {s:Machine b f} {advanceCost:Invoice F P → Nat}

open Consult.Track.Flow.Fuse.Stage (wordCap divisor)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open WordRAM.Native.Low32.Chrono.Tint.Alumni
open ParityRectRun (jump)
open _root_.WordRAM.Native.Bias.Account
open StencilClipSpec (agrees)
open WordRAM.Native.Consult.Track (sendAt sendBase)
open WordGlobalWidth (bits)
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

variable {lead:List Code} {outlet:Joined.Exits} {alt quiet₂ size cold:Nat}

open ContactSeed.Invoice (margin budget uniform finalRoom fixed transcript restart stop highMark atSpool reserveRoom)
open ContactSeed.Returning (Fresh paidTailBlank resumeCode ramp)
open WordRAM.Native.Low32.Flat.Main (capFits)
open WordRAM.Native.Consult.Track (sendAt)
open Gift.Restore (highRows highWidth)
open FieldCPU.DonorScan (raiseStart)
variable {time addr : Nat}

theorem passAtBlank (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code)
    (hl:0<k)
    (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (allow:Allow b a.tab u W (WordRenewRoom.cap u W)) (wt:WordSize.Axis.Integers sc u W)
    (ww:W≤(u.n+2)^d)
    (costs:Rise.Room b (highWidth u) (WordRenewRoom.cap u W) (highRows u) (hardMax u) (Rise.priceAt u))
    (wide:Small b (2*WordRAM.Native.Low32.Flat.Main.offset d u.n)):
    let f:=campusFront a ex resume halt alt init middle through
    let pc:=f.length
    let K:=WordRenewRoom.cap u W
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    rise≤prog.length →
    ArrivedRelay C weights prog a.tab sc u c s (successAt a pc) K time addr →
    Small b (margin a d addr prog.length u.n) →
    dest≤prog.length →
    ∃(y:Ctrl F P) (Y:File b) (S':FiveStore.Store F) (i:Nat),
      Run C (env C u weights) prog s (.step (FieldCPU.state C Y (jump y dest))) i ∧
      i≤time+budget a d u.n ∧
      PortClip.Live a.tab u S' y ∧ Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (src c) (contactAt c).x.routes).rows (post (src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y (highRows u) (highWidth u) K ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      Low32.Chrono.Relay.Table Y.main ∧ y.result=[] ∧
      Start prog u (jump y dest) (margin a d addr prog.length u.n):=by
  intro f pc K prog no arrived room destOK
  let front:=Consult.Track.crossed a.tab (f++block a pc rise seedPc) q
  have sites:=onClock a d ex resume halt alt q dest rise seedPc init middle through back
  have site:∃suffix,prog=Gift.Restore.visit a.tab front suffix:=sites.2.2.2.2.2.2.2
  have way:prog=ramp a d (sendBase a.tab front) (resumeCode dest) back:=sites.1
  have h:=ContactSeed.Invoice.fixed (a:=a) (front:=front) (prog:=prog) (z:=addr) (dest:=dest) (d:=d) (back:=back) hl en busy site way room
  obtain ⟨B,A₀,y,i,name,L₀,run,fee,st,live,hi,_,pocket,old,hist,same,copy,pulse,prior⟩:=
    phaseBusyBlank a d ex resume halt alt q dest rise seedPc init middle through back
      allow wt (WordRenewRoom.sufficient en.legal W).2 h.headerOK busy no arrived h.fuelOK
  have start:=raiseStart st h.start
  let u₀:=atSpool a d addr prog.length u.n
  let u₁:=reserveRoom a d addr prog.length u.n
  have start₁:Start (ramp a d (sendBase a.tab front) (resumeCode dest) back) u
      (jump y (sendAt a.tab front).length) (highMark a d addr prog.length u.n):=by
    rw [←way];exact start
  have prog₀:(ramp a d (sendBase a.tab front) (resumeCode dest) back).length≤u₀:=by
    rw [←way];exact h.fit
  obtain ⟨y',Y,S',j,r,t,r₀,r₁,run₁,layouts,deck,newFee,paid,lv,stowed,ag,valid,fresh,cell,result,rackFee,start₂⟩:=
    paidTailBlank (d:=d) (n:=highMark a d addr prog.length u.n) a C weights
      (sendAt a.tab front) back dest en busy (WordRelative.Source.cycle c).1.restart.contact
      wt costs.toRoom pocket live hi old hist same copy u₀ u₁ (required a) 0 (divisor a u.n) ww
      h.deckBudget h.deckHigh h.expand h.endOK h.budgetOK h.room wide h.peakOK (Nat.le_refl _) h.rect
      h.length prog₀ h.layout start₁
  change Run _ _ (ramp a d (sendBase a.tab front) (resumeCode dest) back) _ _ _ at run₁
  rw [←way] at run₁
  refine ⟨y',Y,S',_,run.append run₁,ContactSeed.Invoice.restart en busy d newFee rackFee fee layouts deck paid,lv,
    stowed,ag,valid,fresh,fun i hi=>by rw [cell];exact pulse i hi,result.trans prior,?_⟩
  have quote:=transcript hl en busy d addr prog.length rackFee
  have wid:prog.length≤margin a d addr prog.length u.n:=by unfold margin;omega
  have lt:(ramp a d (sendBase a.tab front) (resumeCode dest) back).length≤margin a d addr prog.length u.n:=by
    rw [←way];exact wid
  have sup:=max_le (destOK.trans wid) (max_le lt quote)
  have s' := raiseStart start₂ sup
  change Start (ramp a d (sendBase a.tab front) (resumeCode dest) back) u (jump y' dest) (margin a d addr prog.length u.n) at s'
  rw [←way] at s'
  exact s'
end WordAudit.Clock.Agenda.Send
#print axioms WordAudit.Clock.Agenda.Send.passAtBlank

