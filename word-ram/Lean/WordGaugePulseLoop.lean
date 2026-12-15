import WordGaugePulse
import WordGaugeDirectLoop
import WordTurnRelay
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



open FieldCPU.ContactSeed (rebaseCode rebased rebaseFee rebasePocket Pocket HighAt)


open FieldCPU.Gift.Restore (visit regenerateSaved Open)

theorem directGuard (r:Open T C inp sc (contactAt c).x name S x X σ H n Q V M D₀ m K)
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
      (∀i,get B.main .gram 8 4 i=get H.main .gram 8 4 i):=by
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
  obtain ⟨W,B',t,r₂,cost,s₂,live,raised,hh,same,main,_⟩:=rebasePocket (X:=U) C weights D back
    r.en.legal b₁ model panel small high (DonorScan.raiseStart st (Nat.add_le_add_left fee _)) le space₁
  refine ⟨B',W,_,j,t,L₀,((run.append added).append ev).append r₂,Nat.add_le_add price paid,
    fee,cost,s₂,live,hh,?_,same,?_,?_⟩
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



open FieldCPU.ContactSeed (rebaseCode rebased rebaseFee rebasePocket Pocket HighAt)


open FieldCPU.Gift.Restore (visit regenerateSaved Open)


open WordAudit.Clock.Agenda
open Bias.Pay.Cycle (closeCount)
variable {maxRows dest:Nat} {L U:Nat→Nat}

theorem Sent.rebaseGuard (r:Sent T C inp sc (contactAt c).x name S x X σ H n m K prog front)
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
        ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1) ∧ Low32.Chrono.Relay.Table B.main:=by
  intro fuel R
  obtain ⟨_,_,_,_,z⟩:=r.openAt
  obtain ⟨tail,eq⟩:=site
  have st:=r.start
  rw [eq] at st le
  rw [List.length_append] at le
  obtain ⟨B,Y,i,j,t,L₀,ev,b₁,b₂,b₃,h,live,high,h₁,pack₁,same,guarded⟩:=
    directGuard (back:=tail) z weights r.pos r.rows r.routes st (Nat.le_trans (Nat.le_add_right ..) le)
      room space₁ head₁ busy input room₁ baseHigh safe
  rw [eq]
  refine ⟨B,Y,i,j,t,L₀,ev,b₁,b₂,b₃,h,live,high,h₁,pack₁,z.bank.mask,r.history,same,?_,fun i hi=>by rw [guarded];exact pulse i hi⟩
  intro i hi
  exact (same _ _).trans (r.copy _ hi)

end WordRAM.Native.Consult.Track


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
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



theorem HandRelay.sent {front:List Code} {o:Out b f}
    (h:HandRelay C prog recipe.tab sc u meet K x o z)
    (plan:ProbePlan recipe prog pc meet rise q) (pos:front.length=meet+46):
    ∃control B Z name S l,
      o=.step (FieldCPU.state C B (pack control Z front.length)) ∧
      Consult.Track.Sent recipe.tab C u sc x name S control Z (lower b C (pack control Z front.length))
        B z l K prog front ∧
      directory recipe.tab u.n+physical u.n*physical u.n≤Z.ix (header recipe.tab+1) ∧
      control.result=[] ∧ (lower b C (pack control Z front.length)).out=[] ∧
      prog.length≤z ∧ l≤hardMax u ∧ Low32.Chrono.Relay.Table B.main:=by
  obtain ⟨control,B,Z,name,S,Q,V,M,D₀,l,last,on,rows,st,disp,copy,history,rt,high,blank,len,lim,pulse⟩:=h
  rw [←pos] at last on st disp
  have cap:Small b front.length:=on.dir.cap.down (pos.le.trans (plan.yes.trans len))
  refine ⟨control,B,Z,name,S,l,last,⟨idx_eq cap,⟨Q,V,M,D₀,on⟩,rows,st,disp,copy,history,rt⟩,
    high,blank,?_,len,lim,pulse⟩
  rw [disp.out,blank]
  rfl

end WordAudit.Clock.Agenda.Send

namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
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

def ArrivedRelay (C:Codec F f) (weights:Ix b→Word b) (prog:List Code)
    (tab:TensorBlocks.Table) (sc:Scalars P) (u:ParityCode.Input F P)
    (c:PortChart.Exit.RoundState.Rotor.Cursor sc u) (s:Machine b f)
    (meet K time space:Nat):Prop :=
  ∃o j z,Run C (env C u weights) prog s o j ∧
    HandRelay C prog tab sc u meet K (contactAt c).x o z ∧ j≤time ∧ z≤space

variable {time space:Nat}
theorem phaseBusyRelay (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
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
        ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1) ∧ Low32.Chrono.Relay.Table B.main:=by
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
    visit.rebaseGuard pulse weights pre len (allow.wide.digitSum.down (by decide)) (budget.down le) head
      busy wt limit high allow.triple
  refine ⟨J,B,y,j+(t+r+v),name,L₀,run.append fin,Nat.add_le_add g ?_,raiseStart st le,
    live,hi,Nat.le_trans (Nat.add_le_add_right high _) lift,post⟩
  exact Nat.add_le_add (Nat.add_le_add (fee.trans (by omega)) mask) comp

end WordAudit.Clock.Agenda.Send


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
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
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}
theorem High.Fitted.arrivedRelay
    (a:High.Fitted recipe C weights prog sc u lead outlet exit alt pc meet rise q W K advanceCost baseHi reserve service bank)
    (ph:Phase c ls) (state:High.Arrival C prog recipe.tab sc u pc K c.x s m n baseHi)
    (mem:m≤46*grand u+2) (room:Small b (reserveAt recipe u ls advanceCost n+ls.length*(reserve+service)+bank c.x)):
    Enabled recipe.tab sc u (contactAt c).x ∧
    ArrivedRelay C weights prog recipe.tab sc u c s meet K
      (gross recipe u ls advanceCost+ls.length*service+bank c.x) (reserveAt recipe u ls advanceCost n+ls.length*(reserve+service)+bank c.x):=by
  have en:Enabled recipe.tab sc u c.x:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,on,_,_⟩:=state
    exact on.en.en
  have last:Enabled recipe.tab sc u (contactAt c).x:=by
    obtain ⟨D,E,bs,ts,_,chain⟩:=ph.trace
    suffices ∀{x y:Sheet F P} {D E:PortLedger.Record} {ok:Ready sc u x} {bs ts ls},
      Chain ok D y E bs ts ls → Enabled recipe.tab sc u x → Enabled recipe.tab sc u y by
      exact this chain en
    intro x y D E ok bs ts ls path prev
    induction path with
    | stop=>exact prev
    | cons step _ _ _ _ _ _ ih=>exact ih (prev.move step)
  obtain ⟨due,addr⟩:=totals recipe ph en.legal advanceCost
  have fee:=Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left addr n) (ls.length*(reserve+service))) (bank c.x)
  obtain ⟨o,j,z,run,handover,paid,r⟩:=a.phaseRelay ph state mem (room.down fee)
  exact ⟨last,o,j,z,run,handover,paid.trans (Nat.add_le_add_right (Nat.add_le_add_right due _) _),r.trans fee⟩

end WordAudit.Clock.Agenda.Send
#print axioms WordAudit.Clock.Agenda.Send.High.Fitted.arrivedRelay
#print axioms WordAudit.Clock.Agenda.Send.phaseBusyRelay
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size

open WordOrbit.Address (initial)
open Decode (side table Data Pad)
open Flat (atAxis)
variable {flag:Bool} {o:Nat}

open Salary.Roster.Journal (Placed Shield)
open Reentry (Chart)
open Bias.Pay (Current)

theorem gatherAtSigned (a:Locate.Setup ρ u N (C₀ c)) (s:Trace h N c)
    (used : atReg ρ .old (T₀ c)) (rows:atReg ρ .blk (after c).line.desk.shelf.rows.length)
    (cols:atReg ρ .ti (after c).line.desk.shelf.cols.length) (room:Small b (N+1)):
    ∃y q, Exec h ρ gather y q ∧ q≤gatherFee N (C₀ c) (T₀ c) ∧ Clear h y ∧ (∀i,get y .gram 8 4 i=get h .gram 8 4 i) ∧ Flags y N c:=by
  obtain ⟨y,op,fy,live⟩:=Start.writePresent a.toConst a.len used h
  have fr:=Clear.fromB (erasedFrame fy) (.inr rfl)
  have ps:Present y N (axes (after c)):=by
    intro i mi;rw [live i mi];simp only [List.mem_range,axis c]
  have ix:Locate.Slots y c N (N+1):=⟨(s.transfer fr a.space).chart.idx,ps⟩
  obtain ⟨z,q,run,fee,fz,pins⟩:=point a ix
  obtain ⟨v,op₂,fv,m⟩:=maskAt a.toConst a.len a.num room (ix.shift fz a.space)
  have f₁:=fr.step ((Clear.fromB (erasedFrame fz) (.inr rfl)).step (Clear.fromB fv (.inl rfl)))
  have rd:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have sp:Small b (axes (after c)).length:=by rw [total c];exact used.small
  obtain ⟨l,op₃,fl,t⟩:=install a.toConst rows cols (s.transfer f₁ a.space).chart.idx
    rd.state.mounted.st.armed.ready.table.sparse.1 room sp
  have f₂:=f₁.step (Clear.fromP fl)
  have blank: Blank v l 8:=
    ⟨fun p sp ne i j=>by
       have val:=fl.gr p sp (idx b i).val (idx b i).isLt (.inl ne) j
       simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using val,
       fl.other⟩
  have guard (i:Nat):get l .gram 8 4 i=get h .gram 8 4 i:=by
    rw [fl.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (by decide),
      fv.gr _ (a.space.down (by decide)) (by decide),fz.gr _ (a.space.down (by decide)) _
      (a.space.down (by decide)) (by decide),fy.gr _ (a.space.down (by decide)) _
      (a.space.down (by decide)) (by decide)]
  refine ⟨l,_,.both op (.both run (.both op₂ op₃)),?_,f₂,guard,s.transfer f₂ a.space,?_,?_,t,
    fun _ e=>(blank.gr _ (a.space.down (by decide)) (by decide) _ _).trans (m.first _ e),
    fun _ e=>(blank.gr _ (a.space.down (by decide)) (by decide) _ _).trans (m.last _ e),
    fun _ e _ d=>(blank.gr _ (a.space.down (by decide)) (by decide) _ _).trans (m.bits _ e _ d)⟩
  · unfold gatherFee;rw [total];omega
  · intro i mi
    rw [fl.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (by decide),
      fv.gr _ (a.space.down (by decide)) (by decide),fz.gr _ (a.space.down (by decide)) _
      (a.space.down (by decide)) (by decide)]
    exact ps i mi
  intro i mi
  rw [fl.gr _ (a.space.down (by decide)) _ small_zero (by decide),
    fv.gr _ (a.space.down (by decide)) (by decide)]
  exact pins i mi

end Tint.Return
end WordRAM.Native.Low32.Chrono


namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size

open WordOrbit.Address (initial)
open Decode (side table Data Pad)
open Flat (atAxis)
variable {flag:Bool} {o:Nat}

open Salary.Roster.Journal (Placed Shield)
open Reentry (Chart)
open Bias.Pay (Current)

theorem markAtSigned (a:Const ρ) (s:Flags h N c)
    (len:atReg ρ .terms N) (num:atReg ρ .inner (C₀ c))
    (rows : atReg ρ .ti (after c).line.desk.shelf.B.length)
    (cols : atReg ρ .tj (after c).line.desk.shelf.N.length)
    (off : atReg ρ .blk (after c).line.desk.shelf.rows.length)
    (sz:Small b (N+1)) (bound:T₀ c≤N):
    ∃y q, Exec h ρ markCode y q ∧ q≤markFee N (C₀ c) ∧ Clear h y ∧ (∀i,get y .gram 8 4 i=get h .gram 8 4 i) ∧ Found y N c:=by
  have lim:=Nat.le_trans (Nat.le_of_eq (total c)) bound
  simp only [axes,Shelf.axes,Shelf.rows,Shelf.cols,List.length_append] at lim
  obtain ⟨y,q,e,fee,sh,d⟩:=Salary.Roster.Journal.start a s.chart.idx sz (len.small.down (by omega)) rows cols off num
  rw [←cs c,←(WordOrbit.Packed.renew c).1] at d
  have ready:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have t:=s.keep a.space num.small (Hold.change sh)
  have v:Marker.Setup y N (after c).line (after c).book:=
    ⟨t.pins,t.mask,⟨d.count,d.keys⟩,fun _ m=>(ready.state.mounted.st.escrow.axes m).1,
     fun _ m=>Nat.lt_of_lt_of_le ((axis c).mp m) bound⟩
  obtain ⟨z,m,fr,st⟩:=Marker.all a len v ready
  have u:=hold18 fr
  refine ⟨_,_,.both e m,?_,(Clear.fromS sh).step u.toClear,
    fun i=>(u.cuts 8 (a.space.down (by decide)) 4 (a.space.down (by decide)) (by decide) i).trans
      ((Hold.change sh).marks 8 (a.space.down (by decide)) 4 (a.space.down (by decide)) (by decide) (by decide) (by decide) i),
    t.keep a.space num.small u.toHold,u.read d a.space,st⟩
  unfold markFee;rw [cs];omega

theorem colorsSigned (a:Const ρ) (s:Found h N c)
    (len:atReg ρ .terms N) (num:atReg ρ .inner (C₀ c))
    (g:atReg ρ .tj (grand u)) (bound:T₀ c≤N):
    ∃y q, Exec h ρ Station.form.op y q ∧ q≤colorFee N ∧ Clear h y ∧ (∀i,get y .gram 8 4 i=get h .gram 8 4 i) ∧ Output y N c:=by
  have r:=(WordRelative.Source.cycle c).1.restart
  have v:Vault sc u (after c).line.desk.shelf (after c).book:=(Compact.ready r).force
  have p:=Station.afterPanel s.active s.pins s.stored s.rows s.record
    (fun _ m=>Nat.lt_of_lt_of_le ((axis c).mp m) bound)
  obtain ⟨y,⟨q,e,le⟩,fr,data⟩:=Tint.change a len (Station.supply p v r.present.even a len g
    (fun _ m=>num.small.down (Nat.le_of_lt ((cuts c).mp m))))
  have u':=holdUp fr
  have t:=s.toFlags.keep a.space num.small u'.toHold
  have st:Marker.Stored y (after c).line:=fun _ m=>
    (fr.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) _ (.inr (.inr (.inl (by decide))))).trans
      (s.stored _ m)
  refine ⟨_,_,e,le,u'.toClear,u'.cuts 8 (a.space.down (by decide)) 4 (a.space.down (by decide)) (by decide),⟨t,u'.read s.seeded a.space,st⟩,⟨_,data,?_⟩,t.active,t.pins,st,?_⟩
  · intro i mi;unfold Station.assignedTags;rw [ite_eq_left mi];rfl
  intro i mi
  have k:=(data i (Nat.lt_of_lt_of_le ((axis c).mp mi) bound)).2.2
  unfold Station.assignedTags at k;rw [ite_eq_left mi] at k
  exact k


end Tint.Return
end WordRAM.Native.Low32.Chrono


namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size

open WordOrbit.Address (initial)
open Decode (side table Data Pad)
open Flat (atAxis)
variable {flag:Bool} {o:Nat}

open Salary.Roster.Journal (Placed Shield)
open Reentry (Chart)
open Bias.Pay (Current)

open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordBootGate (save ownEnv)
open Reentry (Restarted ReadyFile)
open Centers (Control)
open Native (TripleTable)
variable {w₀ K pc:Nat} {V:Store} {M:Nat→Int}

open Probe (index)
local notation "N₀" => PortBill.physical


open Salary.Gather (putMem)

theorem sweepAtSigned (legal:u.Legal) (front back:List Code) (pc:Small b (front.length+9))
    (a:Knobs H.env c r w₀) (s:Trace H.main (N₀ u.n) c) (cap:Small b (N₀ u.n+1)):
    ∃Y q, Run codec I (front++sweep++back) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+10))) q ∧ q≤sweepCost (N₀ u.n) (C₀ c) (T₀ c) ∧
      Y.aux=H.aux ∧ Clear H.main Y.main ∧ (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ Output Y.main (N₀ u.n) c ∧ Returned Y.env c r w₀:=by
  have d:=sizes c
  have bound:T₀ c≤N₀ u.n:=by have:=(WordAudit.sizes legal).2.1;have:=d.bound;omega
  have ent (i:Nat) (m:i<10):=WordBootCell.embedded front sweep back i m
  have ok (i:Nat) (m:i<10):=pc.down (show front.length+i≤front.length+9 by omega)
  obtain ⟨h,q,e₀,f₀,keep₀,h₀,k⟩:=gatherAtSigned a.toSetup s a.used a.row a.col cap
  let L:File b:={H with main:=h}
  have t₀:=putMem (C:=codec) (I:=I) (σ:=σ) (file:=H) (ok 0 (by decide)) (ent 0 (by decide)) e₀
  have eq:(after c).line.desk.shelf.N.length+C₀ c=(after c).line.desk.shelf.cols.length:=by
    have:=d.width;have:=d.rows;have:=d.cols;have:=d.split;omega
  have e₁:=difference (h:=L.main) a.toConst a.col a.cuts eq
  have t₁:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=L) (r:=.tj)
    (ok 1 (by decide)) (ent 1 (by decide)) e₁ e₁.fits
  let A:=save L .tj (after c).line.desk.shelf.N.length
  have p:atReg A.env .outer (after c).line.desk.shelf.B.length:=by rw [d.rank];exact a.rank
  have t₂:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (r:=.ti)
    (ok 2 (by decide)) (ent 2 (by decide)) (var_read p) p.fit
  let B:=save A .ti (after c).line.desk.shelf.B.length
  obtain ⟨y,q₁,e₃,f₁,keep₁,h₁,w⟩:=markAtSigned (ρ:=B.env) ⟨a.one,a.neg,a.space⟩ k a.len a.cuts
    (ownEnv A .ti p.fit) (ownEnv L .tj e₁.fits) a.row cap bound
  have t₃:=putMem (C:=codec) (I:=I) (σ:=σ) (file:=B) (ok 3 (by decide)) (ent 3 (by decide)) e₃
  let D:File b:={B with main:=y}
  have t₄:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=D) (r:=.tj)
    (ok 4 (by decide)) (ent 4 (by decide)) (var_read a.root) a.root.fit
  let J:=save D .tj (grand u)
  obtain ⟨z,q₂,e₅,f₂,keep₂,h₂,done⟩:=colorsSigned (ρ:=J.env) ⟨a.one,a.neg,a.space⟩ w a.len a.cuts
    (ownEnv D .tj a.root.fit) bound
  have t₅:=putMem (C:=codec) (I:=I) (σ:=σ) (file:=J) (ok 5 (by decide)) (ent 5 (by decide)) e₅
  let X:File b:={J with main:=z}
  let U:=save X .blocks r
  let V₁:=save U .old 1
  let V₂:=save V₁ .terms 4
  let Y:=save V₂ .blk 0
  have t₆:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=X) (r:=.blocks)
    (ok 6 (by decide)) (ent 6 (by decide)) (var_read a.stored) a.stored.fit
  have t₇:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=U) (dst:=.old) (z:=1)
    (ok 7 (by decide)) (ent 7 (by decide)) a.one.fit
  have t₈:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=V₁) (dst:=.terms) (z:=4)
    (ok 8 (by decide)) (ent 8 (by decide)) (a.fits (by decide))
  have t₉:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=V₂) (dst:=.blk) (z:=0)
    (ok 9 (by decide)) (ent 9 (by decide)) fits_zero
  refine ⟨Y,_,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄ (.more t₅ (.more t₆
    (.more t₇ (.more t₈ (.one t₉))))))))),?_,rfl,keep₀.step (keep₁.step keep₂),fun i=>(h₂ i).trans ((h₁ i).trans (h₀ i)),done,
    ⟨⟨a.one,a.neg,a.space⟩,ownEnv X .blocks a.stored.fit,a.width,a.clock,
      ownEnv V₂ .blk fits_zero,a.dig,ownEnv U .old a.one.fit,ownEnv V₁ .terms (a.fits (by decide))⟩⟩
  unfold sweepCost;omega


end Tint.Return
end WordRAM.Native.Low32.Chrono


namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size

open WordOrbit.Address (initial)
open Decode (side table Data Pad)
open Flat (atAxis)
variable {flag:Bool} {o:Nat}

open Salary.Roster.Journal (Placed Shield)
open Reentry (Chart)
open Bias.Pay (Current)

open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordBootGate (save ownEnv)
open Reentry (Restarted ReadyFile)
open Centers (Control)
open Native (TripleTable)
variable {w₀ K pc:Nat} {V:Store} {M:Nat→Int}

open Probe (index)
local notation "N₀" => PortBill.physical

theorem launchSigned (front back:List Code) (pc:Small b (front.length+24))
    (legal:u.Legal) (idx:index σ 19=N₀ u.n)
    (room:Small b (2000*grand u+10))
    (s:Restarted c H r w₀ K V M)
    (chart:Chart (after c) H.main (N₀ u.n+1))
    (record:Chrono.Record.Data H.main (N₀ u.n) (after c)):
    ∃Y q, Run codec I (front++program++back) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+25))) q ∧ q≤cost c ∧
      Restarted c Y r w₀ K V M ∧ Y.aux=H.aux ∧ Clear H.main Y.main ∧ (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧ Output Y.main (N₀ u.n) c:=by
  have d:=sizes c
  have sz:=WordAudit.sizes legal
  have bound:=d.bound
  have pair:=d.split
  have n:=total c
  have live:0<(axes (after c)).length:=by omega
  have cap:Small b (2*(N₀ u.n+1)+2*(after c).book.cs.length):=room.down (by rw [cs];omega)
  obtain ⟨B,r₀,a,m₀,u₀,tab⟩:=Centers.initializeAt (C:=codec) (I:=I) (σ:=σ) front
    (tune++sweep++back) 19 (pc.down (by omega)) (congrArg Nat.succ idx) chart live s.env cap
  let f:=front++Centers.initial 19
  have l:f.length=front.length+5:=by unfold f;rw [List.length_append];rfl
  obtain ⟨D,r₁,m₁,u₁,k⟩:=tuneAt (codec:=codec) (I:=I) (σ:=σ) legal f (sweep++back)
    (pc.down (by rw [l];omega)) a (tab _ _ _ _ _ s.reset.store)
  let g:=f++tune
  have l':g.length=front.length+15:=by unfold g;rw [List.length_append,l];rfl
  have keep:D.main=H.main:=m₁.trans m₀
  have data:Trace D.main (N₀ u.n) c:=by rw [keep];exact ⟨chart,record⟩
  obtain ⟨Y,q,r₂,fee,u₂,frames,cell,out,done⟩:=sweepAtSigned (codec:=codec) (I:=I) (σ:=σ) legal g back
    (pc.down (by rw [l'])) k data (room.down (by omega))
  have aux:Y.aux=H.aux:=u₂.trans (u₁.trans u₀)
  rw [keep] at frames cell
  rw [l] at r₁;rw [l'] at r₂
  simp only [g,f,program,List.append_assoc] at r₀ r₁ r₂ ⊢
  exact ⟨Y,_,(r₀.append r₁).append r₂,Nat.add_le_add (Nat.le_refl _) fee,
    resumed s frames aux done,aux,frames,cell,out⟩


end Tint.Return
end WordRAM.Native.Low32.Chrono


namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

open Centers (Assembled addressPair)
variable {base N start : Nat} {tag ctr : Nat→Nat} {buf:Nat→Nat→Int}
  {rd:Ready sc u old}

open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono.Tint (Reads load)
open Low32.Chrono.Tint.Photo (Archive shows)
open WordWide (lit)
open Raw.Affine (boss oldTip)
variable {ρ:Env b} {e e₁ e₂:Expr} {val:Int} {slot page:Nat}

open Low32.Chrono (tracks)
open Low32.Chrono.Tint (Model number)
open PortBill renaming physical → capacityN
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Reentry (ReadyFile)
open Seeds (Kept)
variable {limit price:Nat}

open Seeds (test stepped branch jump)

open Low32.Chrono (Index)
open Low32.Chrono.Relay (Live)
open Low32.Salary.Roster.Journal (Placed)

open Pay (Pool Current)
open Low32.Chrono.Tint.Photo (Taken)
open Centers (Archived Intact)

open Pay.Cycle (Fixed labelAtRow)

open Low32.Salary.Gather (desc)
open Pay.Cycle (groupBill groupCount pairCode Untouched)
open Reentry (Restarted)
open Centers (output Catalog phaseFee)
variable {c:Cursor sc u} {cold:Nat}

open Low32.Chrono
open WordAudit (blockCount blockWidth blockDims)

theorem returnAtSigned (front tail:List Code) (pc:Small b (front.length+163))
    (e:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (nreg:Probe.index σ 19=capacityN u.n)
    (room:Seeds.Room b w K r (2000*grand u+10) price)
    (s:Restarted c H r w K V M) (chart:Reentry.Chart (after c) H.main (capacityN u.n+1))
    (record:Low32.Chrono.Record.Data H.main (capacityN u.n) (after c))
    (bank:Raw.LowBank sc (grand u) (after c).book buf):
    let z:=after c
    let dec:=desc w (grand u)
    let m:=beginAt c
    ∃D q V' M',Run C I (front++returnCode front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+164))) q ∧ q≤returnCost c r w price ∧
      ReadyFile D m ∧ TripleTable D V' M' m r w K ∧
      Ledger D sc u z V' M' dec m [] ∧
      Intact V M (Reentry.size c) V' M' ∧
      Archived D.main z (baseOf c) (capacityN u.n+1) ∧
      Fixed sc u z z buf V' M' dec m (baseOf c) D.main ∧
      Focused sc u z V' M' dec m (Reentry.origin c) ∧
      get D.main .gram 13 0 1=Reentry.origin c ∧
      Tint.Return.Output D.main (capacityN u.n) c ∧
      (∀i,get D.main .gram 8 4 i=get H.main .gram 8 4 i):=by
  obtain ⟨Y,q,a,f,t,_,_,cell,o⟩:=Tint.Return.launchSigned (codec:=C) (I:=I) (σ:=σ) front
    (beginCode (front.length+25)++tail) (pc.down (by omega)) e.legal nreg room.cap s chart record
  let head:=front++Tint.Return.program
  have len:head.length=front.length+25:=by unfold head;rw [List.length_append];rfl
  obtain ⟨D,q',V',M',r₁,f₁,cfg,tab,l,g,fr,arc,fix,focus,pin,_⟩:=startup (C:=C) (I:=I) (σ:=σ)
    head tail (pc.down (by rw [len])) e busy input big nreg room t o.chart o.current o.model bank
  rw [len] at r₁
  simp only [returnCode,head,List.append_assoc] at a r₁ ⊢
  exact ⟨D,_,V',M',a.append r₁,Nat.add_le_add f f₁,cfg,tab,l,g,arc,fix,focus,pin,
    metadata fr s.env.constants.space o,fun i=>(fr.other 8 (s.env.constants.space.down (by decide)) (by decide) 4 i).trans (cell i)⟩


end Rise
end Account
end Bias
end WordRAM.Native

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


theorem afterContactSigned (front tail:List Code) (dest:Nat) (pc:Small b (front.length+175))
    (en:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (nreg:Probe.index σ 19=physical u.n)
    (room:Seeds.Room b w K R (2000*grand u+10) price)
    (s:Charged c H H L₀ R w K)
    (parked:Reentry.Saved H.aux R w (Reentry.size c))
    (kept:Reentry.Frame H Z)
    (chart:Reentry.Chart (after c) Z.main (physical u.n+1))
    (record:Low32.Chrono.Record.Data Z.main (physical u.n) (after c)):
    ∃D q,Run C I (front++follow front.length dest++tail) (atPC σ Z front.length)
      (.step (atPC σ D dest)) q ∧ q≤347+Rise.returnCost c R w price ∧ Fresh sc u c D R w K ∧
      (∀i,get D.main .gram 8 4 i=get Z.main .gram 8 4 i):=by
  let code:=Rise.returnCode (front.length+11)
  obtain ⟨B,V,M,start,rst,gr,_,_,_⟩:=Reentry.resumeAt (C:=C) (I:=I) (σ:=σ) front
    (code++[.ordinary (.jump dest)]++tail) (pc.down (by omega)) s parked kept
  have copy:Reentry.Chart (after c) B.main (physical u.n+1):=
    chart.copy (fun _ _ _ _ _=>by unfold get;rw [gr])
  have data:Low32.Chrono.Record.Data B.main (physical u.n) (after c):=by
    intro k mk i mi
    unfold Low32.Chrono.Record.Cell get
    rw [gr];exact record _ mk _ mi
  obtain ⟨buf,bank⟩:=lowWitness en.legal s room.cap
  let f:=front++Reentry.restart
  have l:f.length=front.length+11:=by unfold f;rw [List.length_append];rfl
  obtain ⟨D,q,V',M',run,fee,cfg,tab,log,_,arc,fixed,focus,pin,md,cell⟩:=
    Rise.returnAtSigned (C:=C) (I:=I) (σ:=σ) f ([.ordinary (.jump dest)]++tail)
      (pc.down (by rw [l];omega)) en busy input big nreg room rst copy data bank
  rw [l] at run
  let h:=f++code
  have m:h.length=front.length+175:=by unfold h code;rw [List.length_append,l,Rise.returnLength]
  have j:=WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dest:=dest)
     (pr:=h++[.ordinary (.jump dest)]++tail)
     (show Small b h.length from m.symm ▸ pc)
     (WordBootCell.embedded h [.ordinary (.jump dest)] tail 0 (by simp))
  rw [m] at j
  simp only [h,f,code,follow,List.append_assoc] at start run j ⊢
  exact ⟨D,_,start.append (run.append (.one j)),by omega,
    ⟨cfg,⟨V',M',buf,bank,tab,log,fixed,focus⟩,pin,arc,md⟩,fun i=>by rw [cell];unfold get;rw [gr]⟩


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


theorem dispatchSigned (front tail:List Code) (dest:Nat) (pc:Small b (front.length+177))
    (en:Enabled T sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (room:Seeds.Room b w K R (2000*grand u+10) price)
    (s:Charged c H H L₀ R w K)
    (saved:Reentry.Saved H.aux R w (Reentry.size c))
    (kept:Reentry.Frame H Z)
    (chart:Reentry.Chart (after c) Z.main (physical u.n+1))
    (record:Low32.Chrono.Record.Data Z.main (physical u.n) (after c))
    (st:Stowed T X c (Alumni.room T u) (Alumni.block T u)) (live:Live T u S X)
    (pre:Start (front++frame T front.length dest++tail) u (jump X front.length) n)
    (fit:Small b n) (atN:Small b (header T)):
    let Y:=swap19 X (physical u.n)
    ∃D q, Run C I (front++frame T front.length dest++tail) 
       (state C Z (jump X front.length)) (.step (state C D (jump Y dest))) q ∧ 
       q≤348+Rise.returnCost c R w price ∧ Fresh sc u c D R w K ∧
       (∀i,get D.main .gram 8 4 i=get Z.main .gram 8 4 i) ∧ Live T u S Y ∧ Stowed T Y c (Alumni.room T u) (Alumni.block T u) ∧
       Start (front++frame T front.length dest++tail) u (jump Y dest) (max dest n):=by
  let Y:=swap19 X (physical u.n)
  have op: (front++frame T front.length dest++tail).getD front.length (.ordinary .abort)=reloadN T:=by
    exact WordBootCell.embedded front (frame T front.length dest) tail 0 (by rw [length]; decide)
  obtain ⟨first,lv,stow,go,reg⟩:= recovered (C:=C) (I:=I) (H:=Z) st live pre fit atN op
  let hd:=front++[reloadN T]
  have l:hd.length=front.length+1:=by unfold hd;rw [List.length_append];rfl
  obtain ⟨D,q,run,fee,fresh,cell⟩:=afterContactSigned (C:=C) (I:=I) (σ:=lower b C Y) hd
    ([.execute true Reentry.park]++tail) dest (pc.down (by rw [l];omega)) en busy input big reg room s saved kept chart record
  rw [l] at run
  refine ⟨D,1+q,?_,by omega,fresh,cell,lv,stow,?_⟩
  · simp only [hd,follow,frame,List.append_assoc,List.cons_append,List.nil_append] at run first ⊢
    exact (Run.one first).append run
  · have wide:=raiseStart go (Nat.le_max_right dest n)
    exact ⟨⟨Nat.le_max_left _ _,wide.moves.2⟩,wide.prog,wide.rows,wide.pairs,wide.columns⟩

end WordRAM.FieldCPU.ContactSeed.Returning



#print axioms WordRAM.FieldCPU.ContactSeed.Returning.dispatchSigned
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
theorem canonicalSigned (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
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
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧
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
  obtain ⟨y,Y,S',j,t,m₀,tr,old,charge,al,st,ag,data,_,kept,chart,pulse,jb,stop⟩:=
    onCanonicalGuard (halt:=front.length) (d:=d) a C B weights hd back en.legal en.reached wb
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
  refine ⟨_,D,S',j,_,m₀,first.append (tr.append run),old,?_,lv,sto,ag,res,(fun i=>by rw [cell,pulse,eq]),jb,fin⟩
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

theorem historySigned (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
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
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (historical a d left right back) u (jump y (left.length+2))
        (max left.length (max (stair a.tab left right).length (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))) := by
  let front:=stair a.tab left right
  obtain ⟨y,Y,S',j,t,m₀,tr,old,charge,al,st,ag,data,pulse,jb,stop⟩:=
    canonicalSigned (d:=d) a C H weights front back left.length en busy input priceRoom w₀ s hints route live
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
  refine ⟨y,D,S',j,_,m₀,tr.append run,old,Nat.add_le_add charge (Nat.le_refl _),al,st,ag,fresh,fun i=>(ret.gr 8 (w₀.reg.fixed.space.down (by decide)) (by decide) 4 i).trans (pulse i),hist,jb,?_⟩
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



theorem paidLinkSigned (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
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
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧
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
  obtain ⟨y,Y,S',j,t,m₀,tr,used,bill,buf,wired,agree,fresh,gu,hist,bound,st⟩:=
    historySigned (d:=d) a C H weights left right back en busy input priceRoom pre.charged pre.panel
      pre.hints pre.route live pre.flags pre.countAt pre.archive.2 done.blanks resolve n₀ n
      coefficient exponent R₁ ww newStart size expand fit budget room space sp cost rect
  have out:left.length+2=base.length+3:=by unfold left;rw [stepLength]
  rw [out] at tr st
  change Run _ _ prog _ _ _ at tr jumpRun
  exact ⟨y,Y,S',j,_,m₀,jumpRun.append tr,used,by omega,buf,wired,agree,fresh,gu,hist,bound,st⟩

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

theorem deckNextSigned (weights : Ix b→Word b) (front back : List Code)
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
      Formed t u (src c) Y ∧ Pocket t c Y B name L R w K ∧ Live t u S Y ∧ HighAt t u Y ∧ (∀i,get B.main .gram 8 4 i=get H.main .gram 8 4 i) := by
  rw [←afterDeckEq] at start
  rw [deckFrontLen] at len
  obtain ⟨Y,B,q,run,cost,done,formed,bank,frame,field,_,_⟩:=
    loadedDeck (C:=C) weights front back legal re contact loaded point plan pre.panel.old old history same copy
      axes area live.live.dim len start space high
  obtain ⟨ready,lv,hg⟩:=Pocket.afterDeck legal pre live room bank field area frame
  rw [afterDeckEq,←deckFrontLen] at run done
  exact ⟨Y,B,q,run,cost,done,formed,ready,lv,hg,bank.names 4⟩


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
theorem layoutDeckSigned (weights : Ix b→Word b) (front back : List Code)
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
      Formed T u (src c) Y ∧ Pocket T c Y B name L R w K ∧ Live T u S Y ∧ HighAt T u Y ∧ (∀i,get B.main .gram 8 4 i=get H.main .gram 8 4 i) := by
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
  obtain ⟨Z,A,j,lay,bill,st,now,hi,pocket,main,_,plan,_,loaded,point,_,_,_⟩:=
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
  obtain ⟨Y,B,q,run,t,upd,formed,final,live',high',pulse⟩:=
    deckNextSigned (C:=C) weights D back legal re contact loaded point pocket now hi plan old history old' copy'
      l h (Nat.le_trans pc (Nat.le_add_right _ _)) st word space
  exact ⟨Y,B,j,q,lay.append run,bill,t,upd,formed,final,live',high',(by rw [←main];exact pulse)⟩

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
theorem paidTailSigned (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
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
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧
      k*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start code u (jump y dest) (max dest (max code.length
          (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c
            (endRoom+installedNumericFee a c R₁ k)) 0))) := by
  intro base code pc size quota initial
  let right:=resumeCode dest
  obtain ⟨slotLen,tail,tailEq⟩:=rampStart a d base right back
  have codeEq : code=base++(hurdle base right++tail) := tailEq.trans (List.append_assoc ..)
  rw [codeEq] at initial
  obtain ⟨x,Z,j,r,run,cost₁,cost₂,atDeck,formed,pocket,now,_,pulse⟩:=
    _root_.WordRAM.FieldCPU.ContactSeed.CardWords.layoutDeckSigned (C:=C) weights front (hurdle base right++tail) en.legal en.reached
      (en.reached.renew busy) contact pre live high old hist same copy pc deckBudget deckHigh initial
  change Run _ _ (base++(hurdle base right++tail)) _ _ _ at run
  change Start (base++(hurdle base right++tail)) u (jump x base.length) _ at atDeck
  rw [←codeEq] at run atDeck
  have stage : Start code u (jump x base.length) n₀ := raiseStart atDeck (by omega)
  obtain ⟨y,Y,S',k,t,m₀,paid,jb,bill,lv,stowed,matrix,fresh,cell,history,kb,cursor⟩:=
    paidLinkSigned (d:=d) a C Z weights base right back en busy input priceRoom pocket now formed
      n₀ endRoom coefficient exponent R₁ ww stage size expand fit budget room space sp cost rect
  have jumpFits : Small b (base.length+3) := by
    have lower : base.length+180+right.length≤code.length :=
      (rampLength a.tab base right ▸ slotLen)
    have le : n₀≤endRoom := by have z:=expand 0 (by simp);omega
    exact fit.down (by omega)
  have go := resumeOnce (C:=C) (I:=⟨Ordinary.image b C u,weights⟩) (H:=Y) (X:=y)
    a d base back dest jumpFits
  refine ⟨y,Y,S',j,r,t,m₀,k,run.append (paid.append go),cost₁,cost₂,jb,bill,lv,
    stowed,matrix,fresh,history,fun i=>(cell i).trans (pulse i),kb,?_⟩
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
open Cycle (loc)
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
open ContactSeed.Returning (Fresh paidTailSigned resumeCode ramp)
open WordRAM.Native.Low32.Flat.Main (capFits)
open WordRAM.Native.Consult.Track (sendAt)
open Gift.Restore (highRows highWidth)
open FieldCPU.DonorScan (raiseStart)
variable {time addr : Nat}

theorem ArrivedRelay.plain
    {tab':TensorBlocks.Table} (a:ArrivedRelay C weights prog tab' sc u c s meet K time addr):
    Arrived C weights prog tab' sc u c s meet K time addr:=by
  obtain ⟨o,j,z,run,h,fee,cost⟩:=a
  obtain ⟨control,B,Z,name,S,Q,V,M,D₀,l,last,on,rows,st,disp,copy,history,rt,high,blank,len,lim,_⟩:=h
  exact ⟨o,j,z,run,⟨control,B,Z,name,S,Q,V,M,D₀,l,last,on,rows,st,disp,copy,history,rt,high,blank,len,lim⟩,fee,cost⟩
theorem passAtRelay (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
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
      Low32.Chrono.Relay.Table Y.main ∧
      Start prog u (jump y dest) (margin a d addr prog.length u.n):=by
  intro f pc K prog no arrived room destOK
  let front:=Consult.Track.crossed a.tab (f++block a pc rise seedPc) q
  have sites:=onClock a d ex resume halt alt q dest rise seedPc init middle through back
  have site:∃suffix,prog=Gift.Restore.visit a.tab front suffix:=sites.2.2.2.2.2.2.2
  have way:prog=ramp a d (sendBase a.tab front) (resumeCode dest) back:=sites.1
  have h:=ContactSeed.Invoice.fixed (a:=a) (front:=front) (prog:=prog) (z:=addr) (dest:=dest) (d:=d) (back:=back) hl en busy site way room
  obtain ⟨B,A₀,y,i,name,L₀,run,fee,st,live,hi,_,pocket,old,hist,same,copy,pulse⟩:=
    phaseBusyRelay a d ex resume halt alt q dest rise seedPc init middle through back
      allow wt (WordRenewRoom.sufficient en.legal W).2 h.headerOK busy no arrived h.fuelOK
  have start:=raiseStart st h.start
  let u₀:=atSpool a d addr prog.length u.n
  let u₁:=reserveRoom a d addr prog.length u.n
  have start₁:Start (ramp a d (sendBase a.tab front) (resumeCode dest) back) u
      (jump y (sendAt a.tab front).length) (highMark a d addr prog.length u.n):=by
    rw [←way];exact start
  have prog₀:(ramp a d (sendBase a.tab front) (resumeCode dest) back).length≤u₀:=by
    rw [←way];exact h.fit
  obtain ⟨y',Y,S',j,r,t,r₀,r₁,run₁,layouts,deck,newFee,paid,lv,stowed,ag,valid,fresh,cell,rackFee,start₂⟩:=
    paidTailSigned (d:=d) (n:=highMark a d addr prog.length u.n) a C weights
      (sendAt a.tab front) back dest en busy (WordRelative.Source.cycle c).1.restart.contact
      wt costs.toRoom pocket live hi old hist same copy u₀ u₁ (required a) 0 (divisor a u.n) ww
      h.deckBudget h.deckHigh h.expand h.endOK h.budgetOK h.room wide h.peakOK (Nat.le_refl _) h.rect
      h.length prog₀ h.layout start₁
  change Run _ _ (ramp a d (sendBase a.tab front) (resumeCode dest) back) _ _ _ at run₁
  rw [←way] at run₁
  refine ⟨y',Y,S',_,run.append run₁,ContactSeed.Invoice.restart en busy d newFee rackFee fee layouts deck paid,lv,
    stowed,ag,valid,fresh,fun i hi=>by rw [cell];exact pulse i hi,?_⟩
  have quote:=transcript hl en busy d addr prog.length rackFee
  have wid:prog.length≤margin a d addr prog.length u.n:=by unfold margin;omega
  have lt:(ramp a d (sendBase a.tab front) (resumeCode dest) back).length≤margin a d addr prog.length u.n:=by
    rw [←way];exact wid
  have sup:=max_le (destOK.trans wid) (max_le lt quote)
  have s' := raiseStart start₂ sup
  change Start (ramp a d (sendBase a.tab front) (resumeCode dest) back) u (jump y' dest) (margin a d addr prog.length u.n) at s'
  rw [←way] at s'
  exact s'
#print axioms finishAt
#print axioms passAtRelay
end WordAudit.Clock.Agenda.Send
