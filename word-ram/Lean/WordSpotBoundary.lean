import WordSpotInvoke
import WordRenewRoom
import WordSpotLast
import WordSpotFiscal
import WordSpotDriverPhase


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

open WordBootAuxCPU (atPC)
open Gift.Restore (Keeps)
open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Cross (forkAt)
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}

open WordOrbit WordRelative.Source WordAudit
open Spot.Tariff (mass factor)
open PortChart.Exit.Chronicle
open ParityGuard
variable {a:Sheet F P} {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}



open WordRenewRoom (cap)
open WordSize (maxPrice)
open Consult.Track.Flow.Grow (baseAt)

/-- All arithmetic and high-ID rooms for the two-alias (8-term) comparator.
PC and ordinary address bounds are separate from these signed-plane bounds. -/
theorem octet {d W cold : Nat} (legal:u.Legal) (weights:W≤(u.n+2)^d)
    (size:Small cold 5000) (tab:TensorBlocks.Table):
    let b:=WordGlobalWidth.bits cold d u.n
    let w:=blockWidth (grand u)
    let K:=cap u W
    Room b 8 1 16 w ∧ Small b (8*K) ∧
      Small b (rows (baseAt tab u.n) (physical u.n)) ∧
      Small b (2000*grand u+10) ∧ Linear.RoomFor b 2 1 K w 1 1 ∧ 3*maxPrice u W≤K:=by
  let m:=u.n+2
  let w:=blockWidth (grand u)
  have gn:grand u≤2*u.n:=by
    have h:=legal.2.1
    unfold grand ParityPriceDigits.count ParityCode.Input.n at *
    omega
  have gp:1≤grand u:=(WordAudit.sizes legal).1
  have mm:4≤m:=by unfold m;have h:=legal.2.1;have h2:=legal.1;unfold ParityCode.Input.n at *;omega
  have w8:w≤8*u.n:=by
    have ⟨w₁,_,_,sq⟩:=blockDims gp
    have leaf:w≤w*w:=Nat.le_mul_of_pos_right w w₁
    change w*w≤4*grand u at sq
    omega
  have m3:16*m≤m^3:=by
    have h:=Nat.mul_le_mul_right m (show 16≤m*m from Nat.mul_le_mul mm mm)
    rw [show m^3=m*m*m by ring];omega
  have m4:64*m≤m^4:=by
    have h:=Nat.mul_le_mul mm m3
    rw [show m^4=m*m^3 by ring];omega
  have t:=WordGlobalWidth.cut (cold:=cold) legal weights 3 (by decide)
  have a:=WordGlobalWidth.address (d:=d) (n:=u.n) (j:=4) size (by decide)
  have z:=WordGlobalWidth.address (d:=d) (n:=u.n) (j:=1) size (by decide)
  rw [Nat.pow_one] at z
  have max:8*cap u W≤(32*maxPrice u W)*m^3:=by
    have l:=Nat.mul_le_mul_left (32*maxPrice u W) (show 8*grand u≤m^3 by unfold m at *;omega)
    unfold cap
    convert l using 1
    ring
  have digits:16384*w+128≤5000*m^4:=by unfold m at *;omega
  have p : 3*maxPrice u W≤cap u W:=by
    unfold cap
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨a.down ?_,a.down ?_,a.down ?_⟩,t.down max,z.down ?_,z.down (by omega),
    (WordRenewRoom.physical legal weights size).1,p⟩
  · unfold m w at *;omega
  · unfold gramMax;unfold m w at *;omega
  · unfold gramMax;unfold m w at *;omega
  unfold rows baseAt shift physical
  split <;> omega

#print axioms octet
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


structure ProbePlan (r:Recipe .rect (2*k) (4*k+1)) (prog:List Code) (pc meet rise q:Nat):Prop where
  site:At pc (mounted r pc meet rise) prog
  hit:At meet (crossCode r.tab meet q) prog
  miss:At (closedPc r (probePc r.tab pc)) Bias.Pay.Cycle.headCode prog
  bound:closedPc r (probePc r.tab pc)+3≤prog.length
  yes:meet+46≤prog.length
  no:rise≤prog.length

structure Allow (b:Nat) (tab:TensorBlocks.Table) (u:ParityCode.Input F P) (W K:Nat):Prop where
  wide:Room b 8 1 16 (highWidth u)
  max:Small b (8*K)
  size:Small b (rows (baseAt tab u.n) (physical u.n))
  hard:Small b (hardMax u)
  pair:Linear.RoomFor b 2 1 K (highWidth u) 1 1
  primary:3*WordSize.maxPrice u W≤K

theorem Allow.physical {cold:Nat} (legal:u.Legal) (weights:W≤(u.n+2)^d)
    (size:Small cold 5000) (tab:TensorBlocks.Table):
    Allow (WordGlobalWidth.bits cold d u.n) tab u W (WordRenewRoom.cap u W):=by
  obtain ⟨a,h,t,z,g,l⟩:=octet legal weights size tab
  exact ⟨a,h,t,z,g,l⟩

/-- The phase loop entrance. In particular, the archive is on the same memory
    image as the field, raw Gram registry, signed job journal and route data. -/
structure Packet (C:Codec F f) (prog:List Code) (tab:TensorBlocks.Table)
    (sc:Scalars P) (u:ParityCode.Input F P) (pc K:Nat) (x:Sheet F P)
    (control:Ctrl F P) (H:File b) (X:RollCode.Tape F)
    (name:Nat → Nat) (S:FiveStore.Store F) (Q:Consult.Roster.Slots)
    (V:Store) (M:Nat → Int) (D₀:Nat → Nat) (top m n:Nat):Prop where
  en:Weak tab u sc x name S X H n top Q V M D₀ m K
  cfg:ReadyFile H m
  roles:Flags H.main (physical u.n) x.line.desk
  mark:Marker.Stored H.main x.line
  live:Standing H sc u x V M m Q.origin
  root:Rooted tab sc u x V M m H
  bf:Buffer tab S (physical u.n) (FiveBound.width u.n) (directory tab u.n) X
  start:Start prog u (pack control X pc) n
  blank:control.result=[]
  fits:prog.length≤n
  baseHigh:directory tab u.n+physical u.n*physical u.n≤X.ix (header tab+1)
  atlas:Shelf.Atlas (lower b C (pack control X pc)) (directory tab u.n) (physical u.n) (grand u)
  history:CopyMap.History H.main x.book (physical u.n)
  routes:Chrono.Record.Data H.main (physical u.n) x

def PresentAt (C:Codec F f) (prog:List Code) (tab:TensorBlocks.Table)
    (sc:Scalars P) (u:ParityCode.Input F P) (pc K:Nat)
    (x:Sheet F P) (s:Machine b f) (m n:Nat):Prop:=
  ∃control H X name S Q V M D₀ top,
    s=FieldCPU.state C H (pack control X pc) ∧
    Packet C prog tab sc u pc K x control H X name S Q V M D₀ top m n

def Handover (C:Codec F f) (prog:List Code) (tab:TensorBlocks.Table)
    (sc:Scalars P) (u:ParityCode.Input F P) (meet K:Nat)
    (x:Sheet F P) (o:Out b f) (z:Nat):Prop:=
  let N:=physical u.n
  let dest:=meet+46
  ∃control B Z name S Q V M D₀ l,
    o=.step (FieldCPU.state C B (pack control Z dest)) ∧
    Open tab C u sc x name S control Z (lower b C (pack control Z dest)) B z Q V M D₀ l K ∧
    tracks B.main 0 N (Tint.number x.line.desk) ∧
    Start prog u (pack control Z dest) z ∧
    Display C control Z (lower b C (pack control Z dest)) z ∧
    (∀i<N,get B.main .gram 7 (N+1) i=(x.book.copied x.line.desk.vacant i:Int)+1) ∧
    CopyMap.History B.main x.book N ∧ Chrono.Record.Data B.main N x ∧
    directory tab u.n+N*N≤Z.ix (header tab+1) ∧ control.result=[] ∧
    prog.length≤z ∧ l≤hardMax u

theorem Packet.bounds (a:Packet C prog tab sc u pc K x control H X name S Q V M D₀ top m n)
    (enabled:Enabled tab sc u x):
    directory tab u.n+120*physical u.n≤X.ix (header tab+1) ∧
    Small b (slot (directory tab u.n) (physical u.n)+1) ∧
    Small b (header tab+5):=by
  have big:120≤physical u.n:=by
    have h:=enabled.big
    have norm:=enabled.legal.2.1
    unfold physical
    omega
  have l:=Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right (physical u.n) big) (directory tab u.n)) a.baseHigh
  have e:directory tab u.n+120*physical u.n≤n:=l.trans (a.start.moves.2 _)
  exact ⟨l,a.en.dir.cap.down (by unfold FieldCPU.Seal.slot;omega),
    a.en.dir.cap.down (by unfold directory at e;omega)⟩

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
  {name:Nat → Nat} {tab:TensorBlocks.Table}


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
variable {dec:Coord → Option Nat} {V:Store} {M:Nat → Int} {L U:Nat → Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat → Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b → Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open WordBootAuxCPU (atPC)
open Gift.Restore (Keeps)
open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Cross (forkAt)
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}

open WordOrbit WordRelative.Source WordAudit
open Spot.Tariff (mass factor)
open PortChart.Exit.Chronicle
open ParityGuard
variable {a:Sheet F P} {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}


open Bias.Pay.Cycle (refreshFee addRows closeCount rawBill)
open Bias.Pay.Cycle.Spend (stageFee extraRows)
open Consult.Track (preFee)
open Consult.Track.Flow.Grow (baseAt)
variable {now y last:Sheet F P} {ready:Ready sc u y} {D₁ D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}


open WordRelative (Safe)

open ParityPrice (Lex)
variable {s:Machine b f} {advanceCost:Invoice F P → Nat} {finalCost:Nat}
  {AtTick:Sheet F P → Machine b f → Nat → Nat → Prop} {Done:Sheet F P → Out b f → Nat → Prop}



def NativeEdges (r:Recipe .rect (2*k) (4*k+1))
    (C:Codec F f) (I:InputROM b f) (prog:List Code) (sc:Scalars P) (u:ParityCode.Input F P)
    (pc K:Nat) (extra:Invoice F P → Nat):Prop:=
  let AtTick:Sheet F P → Machine b f → Nat → Nat → Prop:=PresentAt C prog r.tab sc u pc K
  ∀{x y:Sheet F P} {ok:Ready sc u x} {D E:PortLedger.Record}
    {cost:Bill} {event:WordAudit.Tick F P} {pay:Slip} {price:ParityPrice.Lex P}
    {s:Machine b f} {m n:Nat},
    let inv:Invoice F P:=⟨pay,event,price⟩
    let budget:=visit r u x+refreshFee u (x,y)+extra inv
    Enabled r.tab sc u x → Tracked u x D → 0<x.debt u → Safe sc u x → 
    ok.step=some y → Debit ok D y E cost → Issued u x cost D E event → Actual sc u x y cost pay → 
    reward D+2*pay.hide.length≤reward E → Flux x y cost price → 
    AtTick x s m n → m≤baseAt r.tab u.n → m+1+addRows x y≤hardMax u → Small b (n+budget) → 
    ∃t j l z,Run C I prog s (.step t) j ∧ AtTick y t l z ∧
      l≤m+1+addRows x y ∧ j≤budget ∧ z≤n+budget

variable {W:Nat}

theorem contactStep
    (plan:ProbePlan recipe prog pc meet rise q)
    (allow:Allow b recipe.tab u W K) (wt:WordSize.Axis.Integers sc u W)
    (enabled:Enabled recipe.tab sc u x) (hit:Contact x)
    (pkt:PresentAt C prog recipe.tab sc u pc K x s m n)
    (lo:m≤baseAt recipe.tab u.n) (free:m+closeCount x (physical u.n)≤hardMax u)
    (room:Small b (n+(mountedCost recipe u x m+(terminalFee u x (hardMax u)+preFee u.n)))):
    let budget:=mountedCost recipe u x m+(terminalFee u x (hardMax u)+preFee u.n)
    ∃o j z,Run C (env C u weights) prog s o j ∧
      Handover C prog recipe.tab sc u meet K x o z ∧ j≤budget ∧ z≤n+budget:=by
  obtain ⟨ctrl,H,X,name,S,Q,V,M,D₀,top,rfl,p⟩:=pkt
  obtain ⟨hi,stamp,hcap⟩:=p.bounds enabled
  have d₀:=Spot.lowered C p.start p.en.dir.cap pc
  have pos:(lower b C (pack ctrl X pc)).pc.val=pc:=
    idx_eq (p.en.dir.cap.down (show pc≤n from p.start.moves.1))
  have bound:WordSize.maxPrice u W≤K:=by have:=allow.primary;omega
  have fits:=p.fits
  have len:=plan.bound
  have lim:=maxCost recipe u x m
  obtain ⟨B,t,V',M',Q',D',Z,z,run,cost,le,sz,op,tracks,st,d,copy,hist,rt,e⟩:=
    lastVisit p.en p.cfg p.roles p.mark p.live hcap allow.max allow.wide allow.size lo p.root
      weights d₀ p.bf p.start hi p.atlas pos plan.site (by omega) (plan.yes.trans fits)
      (plan.no.trans fits) (room.down (by omega)) hit plan.hit wt bound allow.pair
      allow.hard free stamp p.history p.routes
  exact ⟨_,t,z,run,⟨ctrl,B,Z,name,S,Q',V',M',D',_,rfl,op,tracks,st,d,copy,hist,rt,
    by rw [e];exact p.baseHigh,p.blank,fits.trans le,free⟩,cost,by omega⟩

theorem nativePhase
    (plan:ProbePlan recipe prog pc meet rise q)
    (allow:Allow b recipe.tab u W K) (wt:WordSize.Axis.Integers sc u W)
    (edges:NativeEdges recipe C (env C u weights) prog sc u pc K advanceCost)
    (ph:Phase c ls) (en:Enabled recipe.tab sc u c.x)
    (state:PresentAt C prog recipe.tab sc u pc K c.x s m n)
    (mem:m≤46*grand u+2)
    (room:Small b (n+purse recipe u (contactAt c).x ls advanceCost 0)):
    let total:=purse recipe u (contactAt c).x ls advanceCost 0
    ∃o j z,Run C (env C u weights) prog s o j ∧
      Handover C prog recipe.tab sc u meet K (contactAt c).x o z ∧ j≤total ∧ z≤n+total:=by
  have p:LocalOps recipe C (env C u weights) prog sc u
      (PresentAt C prog recipe.tab sc u pc K) (Handover C prog recipe.tab sc u meet K) advanceCost 0:=by
    refine ⟨edges,?_⟩
    intro x r D s m n budget enabled _ _ hit present lo free cap
    exact contactStep plan allow wt enabled hit present lo free cap
  exact p.onPhase ph en state mem room

#print axioms contactStep
#print axioms nativePhase
end WordAudit.Clock.Agenda.Send
