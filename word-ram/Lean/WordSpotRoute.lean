import WordSpotSource
import WordGiftLiteDispatch
import WordGiftTrackRun
import WordSpotDeckGate
import WordHighRooted
import WordGiftPosted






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

theorem Remaining.restore (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (fr:Keeps H J):Remaining tab u sc x name S X J n top Q V M D₀ m K L U:=by
  have post:=r.post.restore fr
  have tags:=r.prices.tags
  have dim:=r.post.dir.hi
  have small:=WordAudit.sizes r.post.en.legal
  have sm:Small b 66:=r.post.dir.cap.down (by unfold directory physical at *;have:=StencilQuiet.low tab;omega)
  have eq (p i j):WordRAM.get J.main .gram p i j=WordRAM.get H.main .gram p i j:=by rw [fr.main]
  refine ⟨post,?_,?_,?_,r.hist.move sm (fun _ _ _ _ _=>eq ..),?_,
    r.rooted.carry (fun _ _ _=>eq ..),⟨⟨post.bank.store,?_,?_⟩,r.prices.max,r.prices.room⟩⟩
  · rw [fr.main];exact r.flags
  · rw [fr.main];exact r.active
  · rw [fr.main];exact r.mark
  · rw [fr.main];exact r.decoded
  · rw [fr.main];exact tags.tags
  · rw [fr.aux];exact tags.aux

def ancestor (x:Sheet F P) (i j p q:Nat):=if x.line.desk.ancestorAt i=x.line.desk.ancestorAt j then q else p+4

theorem splitMeet
    (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (d₀:Display C control X σ n)
    (bf:Buffer tab S (physical u.n) (FiveBound.width u.n) (directory tab u.n) X)
    (root:Roots H x name X n (selected x))
    (hit:x.line.desk.meet=some (i,j))
    (loc:Lines b p (forkAt tab q) prog)
    (pos:σ.pc.val=p) (room:Small b 66):
    ∃J t,Run C I prog ⟨σ,H⟩ (.step (atPC σ J (ancestor x i j p q))) t ∧
      t≤180*physical u.n+43 ∧ Keeps H J ∧ Remaining tab u sc x name S X J n top Q V M D₀ m K L U ∧
      Roots J x name X n x.line.desk.meet:=by
  have dim:=r.post.dir.hi
  have h:=StencilQuiet.low tab
  have sm:=r.post.dir.cap
  have cap:Small b (header tab):=sm.down (by unfold directory at dim;omega)
  have size:Small b (physical u.n+1):=sm.down (by unfold directory at dim;omega)
  have addr:Probe.index σ (header tab)=physical u.n:=
    (d₀.fixed _ cap (.inr (.inr h))).trans bf.live.dim
  rw [show selected x=x.line.desk.meet by unfold selected;rw [hit];rfl] at root
  obtain ⟨G,t,ev,le,f,names⟩:=Consult.Track.fork (C:=C) (I:=I)
    r.post.en r.post.rows r.post.live root hit loc pos addr size room
  exact ⟨G,t,ev,le,f,r.restore f,names⟩

theorem matched
    (r:Remaining recipe.tab u sc x name S X H n top Q V M D₀ m K L U)
    (d₀:Display C control X σ n)
    (bf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) (directory recipe.tab u.n) X)
    (root:Roots H x name X n (selected x))
    (hit:x.line.desk.meet=some (i,j))
    (same:x.line.desk.ancestorAt i=x.line.desk.ancestorAt j)
    (loc:Lines b p (forkAt recipe.tab q) prog)
    (un:Lines b q unpack prog)
    (route:Lines b (q+5) (Consult.Track.Flow.block recipe front ex exit (q+5) alt) prog)
    (pos:σ.pc.val=p) (room:Small b 66):
    ∃J t pc,Run C I prog ⟨σ,H⟩ (.step (atPC σ J pc)) t ∧
      t≤180*physical u.n+584 ∧ Keeps H J ∧
      Remaining recipe.tab u sc x name S X J n top Q V M D₀ m K L U ∧
      Names J x X name n i j ∧
      ((pc=alt ∧ arc x.line i j=.fuse) ∨ Directed x i j name J recipe front ex exit pc prog):=by
  obtain ⟨B,t,ev,le,f,wb,pins⟩:=splitMeet (I:=I) r d₀ bf root hit loc pos room
  rw [show ancestor x i j p q=q from ite_eq_left same] at ev
  have cap:Small b q:=un.cap.down (Nat.le_add_right _ _)
  obtain ⟨J,c,next,lim,_,g,keys⟩:=unpackedWeak (C:=C) (I:=I) (σ:=go σ q)
    wb.post hit same pins wb.mark wb.decoded un (idx_eq cap) room
  have w:=wb.restore g
  obtain ⟨pc,j,z,bill,branch⟩:=routedWeak (σ:=σ) (C:=C) (I:=I)
    w.post hit same w.decoded w.flags.gate keys route
  exact ⟨J,_,pc,(ev.append next).append z,by omega,f.trans g,w,keys,branch⟩

#print axioms matched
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

def ticket (recipe:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P) (x:Sheet F P):=
  tripFee recipe u x + (180*physical u.n+584)

theorem ticketBound (recipe:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (len:(WordClockMin.task x).xs.length≤6*grand u):
    ticket recipe u x≤(factor recipe+66000)*mass (grand u):=by
  have h:=Spot.Tariff.perBound recipe legal len
  obtain ⟨pos,_,size⟩:=WordAudit.sizes legal
  have le:grand u≤mass (grand u):=Nat.le_mul_of_pos_right _ (Nat.mul_pos (blockDims pos).1 (Nat.succ_pos _))
  unfold ticket tripFee loadTotal loading
  rw [Nat.add_mul]
  omega

def postedBill (recipe:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (t:Sheet F P) (ls:List (Invoice F P)) :=
  (ls.map (fun i=>ticket recipe u i.tick.base)).sum + ticket recipe u t

 theorem tickets {D E:PortLedger.Record} {z:Sheet F P} {r:Ready sc u a}
    {bs:List Bill} {ts:List (WordAudit.Tick F P)}
    (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (chain:Chain r D z E bs ts ls) (track:Tracked u a D):
    postedBill tab u z ls≤(ls.length+1)*((factor tab+66000)*mass (grand u)):=by
  induction chain with
  | @stop x a D _ _=>
    simpa [postedBill] using ticketBound (x:=x) tab legal (WordClockMin.length a track).1
  | @cons x a D y z E G b bs r ts m ls δ step pay issued act fee price rest ih =>
    have bound:=ticketBound (x:=x) tab legal (WordClockMin.length a track).1
    have tail:=ih pay.next
    unfold postedBill at tail ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,issued.whereAt]
    rw [Nat.succ_mul (ls.length+1)]
    omega

theorem postedPhase (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (p:Phase c ls):
    postedBill tab u (contactAt c).x ls ≤ 33*(factor tab+66000)*
      (grand u*(grand u*(((grand u).sqrt+1)*((6*grand u).log2+2)))):=by
  obtain ⟨D,E,bs,ts,t,chain⟩:=p.trace
  have count:=p.bound.1
  have pos:=(sizes legal).1
  refine (tickets tab legal chain t).trans ((Nat.mul_le_mul_right _
    (show ls.length+1≤33*grand u by omega)).trans ?_)
  unfold mass blockWidth height
  exact le_of_eq (by ring)


#print axioms postedPhase
end WordAudit.Clock.Agenda.Send
