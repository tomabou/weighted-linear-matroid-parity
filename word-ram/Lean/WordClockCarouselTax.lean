import WordClockCarouselGap
import WordClockTemplateAll
import WordClockResumed
import WordFieldCapDock
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock

open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}

open FiveIndexCost (depth)
open WordClockMin (misses)
theorem core_reserve (sz:(task x).xs.length≤6*grand u) (pos:0<grand u)
    (keys:x.book.cs.length≤2*grand u) (r w:Nat) :
    core x r w ≤ 64*grand u*tax u r w + (FiveScan.run (task x)).misses.length*tax u r w := by
  let n:=(task x).xs.length
  let D:=depth (6*grand u)
  let z:=(FiveScan.run (task x)).misses.length
  have wz : (FiveScan.run (task x)).winner.toList.length≤1:=by
    cases (FiveScan.run (task x)).winner <;>simp
  have a:=bankCost sz pos rfl r w
  obtain ⟨small,high⟩:=FiveIndexCost.one (task x) sz
  have cnt:=(WordClockTrace.actual (task x)).2
  have dp:1≤D:=by unfold D depth;omega
  have g:=Nat.le_mul_of_pos_right (grand u) dp
  have rank: x.book.cs.length + (WordClockTrace.contests (task x)).length +
      (4*FiveIndexCost.allowance (task x)+32*n) ≤ 1024*grand u*D + 16*z*D := by
    have p: (6*(6*grand u)+2*FiveScan.reads (task x)) * D ≤
        (38*grand u+2*z)*D := by
      apply Nat.mul_le_mul_right;unfold FiveScan.reads z;omega
    have h:=Nat.le_trans high p
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at h
    rw [Nat.mul_assoc 1024,Nat.mul_assoc 16]
    unfold n;omega
  have h:=Nat.mul_le_mul_right (bundle r w) rank
  rw [Nat.add_mul,Nat.add_mul (1024*grand u*D)] at h
  have s:=Nat.mul_le_mul_left (x.book.cs.length + (WordClockTrace.contests (task x)).length)
    (show 268+2427*r+209*w≤bundle r w by unfold bundle cost;omega)
  unfold core tax
  dsimp only
  unfold bundle at a h s ⊢
  unfold D z n at *
  simp only [FiveScanFast.height,Nat.mul_assoc,Nat.mul_left_comm _ 7,Nat.mul_left_comm (grand u) 128,
    Nat.mul_left_comm (List.length _) 128] at a h s ⊢
  omega


namespace Agenda.Carousel
open PortBill (physical)
open Shelf (height)

open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (costBound)


def unitCost (g r w:Nat):=g*depth (6*g)*Clock.cost r w
structure Envelope (g n r w:Nat):Prop where
  small:4*n≤unitCost g r w
  size:512*g≤unitCost g r w
  tail:n*(n.log2+3)≤3*unitCost g r w
  layers:2^height g*height g*(7+Clock.unit r w)≤84*unitCost g r w
  gap:2*(6*g)*(292+2427*r+209*w)≤21*unitCost g r w
  width:2^height g≤12*g

theorem envelope (pos:0<g) (size:n≤128*g) (r w:Nat):Envelope g n r w:=by
  have d:4≤depth (6*g):=by
    have t:=FiveIndexCost.monotone (show 4≤2*(6*g) by omega)
    have : Nat.log2 4=2:=by decide
    unfold depth;omega
  have c:128≤Clock.cost r w:=by unfold Clock.cost;omega
  have a:=Nat.mul_le_mul (Nat.mul_le_mul_left g d) c
  have sz:512*g≤unitCost g r w:=by unfold unitCost;omega
  have D:height g≤depth (6*g):=(Shelf.small _ pos).2.2.2
  have tiny:7+Clock.unit r w≤7*Clock.cost r w:=by unfold Clock.unit Clock.cost;omega
  have big:292+2427*r+209*w≤7*Clock.cost r w:=by unfold Clock.cost;omega
  have width:2^height g≤12*g:=(Shelf.small _ pos).2.1
  refine ⟨by omega,sz,?_,?_,?_,width⟩
  · have l:n.log2+3≤3*depth (6*g):=by
      by_cases zero:n=0
      · rw [zero,show Nat.log2 0=0 by decide];omega
      have q:n<2^((2*(6*g)).log2+1+4):=by
        have h:2*(6*g)<2^((2*(6*g)).log2+1):=Nat.lt_log2_self
        rw [Nat.pow_add,show 2^4=16 from rfl];omega
      have:=(Nat.log2_lt zero).mpr q
      unfold depth at *;omega
    have bound:=Nat.mul_le_mul size l
    have unit:=Nat.mul_le_mul_left (g*depth (6*g)) c
    unfold unitCost
    rw [show 128*g*(3*depth (6*g))=384*(g*depth (6*g)) by ring] at bound
    omega
  · refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul width D) tiny) ?_
    unfold unitCost;exact le_of_eq (by ring)
  have zb:=Nat.mul_le_mul_left g d
  have size':=Nat.mul_le_mul_right (Clock.cost r w) zb
  have l:=Nat.mul_le_mul_left (2*(6*g)) big
  rw [show 2*(6*g)*(7*Clock.cost r w)=84*(g*Clock.cost r w) by ring] at l
  rw [show g*4*Clock.cost r w=4*(g*Clock.cost r w) by ring] at size'
  unfold unitCost;omega

theorem invoiceOne (bids:ReadyClock sc u x) (pos:0<g) (e:Envelope g n r w)
    (lim:(task x).xs.length≤6*g) (l s:Bool):
    bill x r w g n l s≤500*unitCost g r w:=by
  have h:=(members bids l s).2
  obtain ⟨small,size,_,layers,_,width⟩:=e
  unfold bill budget Primer.expense price Agenda.fee Agenda.price registerFee
    trimmedFee sortCharge tuneFee WordRAM.FieldCPU.Repair.Reseat.Scatter.fee Clock.Gather.cost
  omega

theorem sortedBound (bids:ReadyClock sc u x) (pos:0<g) (e:Envelope g n r w)
    (lim:(task x).xs.length≤6*g):
    credit x r w g n 4≤2100*unitCost g r w:=by
  have a:=invoiceOne bids pos e lim (arm 0) (hand 0)
  have b:=invoiceOne bids pos e lim (arm 1) (hand 1)
  have c:=invoiceOne bids pos e lim (arm 2) (hand 2)
  have d:=invoiceOne bids pos e lim (arm 3) (hand 3)
  have:=e.small;have:=e.size
  simp only [credit];omega

theorem gapBound (pos:0<g) (e:Envelope g n r w) (lim:(task x).xs.length≤6*g):
    tax x r w n≤1700*unitCost g r w:=by
  have a:=Nat.mul_le_mul_right (292+2427*r+209*w) (Nat.mul_le_mul_left 2 lim)
  have:=e.small;have:=e.size;have:=e.gap
  unfold tax meter initial targetBudget rankFee finishFee Gap.fee;omega

theorem treeBound (pos:0<g) (e:Envelope g n r w):
    WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder.tariff n≤2400*unitCost g r w:=by
  have:=e.tail;have:=e.small;have:=e.size
  unfold WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder.tariff WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder.opening Clock.Template.Census.cost Clock.Template.price
  rw [Nat.mul_assoc 720];omega

/-- Reserve 1,500N+1,024 more units, *in addition to* the measured native
Deck load and restore routines. This allowance need not be spent. -/
def calendar (u:Input F P) (x:Sheet F P) (r w:Nat):=
  let n:=physical u.n
  credit x r w (grand u) n 4 + tax x r w n + WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder.tariff n + (3+224*n) + (3+10*n) +
    (1500*n+1024) + costBound u r w

theorem originBound (pos:0<g) (size:n≤128*g) (le:m≤52*n) (small:w≤4*g)
    (r:Nat):Origin.fee r w m ≤725*unitCost g r w:=by
  have d:4≤depth (6*g):=by
    have t:=FiveIndexCost.monotone (show 4≤2*(6*g) by omega)
    have : Nat.log2 4=2:=by decide
    unfold depth;omega
  have c:128+387*r≤Clock.cost r w:=by unfold Clock.cost;omega
  have u:=Nat.mul_le_mul (Nat.mul_le_mul_left g d) c
  rw [show g*4*(128+387*r)=512*g+1548*(r*g) by ring] at u
  have rate:layerCost w m 4+3≤1080000*g:=by
    unfold layerCost digitFee offFee diagFee quadCost entryFee;omega
  have v:=Nat.mul_le_mul_left r rate
  rw [show r*(1080000*g)=1080000*(r*g) by ring] at v
  unfold Origin.fee Dynamic.fee Linear.primFee insertCost unitCost;omega

theorem calendarBound (bids:ReadyClock sc u x) (legal:u.Legal)
    (lim:(task x).xs.length≤6*grand u) (r w m:Nat) (le:m≤52*physical u.n) (sm:w≤4*grand u):
    calendar u x r w+Origin.fee r w m≤64*grand u*Clock.tax u r w:=by
  obtain ⟨pos,_,size⟩:=WordAudit.sizes legal
  have e:=envelope pos size r w
  have orig:=originBound pos size le sm r
  have a:=sortedBound bids pos e lim
  have b:=gapBound pos e lim
  have c:=treeBound pos e
  have:=e.small;have:=e.size
  have s:64*grand u*Clock.tax u r w=8192*unitCost (grand u) r w:=by
    unfold unitCost Clock.tax;ring
  have t:6*grand u*Clock.tax u r w=768*unitCost (grand u) r w:=by
    unfold unitCost Clock.tax;ring
  unfold calendar costBound;dsimp only;omega
#print axioms calendarBound
end Agenda.Carousel
end Clock
end WordAudit
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}

open WordAudit.Clock (Cycle.Array Cycle.loc Cuts.pop)
open WordAudit.Clock
variable {names colorAt J:Nat→Nat} {xs:List Nat} {slot cut endAt win fail line arg:Nat}


variable {old:State b f}

variable {I:InputROM b f}



open Native.Alarm (Quote Ground Label ReadyClock)
open WordClockMin (role hgt o both)
open WordClockJump (active)
variable {sender:Nat} {lane side:Bool}



open WordAudit.Clock.Heap (Pins)
variable {tree:Bank x}


variable {g₀:Key}

open FiveScanFast (eventTree)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
variable {pre tail:List Code} {z:Nat}

open WordAudit.Clock.Heap (mutableRoot)
variable {i' j' p' n' :Nat}
variable {s₀ s₁:FiveScanFast.Lane (task x)}

variable {v₀ v₃:Datum x} {υ:State b f}

open StencilPort (header)
variable {fuel:Nat} {H₀ H₁:File b}

variable {rows hitPc:Nat} {lhs rhs:Nat→Nat}


open Native.Low32.Salary.Roster.Journal.Meter
open WordClockMin (bid)
variable {dest alt:Nat}


open Fine (schedule missFee)
variable {extra:List Code}


open WordBootAuxCPU (atPC)
variable {bottom roof:Nat}


open WordAudit.Clock.Agenda.Carousel (calendarBound)
open WordClockMin (misses)

theorem paidTogether (en:Enabled a.tab sc u x)
    (tr:Debit v D y E g) (track:Tracked u x D) (tick:g.ticks=1)
    (inv:Invoice F P) (R w rows:Nat) (fit:rows≤52*physical u.n) (dim:w≤4*grand u):
    WordAudit.Clock.Agenda.Carousel.calendar u x.pre R w+Origin.fee R w rows+jobFee a u x.pre R w+
      owed a u x R w inv+clockBank a u (missFee u R w) y≤
    clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
      clockPrice a u (missFee u R w)*eventSlots inv+24:=by
  have ready:ReadyClock sc u x.pre:=by
    have pre:=WordRelative.Signed.reached en.big en.even en.legal en.reached
    cases tr.event with
    | edit | join | rise => contradiction
    | pulse c trail _ _ =>exact ⟨v.before c,pre.sweep trail⟩
    | release c trail _ _ _ _ _ _ _ =>exact ⟨v.before c,pre.sweep trail⟩
  have len:=(WordClockMin.law tr).size tick
  have pos:=(WordAudit.sizes en.legal).1
  have count:(task x.pre).xs.length=2*(grand u+x.book.cs.length):=
      len.trans (RoundState.countAxes v.state.mounted.st v.state.even)
  have lim:(task x.pre).xs.length≤6*grand u:=len.trans_le (WordClockMin.length v track).1
  have keys:=WordSize.tickets v track
  have adjust:WordAudit.Clock.Agenda.Carousel.calendar u x.pre R w+Origin.fee R w rows+Fine.meter x.pre R w ≤
      128*grand u*missFee u R w*eventSlots inv+(misses x g).length*missFee u R w:=by
    have t:=calendarBound ready en.legal lim R w rows fit dim
    have q:=WordAudit.Clock.core_reserve (u:=u) (x:=x.pre) lim pos keys R w
    have o:=Fine.fitsClock (x:=x.pre) (by omega) R w
    have v:128*grand u*missFee u R w≤128*grand u*missFee u R w*eventSlots inv:=
      Nat.le_mul_of_pos_right _ (by unfold eventSlots;omega)
    change WordAudit.Clock.Agenda.Carousel.calendar u x.pre R w+Origin.fee R w rows≤64*grand u*missFee u R w at t
    change WordAudit.Clock.core x.pre R w≤64*grand u*missFee u R w+
      (FiveScan.run (task x.pre)).misses.length*missFee u R w at q
    rw [misses,ite_eq_left tick]
    rw [Nat.mul_assoc 64] at t q
    rw [Nat.mul_assoc 128] at v ⊢;omega
  have byHeap:=funds ready.1 en.legal R w
  have byPivot:=WordAudit.Clock.Cap.pay ready.1 en.legal R w
  have transfer:=clockDebit (a:=a) (tax:=missFee u R w) tr track inv
  have readBound:FiveScan.reads (task x.pre)≤1+(misses x g).length:=by
    rw [FiveScan.reads,misses,ite_eq_left tick]
    cases (FiveScan.run (task x.pre)).winner <;>simp;omega
  have reads:=Nat.mul_le_mul_right (inspect a u.n) readBound
  rw [Nat.add_mul,Nat.one_mul] at reads
  unfold owed capBound jobFee schedule
  omega

#print axioms paidTogether
/-- Tick case: no fresh cap scan or uncharged read between the calendar and origin update. -/
theorem Dock.paid
    (dock:Dock a C u prog S B X sc x.pre dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ pc (pc+9) n σ H)
    (loc:Campus.Location a b pc done alt prog (Origin.upgrade++extra))
    (roomDest:done+16+35≤n) (roomAlt:alt≤n)
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (lo:31<base)
    (stamp:Large.receipt sc u x.pre σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs))
    (en:Enabled a.tab sc u x) (step:Debit v D y E g) (track:Tracked u x D) (ticks:g.ticks=1)
    (inv:Invoice F P)
    {W₀:Nat} (input:WordSize.Axis.Integers sc u W₀)
    (main:WordSize.maxPrice u W₀≤K) (advance:v.step=some y)
    (cover:WordRoll.Covers dec (grand u))
    (space:Linear.RoomFor b 4 1 K w 1 1) (sm:Small b (rows+1)) (lowSize:Small b 66)
    (fit:rows≤52*physical u.n) (dim:w≤4*grand u):
    ∃ s:Machine b f, ∃ h t Z V' M',Run C (env C u weights) prog
      ⟨σ,H⟩ (.step (atPC s.cpu Z (done+16+35))) (h+t) ∧
      t≤Origin.fee R w rows ∧
      TripleTable Z V' M' (rows+1) R w K ∧ Origin.ReadyAt Z (rows+1) ∧ Low32.Const Z.env ∧
      Z.main .gram=(put s.file.main .gram 13 0 1 rows) .gram ∧ get Z.main .gram 13 0 1=rows ∧
      Bias.Focused sc u y V' M' dec (rows+1) rows ∧
      Stitch.Resident sc (Ground u) V' M' dec (rows+1) rows (WordClockMin.o y) ∧
      (∀l<rows,V' l=V l ∧ M' l=M l) ∧
      (go s.cpu (done+16+35)).pc.val=done+16+35 ∧
      (∃val,Selected sc x.pre (go s.cpu (done+16+35)) val) ∧
      ClockHome a C u prog S B base len D₀
        (reserve a u (seedHeap x.pre) (n+8)+h) σ (go s.cpu (done+16+35)) ∧
      Scratch.Clean H s.file ∧
      WordAudit.Clock.Agenda.Carousel.calendar u x.pre R w+(h+t)+owed a u x R w inv+clockBank a u (missFee u R w) y ≤
        clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
          clockPrice a u (missFee u R w)*eventSlots inv+24:=by
  have ready:Ready sc u x.pre:=by
    cases step.event with
    | edit | join | rise => contradiction
    | pulse c _ _ _ =>exact v.before c
    | release c _ _ _ _ _ _ _ _ =>exact v.before c
  have pay:=paidTogether en step track ticks inv R w rows fit dim
  obtain ⟨s,h,run,fee,⟨G,_,d⟩,clean,_,_,home⟩:=
    dock.shared (weights:=weights) loc (by omega) roomAlt reg hit lo ready stamp
  have small:n≤reserve a u (seedHeap x.pre) (n+8)+h:=by unfold reserve;omega
  obtain ⟨_,Z,t,V',M',append,cut,table,atRow,cst,g,ptr,focus,exactRow,old,exit,sel⟩:=
    Origin.engaged (C:=C) (I:=env C u weights) en input main advance step
      (Nat.lt_of_lt_of_eq (by decide:0<1) ticks.symm) loc.more
      (dock.room.down (by unfold reserve;omega)) d cover space sm lowSize
  refine ⟨s,h,t,Z,V',M',run.append append,cut,table,atRow,cst,g,ptr,focus,exactRow,old,exit,sel,?_,clean,by omega⟩
  obtain ⟨Y,buf,startAt,above,shown,kept⟩:=home
  exact ⟨Y,buf,⟨⟨Nat.le_trans (Nat.le_of_eq exit) (Nat.le_trans roomDest small),startAt.moves.2⟩,
      startAt.prog,startAt.rows,startAt.pairs,startAt.columns⟩,above,
      ⟨shown.keep,shown.data,shown.out,shown.low⟩,kept⟩
#print axioms Dock.paid
end Reseat
end Repair
end WordRAM.FieldCPU

