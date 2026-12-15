import WordClockTransientPaid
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



open WordAudit.Foreign.Weave (OnHeader Capped emit)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open WordAudit.Clock.Agenda.Shelf.Transient (Vault safe vault Keep)
open Native.Low32.Deck (Given)
open FieldCPU.Trie (rootAt startAt)
variable {G:Nat}


local notation "NN" => physical u.n
local notation "hh₀" => header a.tab
local notation "baseIx" => Agenda.Shelf.cells D₀ NN
local notation "stash₀" => Agenda.Shelf.Transient.put hh₀
local notation "due₀" => Agenda.Shelf.Transient.cost NN


open Fine (schedule missFee)
variable {extra:List Code}
open WordBootAuxCPU (atPC)
open Agenda.Carousel (calendar)


open Low32.Ingest (Same)

def changedOnly (S H:File b):Prop:=
  ∃ (g₀:Mem b) (U:File b),Low32.Chrono.Frame S.main g₀ 8 18 ∧ Same g₀ U.main 5 4 1 ∧
    U.aux=S.aux ∧ ∀lane a i j k,¬Scratch.Reserved a i j k→H.bank lane a i j k=U.bank lane a i j k

def notClock (p i j:Nat):Prop:=(p≠8 ∨ i≠18) ∧ (p≠5 ∨ j≠4) ∧ (p≠13∨i≠0∨j≠1)

def sameAxis (X Y:Tape F) (D N:Nat):Prop:=
  ∀i,(41≤i ∧ i≤50) ∨ (D+11*N≤i ∧ i<D+16*N) ∨ (D+63*N≤i ∧ i<D+63*N+2) ∨ i+7+3*N=D→Y.ix i=X.ix i

theorem paidAxis {Y:Tape F} {fin old:State b f}
    (bound:Small b (D₀+105*N)) (size:Small b n)
    (early:50<base) (pos:2≤N) (front:D₀+16*N≤base)
    (rear:base+2*len≤D₀+63*N) (big:50<D₀+42*N)
    (start:Start prog u (pack B Y fin.pc.val) n)
    (eq:lower b C (pack B Y fin.pc.val)=fin)
    (kept:∀i,31<i→Small b i→(i<base ∨ base+2*len≤i)→(i<D₀+42*N ∨ D₀+44*N≤i)→index fin i=index old i)
    (slots:∀i,41≤i→i≤50→index old i=X.ix i)
    (hdr:OnHeader old X D₀ N) (scale:∀i,D₀+63*N≤i→i<D₀+63*N+2→index old i=X.ix i)
    (_pad:31<D₀+11*N) (layout:D₀=header tab+8+3*N) (hh:40<header tab)
    (head:index old (header tab+1)=X.ix (header tab+1)):sameAxis X Y D₀ N:=by
  intro i off
  have room:Small b i:=bound.down (by omega)
  have read:index fin i=Y.ix i:=by
    have e:=FieldCPU.Trie.indexAt (j:=fin.pc.val) (C:=C) (x:=B) (Y:=Y) room
      (size.down (start.moves.2 i))
    rw [eq] at e
    exact e
  rw [←read,kept i (by omega) room (by omega) (by omega)]
  rcases off with h|h|h|h
  · exact slots i h.1 h.2
  · exact hdr i h.1 h.2
  · exact scale i h.1 h.2
  rw [show i=header tab+1 by omega];exact head

theorem paidGram {S J Z:File b}
    (pre:changedOnly S H)
    (clean:Scratch.Clean H J) (eq:Z.main .gram=(put J.main .gram 13 0 1 rows) .gram):
    ∀p i j,Small b p→Small b i→Small b j→notClock p i j→
      get Z.main .gram p i j=get S.main .gram p i j:=by
  obtain ⟨g₀,U,frm,same,_,fixed⟩:=pre
  have stable:J.main .gram=U.main .gram:=by
    funext u v w
    have far:¬Scratch.Reserved .gram u v w:=by simp [Scratch.Reserved]
    exact (clean.bank false _ _ _ _ far).trans (fixed false _ _ _ _ far)
  intro p i j sp si sj off
  obtain ⟨f,y,n⟩:=off
  have clear:¬(WordRAM.Bank.gram=WordRAM.Bank.gram ∧ p=13 ∧ i=0 ∧ j=1):=by omega
  have z:get Z.main .gram p i j=get U.main .gram p i j:=by
    unfold get
    rw [eq]
    unfold put
    rw [idx_eq sp,idx_eq si,idx_eq sj,ite_eq_right clear,stable]
  exact z.trans ((same.gr p sp i j sj (by omega)).trans (frm.gr p sp i si f j))

theorem Dock.committed {beginState:Machine b f} {e:Nat}
    (dock:Dock a C u prog S B X sc x.pre dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ pc (pc+9) n σ H)
    (loc:Campus.Location a b pc done alt prog (Origin.upgrade++(Campus.exit a done++extra)))
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (lo:31<base)
    (stamp:Large.receipt sc u x.pre σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs))
    (en:Enabled a.tab sc u x) (step:Debit v D y E g) (track:Tracked u x D) (ticks:g.ticks=1)
    (inv:Invoice F P)
    {W₀:Nat} (input:WordSize.Axis.Integers sc u W₀)
    (main:WordSize.maxPrice u W₀≤K) (advance:v.step=some y)
    (cover:WordRoll.Covers dec (grand u))
    (space:Linear.RoomFor b 4 1 K w 1 1) (sm:Small b (rows+1)) (lowSize:Small b 66)
    (fit:rows≤52*physical u.n) (dim:w≤4*grand u)
    (hi:40<hh₀) (layout:D₀=hh₀+8+3*NN)
    (src:X.ix (hh₀+5)+NN=D₀) (high:D₀+105*NN≤X.ix (hh₀+1))
    (exactBase:base=D₀+39*NN) (tailBound:base+2*len≤D₀+53*NN)
    (room:Small b (reserve a u (seedHeap x.pre) (n+8) +
      (clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
          clockPrice a u (missFee u R w)*eventSlots inv+24) + due₀))
    (large:Small b (D₀+105*NN)) (saved:Vault σ D₀ NN (grand u))

    (prior:Run C (env C u weights) prog beginState (.step ⟨σ,H⟩) e)
    (pay:e+due₀+24≤calendar u x.pre R w)
    (slots:∀i,41≤i→i≤50→index σ i=X.ix i)
    (hdr:OnHeader σ X D₀ NN)
    (scale:∀i,D₀+63*NN≤i→i<D₀+63*NN+2→index σ i=X.ix i)
    (pre:changedOnly beginState.file H):
    ∃h t q Z V' M' τ Y,Run C (env C u weights) prog
      beginState (.step ⟨τ,Z⟩) (e+(h+t+q)) ∧
      TripleTable Z V' M' (rows+1) R w K ∧ Origin.ReadyAt Z (rows+1) ∧ Low32.Const Z.env ∧
      (∀p i j,Small b p→Small b i→Small b j→notClock p i j→
        get Z.main .gram p i j=get beginState.file.main .gram p i j) ∧
      get Z.main .gram 13 0 1=rows ∧
      Bias.Focused sc u y V' M' dec (rows+1) rows ∧
      Stitch.Resident sc (Ground u) V' M' dec (rows+1) rows (WordClockMin.o y) ∧
      (∀l<rows,V' l=V l ∧ M' l=M l) ∧
      τ.pc.val=done+16+35+551 ∧
      Buffer a.tab S NN (width u.n) D₀ Y ∧
      Start prog u (pack B Y τ.pc.val) (reserve a u (seedHeap x.pre) (n+8)+h+q) ∧
      lower b C (pack B Y τ.pc.val)=τ ∧ Atlas τ D₀ NN (grand u) ∧
      (∃val,Selected sc x.pre τ val) ∧ At (done+16+35+551) extra prog ∧
      sameAxis X Y D₀ NN ∧
      e+(h+t+q)+owed a u x R w inv+clockBank a u (missFee u R w) y ≤
        clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
          clockPrice a u (missFee u R w)*eventSlots inv:=by
  have pos:2≤NN:=by obtain ⟨_,ax,_⟩:=saved.saved;have:=ax.okay;have:=ax.small;omega
  obtain ⟨s,h,t,Z,V',M',τ,q,Y,run,_,table,atRow,cst,gg,ptr,focus,res,old,fee,here,
    buf,start,eq,view,sel,after,kept,clean,bill⟩:=dock.advancePaid (weights:=weights)
      loc reg hit lo stamp en step track ticks inv input main advance cover space sm lowSize
      fit dim hi layout src high (by omega) room large saved
  unfold countdown at bill
  refine ⟨h,t,q,Z,V',M',τ,Y,prior.append run,table,atRow,cst,paidGram pre clean gg,ptr,focus,res,old,
    here,buf,start,eq,view,sel,after,?_,by omega⟩
  exact paidAxis (C:=C) (base:=base) (len:=len) large (room.down (by omega))
    (by omega) pos (by omega) (by omega) (by omega) start eq kept slots hdr scale (by omega) layout hi
    (dock.shown.keep _ (large.down (by omega)) (by unfold Arena.pinned;omega))
#print axioms Dock.committed
end Reseat
end Repair
end WordRAM.FieldCPU
