import WordClockInstall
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

open Fine (clockTicket sender schedule doors missFee)
def capBound (x:Sheet F P) (R w:Nat) :=
  8+x.book.cs.length*(268+2427*R+209*w)+6*x.book.cs.length

def owed (a:Recipe .rect (2*k) (4*k+1)) (u:Input F P) (x:Sheet F P)
    (R w:Nat) (inv:Invoice F P) :=
  Fine.sender a u x R w + doors u x inv.tick R w + capBound x.pre R w + outstanding x.pre R w

theorem price (tr:Debit v D y E g) (track:Tracked u x D) (legal:u.Legal) (tick:g.ticks=1)
    (a:Recipe .rect (2*k) (4*k+1)) (inv:Invoice F P) (R w:Nat) :
    seedCost x.pre R w+effort x.pre R w+FiveScan.reads (task x.pre)*inspect a u.n+
      owed a u x R w inv+clockBank a u (missFee u R w) y≤
    clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
      clockPrice a u (missFee u R w)*eventSlots inv := by
  have ready:Ready sc u x.pre:=by
    cases tr.event with
    | edit | join | rise => contradiction
    | pulse c _ _ _ =>exact v.before c
    | release c _ _ _ _ _ _ _ _ =>exact v.before c
  have byHeap:=funds ready legal R w
  have byPivot:=WordAudit.Clock.Cap.pay ready legal R w
  have count:=clockTicket tr track legal a inv R w
  rw [Fine.alarm,Fine.checks,ite_eq_left tick,ite_eq_left tick] at count
  have transfer:=clockDebit (a:=a) (tax:=missFee u R w) tr track inv
  have h:=Nat.mul_le_mul_right (inspect a u.n) count.2
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold owed capBound
  omega

theorem Install.charged (h:Install a C u prog S B X sc x.pre dec N R w K V M name top base len D₀ z n σ H)
    (beginAt:z=pre.length) (code:prog=bundle a pre done tail)
    (small:Small b (returnPc a z+1)) (exit:Small b done)
    (tr:Debit v D y E g) (track:Tracked u x D) (legal:u.Legal) (tick:g.ticks=1) (inv:Invoice F P):
    ∃ τ j,Run C (env C u weights) prog ⟨σ,H⟩ (.step τ) j ∧
      Ended a C u prog S B x.pre base len D₀ (z+109+16) (reserve a u (seedHeap x.pre) n)
        (returnPc a z) done σ H (FiveScan.run (task x.pre)).winner τ ∧
      j + owed a u x R w inv + clockBank a u (missFee u R w) y ≤
        clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
          clockPrice a u (missFee u R w)*eventSlots inv := by
  obtain ⟨τ,j,r,e,l⟩:=h.run (weights:=weights) beginAt code small exit
  exact ⟨τ,j,r,e,Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right l _) _)
    (price tr track legal tick a inv R w)⟩

#print axioms Install.charged
end Reseat
end Repair
end WordRAM.FieldCPU

