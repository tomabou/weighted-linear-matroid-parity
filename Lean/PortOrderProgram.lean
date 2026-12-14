import PortOrderRoute
/-! From the actual loaded panel to three integral program counters in
a single linked machine, priced against the first actual receipt. -/
namespace PortOrderProgram
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortBill (physical)
open ParityPrice (Lex)
open PortDiscoveryWake (Lit front land motion)
open PortPrimePC (Landed fee)
open PortPrimeTarget (threshold)
open PortPrimePanel (landAt prefixAt place)
open PortZeroBill (log)
open PortNative (Interior)
open PortOrder (probe detect Observed)
open PortChart.PriceBank (program)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}

open PortOrderRoute (Routed)
open PortOrderPanel (lead resume)
open PortNativePC (beginAt)



def left (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  PortLaneColdLaunch.insert a price ++ lead a price

def after (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (quiet pp pi : Nat) :=
  left a price ++ PortOrderRoute.code a price (left a price) quiet pp pi

def later (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (quiet pp pi : Nat) (right : Program) :=
  PortOrderRoute.code a price (left a price) quiet pp pi ++ right

def programAt (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (quiet pp pi : Nat) (right : Program) :=
  lead a price ++ later a price quiet pp pi right

theorem entry (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :
    beginAt a price (left a price)=resume a price := by
  rw [left,PortLaneColdPC.address,lead,PortPrimePanel.address];rfl

theorem aligned (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (quiet pp pi : Nat) (right : Program) :
    middle a price (programAt a price quiet pp pi right)=
      PortScanBoot.middle a price (after a price quiet pp pi ++ right) := by
  simp only [middle,programAt,later,after,left,List.append_assoc]

theorem priceAdd (prior : PortRosterBootPC.Ready t price D z) :
    fee prior 16+(263*D.N+17)≤fee prior 20 := by
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have lower := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
  unfold fee
  rw [Nat.mul_assoc (38+16),Nat.mul_assoc (38+20)]
  omega

theorem run (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab)
    (reject ret quiet pp pi : Nat) (right gap tail : Program) (pc : x.pc=cursor a price) :
    ∃ y n, Segment (step (body a price reject ret (middle a price
      (programAt a price quiet pp pi right)) gap tail) D.sc D.u) x y n ∧ n≤fee prior 20 ∧
      ∃ δ i j bs, Routed prior δ y i j bs quiet pp pi := by
  obtain ⟨v,b,r,lim,p,δ,i,j,bs,o⟩:=PortOrderPanel.run a h wide reject ret
    (later a price quiet pp pi right) gap tail pc
  obtain ⟨y,e,g,m,q⟩:=PortOrderRoute.run a price reject ret quiet pp pi
    (left a price) right gap tail wide o (p.trans (entry a price).symm)
  rw [aligned]
  change Segment (step (body a price reject ret (middle a price
    (programAt a price quiet pp pi right)) gap tail) D.sc D.u) _ _ _ at r
  rw [aligned] at r
  exact ⟨y,_,join r g,by rw [Nat.add_comm];exact Nat.le_trans (Nat.add_le_add lim m) (priceAdd prior),δ,i,j,bs,q⟩

#print axioms run
#print axioms priceAdd
end PortOrderProgram
