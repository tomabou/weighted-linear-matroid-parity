import PortSeatExit
/-! The fixed vacant halves for a phase. No route or freshMask addresses are assumed preloaded. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit.Compact (axis cut accounts routed chart Indexed)
open PortController (span)
open PortRefresh (Plan Prices)
open PortShadow (Signed)
open PortChart.Replay (many manyRun)
variable {G : Nat} {way : Bool}
open PortGauge.Trim.Pack (Numbered)
variable {s₀ : FiveStore.Store F} {d₀ : PortPivot.Bid}
variable {storage : Nat→Nat→List Nat}
open PortGauge.Trim.Pack (Finished)
open PortBatchArchive (Banks)
def table (n R : Nat) := vault n R+12*physical n
def headMasks (n R : Nat) := vault n R+16*physical n
def ownerIndex (N k : Nat) := N-1-k
def freshStripe (n R k : Nat) := depot n R+physical n*ownerIndex (physical n) k
def freshMask (n R k : Nat) := headMasks n R+physical n*ownerIndex (physical n) k

structure Locator (x : Ctrl F P) (n R : Nat) : Prop where
  route : ∀k,2*k+1<physical n→x.index (table n R+2*k)=freshStripe n R k
  support : ∀k,2*k+1<physical n→x.index (table n R+2*k+1)=freshMask n R k

theorem Locator.transport (a : Locator x n R)
    (eq : ∀i,table n R≤i→i<handle n R→y.index i=x.index i) : Locator y n R :=
  ⟨fun k l=>(eq _ (by omega) (by unfold table handle;omega)).trans (a.route k l),
   fun k l=>(eq _ (by omega) (by unfold table handle;omega)).trans (a.support k l)⟩

structure AtHalf (x : Ctrl F P) (n R i : Nat) : Prop where
  dim : x.index 1=physical n
  zero : x.index 10=0
  dep : x.index 30=depot n R+physical n*i
  target : x.index 31=headMasks n R+physical n*i
  head : x.index 32=handle n R
  count : x.index 33=2*i

def arm := ((block [.mov 32 31,.lit 10 0,.lit 33 0]) ;;ₚ hop 31 1 16) ;;ₚ hop 32 1 13
def basePair := hop 30 1 1 ;;ₚ hop 31 1 1
def advancePair := basePair ;;ₚ block [.inc 33,.inc 33]
def halfWay := loop (.le 1 33) advancePair

theorem armRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=physical n) (dep : x.index 30=depot n R)
    (org : x.index 31=vault n R) :
    ∃y,Runs sc u arm x y (physical n*35+7) ∧ Untouched x y 10 39 ∧ AtHalf y n R 0 := by
  let a:=after sc x [.mov 32 31,.lit 10 0,.lit 33 0]
  have p : Runs sc u (block [.mov 32 31,.lit 10 0,.lit 33 0]) x a 3:=straight sc u x _
  let b:=jumped a 31 16 (physical n)
  have f:=hopRun sc u a 31 1 16 (by decide) (by decide) (by decide)
  have g:=hopRun sc u b 32 1 13 (by decide) (by decide) (by decide)
  rw [show a.index 1=physical n from dim] at f
  rw [show b.index 1=physical n from dim] at g
  refine ⟨_,((p.seq f).seq g).mono (by omega),⟨?_,rfl,rfl,rfl⟩,⟨dim,rfl,?_,?_,?_,rfl⟩⟩
  · intro i l;simp only [jumped,b,a,after,act];repeat rw [set_ne _ _ (by omega)]
  · change x.index 30=_;rw [Nat.mul_zero,Nat.add_zero,dep]
  · change x.index 31+physical n*16=_
    rw [org,Nat.mul_zero,Nat.add_zero,headMasks,Nat.mul_comm]
  change x.index 31+physical n*13=_
  rw [org,handle,Nat.mul_comm]

theorem stepPair (sc : Scalars P) (u : Input F P) (dim : x.index 1=N) :
    ∃y,Runs sc u basePair x y (N*8+4) ∧
      Untouched x y 11 31 ∧ y.index 30=x.index 30+N ∧ y.index 31=x.index 31+N := by
  let b:=jumped x 30 1 N
  have f:=hopRun sc u x 30 1 1 (by decide) (by decide) (by decide)
  have g:=hopRun sc u b 31 1 1 (by decide) (by decide) (by decide)
  rw [dim] at f
  rw [show b.index 1=N from dim] at g
  refine ⟨_,(f.seq g).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i l;simp only [jumped,b];repeat rw [set_ne _ _ (by omega)]
  · change x.index 30+N*1=_;rw [Nat.mul_one]
  change x.index 31+N*1=_;rw [Nat.mul_one]

theorem advancePairRun (sc : Scalars P) (u : Input F P) (p : AtHalf x n R i) :
    ∃y,Runs sc u advancePair x y (physical n*8+6) ∧ Untouched x y 10 39 ∧ AtHalf y n R (i+1) := by
  obtain ⟨b,r,h,k,m⟩:=stepPair sc u p.dim
  have d:=straight sc u b [.inc 33,.inc 33]
  refine ⟨_,(r.seq d).mono (by simp),⟨?_,h.field,h.val,h.res⟩,
    ⟨(h.same _ (by decide)).trans p.dim,(h.same _ (by decide)).trans p.zero,?_,?_,
      (h.same _ (by decide)).trans p.head,?_⟩⟩
  · intro i l
    simp only [after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),h.same _ (by omega)]
  · change b.index 30=_;rw [k,p.dep,Nat.mul_succ,Nat.add_assoc]
  · change b.index 31=_;rw [m,p.target,Nat.mul_succ,Nat.add_assoc]
  change b.index 33+1+1=_
  rw [h.same _ (by decide),p.count];omega

theorem halfWayRun (sc : Scalars P) (u : Input F P)
    (p : AtHalf x n R 0) (size : 2*H=physical n) :
    ∃y,Runs sc u halfWay x y (H*(physical n*8+8)+1) ∧ Untouched x y 10 39 ∧ AtHalf y n R H := by
  let I (i : Nat) (y : Ctrl F P) := Untouched x y 10 39 ∧ AtHalf y n R i
  have init : I 0 x:=⟨⟨fun _ _=>rfl,rfl,rfl,rfl⟩,p⟩
  have step (i) (l : i<H) (y : Ctrl F P) (s : I i y) :
      ¬test y (.le 1 33) ∧ ∃z,Runs sc u advancePair y z (physical n*8+6) ∧ I (i+1) z := by
    obtain ⟨v,e,f,d⟩:=advancePairRun sc u s.2
    refine ⟨?_,v,e,⟨fun j k=>(f.same j k).trans (s.1.same j k),f.field.trans s.1.field,
      f.val.trans s.1.val,f.res.trans s.1.res⟩,d⟩
    rw [test,s.2.dim,s.2.count];omega
  have done (y) (s : I H y) : test y (.le 1 33) := by
    rw [test,s.2.dim,s.2.count];omega
  exact iterate I init step done
#print axioms Locator.transport
#print axioms armRun
#print axioms stepPair
#print axioms advancePairRun
#print axioms halfWayRun

end PortSeat
