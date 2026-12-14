import PortSeatReopen
/-! Persistent immutable masks are looked up by the actual bud at the end of the *old* search. Never identify them with the changing support. -/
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

def handle (n R : Nat) := vault n R+13*physical n

def Hooks (x : Ctrl F P) (n R : Nat) (w : Books P) (routes : Nat→List Nat) :=
  ∀k∈w.cs,
    let S:=x.index (handle n R+bud w k)
    depot n R≤S ∧ S+physical n≤depot n R+physical n*physical n ∧
      ∀i<physical n,w.sets k i=true → x.index (S+i)=(decide (i∈routes k)).toNat

theorem Hooks.blank (e : w.cs=[]) : Hooks x n R w routes := by
  intro k m;rw [e] at m;contradiction

theorem Hooks.move (h : Hooks x n R w routes) (buds : ∀k∈w.cs,bud w k<physical n)
    (eq : ∀i,handle n R≤i→i<handle n R+physical n→y.index i=x.index i)
    (keep : ∀i,depot n R≤i→i<depot n R+physical n*physical n→y.index i=x.index i) :
    Hooks y n R w routes := by
  intro k m
  have s:=buds k m
  dsimp only
  rw [eq _ (by omega) (by omega)]
  obtain ⟨e,l,v⟩:=h k m
  exact ⟨e,l,fun i a b=>(keep _ (by omega) (by omega)).trans (v i a b)⟩

theorem Hooks.old (r : h.Restart sc u routes) (a : Hooks x u.n R h.ledger routes)
    (mk : k∈h.board.old) :
    let S:=x.index (handle u.n R+bud (reserve h.board) k)
    depot u.n R≤S ∧ S+physical u.n≤depot u.n R+physical u.n*physical u.n ∧
      ∀i<physical u.n,(reserve h.board).sets k i=true → x.index (S+i)=(decide (i∈routes k)).toNat := by
  rw [Gauge.Heritage.sameBudContact r.contact mk]
  obtain ⟨e,l,v⟩:=a _ (Gauge.Heritage.labelContact r.contact mk)
  exact ⟨e,l,fun i a b=>v _ a ((congrFun (Gauge.Heritage.sameMaskContact r.contact mk) i).symm.trans b)⟩

theorem hookBound (pos : 0<n) : handle n R+physical n≤depot n R := by
  have s : 14≤physical n:=by unfold physical;omega
  have e:=Nat.mul_le_mul_right (physical n) s
  unfold handle depot
  omega
#print axioms Hooks.blank
#print axioms Hooks.move
#print axioms Hooks.old
#print axioms hookBound

end PortSeat
