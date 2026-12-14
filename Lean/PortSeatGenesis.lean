import PortSeatYard
/-! From a moving yard to the exact statement consumed by the card loop. No predicates on fresh membership bits occur in the input. -/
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

structure Archive (t : Table) (u : Input F P) (R : Nat) (h : Harvest F P)
    (p : Region) (a b : Alias) (routes : Nat→List Nat) (x : Ctrl F P) : Prop where
  fence : Fenced t u R h.board p
  dim : x.index 1=physical u.n
  ctrl : PortGauge.Trim.Words x (control t u.n) p
  logStart : x.index (control t u.n+17)=p.A
  data : Logged h p.A x
  inverse : Mappings x (physical u.n) p.T a (rack h.board).axes
  bound : ∀i∈(rack h.board).axes,i<physical u.n
  few : (h.board.old++h.board.new).length≤physical u.n
  headers : Stamped x (physical u.n) (reserve h.board) a b p.B (p.X+physical u.n)
    p.R (reserve h.board).cs.reverse
  prior : History x (physical u.n) (strips p.T (physical u.n)) (reserve h.board) routes p.B h.board.old

structure Activated (x y : Ctrl F P) (N : Nat) (p : Region) (a : Alias) (xs : List Nat)
    : Prop extends Scaffold x y (scratch p.T N) p.T where
  pegs : Pegs y N p.B p.J p.E p.A p.T (scratch p.T N)
    (scratch p.T N+N) (scratch p.T N+2*N) (strips p.T N)
  ready : ∀i<N,y.index (scratch p.T N+2*N+i)=1
  lookup : ∀i<N,y.index (scratch p.T N+N+i)=scratch p.T N+address N a xs i

theorem Archive.activate (d : Archive t u R h p₀ a₀ b₀ routes x)
    (sc : Scalars P) (w₀ : Near u.n R p₀) :
    ∃y,Runs sc u (begin t ;;ₚ prepare) x y (physical u.n*(physical u.n*10+77)+43) ∧
      Activated x y (physical u.n) p₀ a₀ (rack h.board).axes := by
  obtain ⟨z,r,f,p,b⟩:=beginRun sc u t d.dim d.ctrl d.logStart
  have low:=w₀.protect
  have top:=w₀.endScratch
  have prev (i : Nat) (t : i<physical u.n) :
      z.index (p₀.T+physical u.n+i)≤physical u.n := by
    rw [f.same _ (by omega)]
    exact readBound d.inverse d.bound i t
  obtain ⟨y,q,j,a⟩:=prepareRun sc u p b (by omega) (by omega) (by omega) prev
  refine ⟨y,(r.seq q).mono ?_,⟨⟨?_,j.field.trans f.field,j.val.trans f.val,j.res.trans f.res⟩,
    a,j.live,?_⟩⟩
  · simp only [Nat.mul_add,←Nat.mul_assoc];omega
  · intro i m l
    rw [j.keep _ (by omega) (by omega) (by omega),f.same _ (by omega)]
  intro i l
  rw [j.ids _ l,f.same _ (by omega),d.inverse.back _ l]

theorem Archive.bundle (d : Archive t u R h p₀ a₀ b₀ routes x)
    (near : Near u.n R p₀) (m : Activated x y (physical u.n) p₀ a₀ (rack h.board).axes)
    (v : Vault sc u (rack h.board) (reserve h.board)) :
    Bundle y (physical u.n) (strips p₀.T (physical u.n))
      (scratch p₀.T (physical u.n)+physical u.n) (scratch p₀.T (physical u.n)) p₀.T
      p₀.J p₀.E (ledger a₀ b₀ (reserve h.board)) (paths a₀ b₀ (nextRoutes h routes)) p₀.B p₀.A
      ((itinerary h).map (alias a₀ b₀)) := by
  have ⟨l,_,e⟩:=near.protect
  have s:=near.endScratch
  have h₁:=near.aliasing
  have h₂:=near.afterCards
  have h₃:=near.afterRaw
  have h₄:=near.afterMasks
  have h₅:=d.fence.place.endAt
  have p (j) (t : p₀.T≤j) : y.index j=x.index j:=m.keep _ (by omega) (.inr t)
  have t:=d.headers.move (y:=y) (fun _ q _=>p _ (by omega))
    (fun _ q _=>p _ (by omega)) (fun _ q _=>p _ (by omega))
    (fun _ _ _=>by unfold PortGauge.Deck.value;rw [m.val])
  exact bundled (d.data.keep (fun _ q _=>p _ (by omega))) a₀ b₀
    (hotMappings d.inverse m.toScaffold (by omega)) d.bound m.lookup v
    (d.prior.move m.toScaffold l e (by omega) (by omega))
    d.fence.place.middle t (by omega)

#print axioms Archive.activate
#print axioms Archive.bundle

end PortSeat
