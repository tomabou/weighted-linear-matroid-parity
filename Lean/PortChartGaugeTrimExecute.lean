import PortChartGaugeTrimCarry
import PortSignInstallRun

/-! Use the signed installer on the surviving old shadow, physically trim and index the live masks, and run the gauging program. The next shadow and next active tape are outputs. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

open Form (Booklet Compiled)
open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

def gauge (a : Recipe .rect (2*l) (4*l+1)) :=
  PortSignInstall.cmd a.tab ;;ₚ deliver a.tab ;;ₚ Device.fromRaw a

def gaugeFee (a : Recipe .rect (2*l) (4*l+1)) (n c deg cnt j : Nat) :=
  1630*physical n*physical n + Device.charge a n c deg cnt j

theorem debitPaid (a : Recipe .rect (2*l) (4*l+1)) (n c deg cnt j : Nat)
    (hn : 0<physical n) (bound : i≤physical n) (few : k≤physical n) :
    PortSignInstall.fee n+(debit n i k+Device.allFee a n c deg cnt j) ≤ gaugeFee a n c deg cnt j := by
  have q := quadratic hn bound few
  have lo := Nat.le_mul_of_pos_right (physical n) hn
  have high := Nat.mul_le_mul (show physical n+1 ≤ 2*physical n by omega)
    (show physical n+1 ≤ 2*physical n by omega)
  rw [Nat.mul_left_comm (2*physical n) 2, Nat.mul_assoc 2 (physical n)] at high
  unfold PortSignInstall.fee debit decodeFee Reroll.seekFee Device.allFee gaugeFee
  simp only [Nat.mul_assoc] at q ⊢
  omega

variable [Field F] [DecidableEq F]

theorem installed (legal : u.Legal)
    (p : Resident t u b p₀ x) (live : Live t u s x)
    (f : PortSignInstall.Frame x y p₀.T p₀.D (physical u.n)) :
    Live t u s y ∧ Shield t u p₀ x y ∧ (∀i,p₀.E≤i → i<p₀.R → y.index i=x.index i) := by
  have a := p.place.order
  have l := p.place.lowerZone legal
  have lo := Deck.floor t u.n
  have span := Deck.span t u.n
  have floor := ceiling t
  have high := p.room
  refine ⟨StencilPivotWindow.keep live ?_ (fun _ _=>congrFun f.field _),
    ⟨Nat.le_of_eq (f.ix _ (by omega) (by omega)).symm,
      fun _ k h _=>f.ix _ (by omega) (.inl h),f.res⟩,fun _ k _=>f.ix _ (by omega) (by omega)⟩
  intro i hi
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at hi
  exact f.ix i (by omega) (by omega)

variable [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

def Shadow (x : Ctrl F P) (p : Region) (h : Harvest F P) :=
  ∀ i∈h.board.beforeRows++h.board.beforeCols,
    Cache.raw x p.old i=ParityPivotDual.col h.board.beforeRows h.board.a i

theorem gaugeRun (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (p : Resident a.tab u h.board p₀ x) (b : Live a.tab u s x)
    (bound : ∀i∈(rack h.board).axes,i<physical u.n)
    (size : (rack h.board).axes.length≤physical u.n)
    (eq : eval s=h.board.table) (old : Shadow x p₀ h) :
    ∃ y s₂ j,Runs sc u (gauge a) x y (gaugeFee a u.n c₀ deg h.board.new.length j) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) p₀.M p₀.A y s₂ p₀.E [] ∧
      Last a.tab u h p₀ y ∧ Shield a.tab u p₀ x y ∧
      (∀i,p₀.E≤i → i<p₀.R → y.index i=x.index i) ∧
      j*width u.n+FiveStore.width s₂≤FiveStore.width s+h.board.new.length ∧
      2*(h.board.old++h.board.new).length≤physical u.n := by
  obtain ⟨m,f,win,p₁,signed⟩ := PortSignInstall.run ok p b.live.factors.dim bound size old
  obtain ⟨live,f₁,w₁⟩ := installed legal p b win
  obtain ⟨z,q,d,f₂,_,_,pins,w₂⟩ := numbered legal ok p₁ live bound eq signed
  obtain ⟨y,s₂,j,r,⟨v,w,c,bk,ptr,e,guard⟩,a₁,cost,many⟩ :=
    Device.runRawPins a hc deg ok busy routes d pins
  obtain ⟨last,frame,above⟩ := keepLast legal p₁ d f₂ w₂ c bk ptr e guard
  have hn := Nat.lt_of_lt_of_le b.live.positive b.live.narrow
  change 2*(h.board.old++h.board.new).length≤physical u.n at many
  exact ⟨y,s₂,j,(f.seq (q.seq r)).mono (debitPaid _ _ _ _ _ _ hn size (by omega)),a₁,
    last,f₁.thenShield frame,fun _ l r=>(above _ l r).trans (w₁ _ l r),cost,many⟩

#print axioms gaugeRun
end Trim
end PortGauge
