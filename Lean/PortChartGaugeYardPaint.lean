import PortChartGaugeYardStage

/-! The mutation frame for the live yard. The control words, high scratch, and published cards are bounded even when the prephase roster and signed tapes coincide numerically. -/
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

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}

structure Painted (x y : Ctrl F P) (Z : Nat) (p : Region) : Prop where
  ix : ∀i,guard i → i<Z ∨ Z+13≤i → i≠Z+17 → i<p.T ∨ p.A≤i → y.index i=x.index i
  val : ∀i,i<p.B ∨ p.E≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem Painted.early (f : Painted x y Z p₀) (lo : Z≤p₀.T) (g : guard i) (a : i<Z) :
    y.index i=x.index i :=
  f.ix _ g (.inl a) (by omega) (.inl (by omega))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableEq P]

theorem painted (a : Same x y) (b : Filed u h R y z) (c : Stamp z w (control t u.n))
    (p : Fenced t u R h.board (allocate t u R h.board)) :
    Painted x w (control t u.n) (allocate t u R h.board) := by
  let reg:=allocate t u R h.board
  have m : reg.T+2*physical u.n≤reg.B := p.place.maps
  have j : reg.E=reg.B+7*(h.board.old.length+h.board.new.length) := by
    rw [show reg.E=reg.J+7*h.board.new.length from p.place.last,
      show reg.J=reg.B+7*h.board.old.length from p.place.middle]
    omega
  have l : reg.E≤reg.X:=p.place.axes
  have q : reg.X+physical u.n≤reg.R:=p.bands.1
  have d : reg.R+physical u.n*(h.board.old++h.board.new).length≤reg.A:=p.place.fit
  rw [List.length_append] at d
  have e : reg.T+10*physical u.n=reg.R := by unfold reg allocate layout;dsimp only;omega
  have last : reg.B=reg.T+4*physical u.n := rfl
  refine ⟨?_,?_,c.field.trans (b.field.trans a.field),c.res.trans (b.res.trans a.res)⟩
  · intro i g r s h₀
    change i<reg.T ∨ reg.A≤i at h₀
    refine (c.ix _ g r s).trans (Eq.trans ?_ (a.keep _ g))
    change Archive y z h.ledger reg.T (physical u.n) h.front.desk.vacant reg.B
      (reg.T+10*physical u.n) h.board.old h.board.new at b
    exact b.keep _ (.inl g) (by omega) (by omega) (by omega)
  intro i g
  change i<reg.B ∨ reg.E≤i at g
  refine (congrFun c.val i).trans (Eq.trans ?_ (congrFun a.val i))
  apply b.val
  change i<reg.B ∨ reg.B+7*(h.board.old.length+h.board.new.length)≤i
  omega

theorem PaintRoom (p : Fenced t u R h.board (allocate t u R h.board))
    (a : 0<u.n) : control t u.n+18≤roof u.n R ∧ control t u.n+18≤PortStrips.base u.n R := by
  have e:=p.low
  have m : R+560*physical u.n≤roof u.n R:=p.fixed
  have pos : 1≤physical u.n:=by unfold physical;omega
  unfold PortStrips.base
  omega

omit [DecidableEq F] [IntModule P] [LE P] [DecidableEq P] in
theorem Painted.live (f : Painted x y (control t u.n) p₀)
    (m : control t u.n+18≤p₀.T) (sep : p₀.T≤p₀.A) (a : p₀.A≤x.index (header t+1))
    (b : Live t u s x) : Live t u s y := by
  have e:=Reroll.controlEq t u.n
  have g:=Deck.span t u.n
  have l:=ceiling t
  refine StencilPivotWindow.keep b ?_ (fun i _=>congrFun f.field i)
  intro i k
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at k
  exact f.ix i (by unfold guard;omega) (by omega) (by omega) (by omega)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableEq P] in
theorem Painted.restore (f : Painted x y (control t u.n) p₀)
    (m : control t u.n+18≤p₀.T) (sp : PortFreshBank.Space t u x) :
    PortCopyFrame.Frame t u x y := by
  have e:=Reroll.controlEq t u.n
  have l:=ceiling t
  have before:=PortFreshBank.before t u
  have g:=low sp
  exact ⟨Nat.le_of_eq (f.early (by omega) (by unfold guard;omega) (by omega)).symm,
    fun _ _ _ _=>f.early (by omega) (by unfold guard;omega) (by omega),f.res⟩

#print axioms painted
#print axioms Painted.live
#print axioms Painted.restore

end Ink

end Yard
end Trim
end PortGauge
