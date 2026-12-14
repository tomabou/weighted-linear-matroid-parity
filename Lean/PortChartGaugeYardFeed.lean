import PortChartGaugeYardPaint

/-! Bounded Pack-to-Feed pre-installation program. A single code word fixes the inactive-link policy, independently of the instance, scalar type, and traversal. -/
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

open PortTwin.Masks (Feed)
open PeelArray (Block)

def pre (t : Table) (copy : Bool) := (calculate t ;;ₚ write copy) ;;ₚ finish
def preFee (n : Nat) := 1600*(physical n*(physical n*width n))

theorem preBound (hn : 0<n) (hl : L≤physical n) (hk : K≤physical n) :
    baseCost n+writeFee (physical n) L K+finishFee n≤preFee n := by
  have h:=growth hn
  have hw:=FiveBound.width_pos hn
  let N:=physical n
  have pos : 64≤N:=by unfold N physical; omega
  have fit:=Nat.mul_le_mul hk (show 12*N+7*L+53≤20*N by unfold N at *;omega)
  rw [Nat.mul_left_comm (physical n) 20] at fit
  have e:=Nat.mul_le_mul_left N (Nat.le_mul_of_pos_right N hw)
  have z:=Nat.mul_le_mul_left N pos
  rw [Nat.mul_comm N 64] at z
  unfold N at *
  unfold baseCost writeFee dualFee passFee finishFee squareFee preFee
  rw [Nat.mul_add (physical n) (_+_) 3,Nat.mul_add (physical n) (_*4) 2,
    ←Nat.mul_assoc (physical n) (physical n) 4,Nat.mul_comm (_*_) 4,Nat.mul_comm (physical n) 2,
    Nat.mul_comm (physical n) 3]
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableEq P]

structure Built (t : Table) (u : Input F P) (R : Nat) (h : Harvest F P)
    (p : Region) (x y : Ctrl F P) (ys : List Nat) : Prop where
  region : Fenced t u R h.board p
  feed : Feed t u h p y ys R
  pin : y.index (control t u.n+17)=p.A
  frame : Painted x y (control t u.n) p

theorem feed (a : Same x y) (b : Filed u h R y z) (c : Stamp z w (control t u.n))
    (p : Fenced t u R h.board (allocate t u R h.board))
    (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (d : Dossier copy t u h R x ys) (le : ys.length≤physical u.n)
    (word : Words w (control t u.n) (allocate t u R h.board))
    (pin : w.index (control t u.n+17)=(allocate t u R h.board).A) :
    Built t u R h (allocate t u R h.board) x w ys := by
  let reg:=allocate t u R h.board
  have pos : 0<u.n:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  obtain ⟨m,l⟩:=PaintRoom p pos
  have f:=painted a b c p
  have hi:=p.bound ar
  obtain ⟨q,r⟩:=floorQueue sp
  have ctrl:=Reroll.controlEq t u.n
  have bot:=ceiling t
  have bounds : reg.A≤w.index (header t+1):=by
    rw [f.early (by exact Nat.le_trans (Nat.le_add_right _ _) m) (by unfold guard;omega) (by omega)]
    exact hi
  have zlow:=Reroll.controlFloor t u.n
  have low : control t u.n≤reg.T:=Nat.le_trans (Nat.le_add_right _ _) m
  have e : reg.T+10*physical u.n=reg.R := by unfold reg allocate layout;dsimp only;omega
  have hold (i : Nat) (l₀ : control t u.n+18≤i) : w.index i=z.index i :=
    c.ix _ (by unfold guard;omega) (by omega) (by omega)
  have cover : reg.T+2*physical u.n≤reg.B:=p.place.maps
  have edge : control t u.n+18≤reg.T:=m
  have stripe : PortStrips.output u.n R≤reg.T:=p.stripes
  have keep (i : Nat) (h₁ : control t u.n+18≤i) (h₂ : i<reg.T) : w.index i=x.index i :=
    f.ix _ (by unfold guard;omega) (by omega) (by omega) (.inl h₂)
  have cards : drafts (physical u.n) h.front.desk.vacant h.ledger w reg.B reg.R (h.board.old++h.board.new) := by
    rw [←e]
    exact b.cards.keep (fun _ l _=>hold _ (by change reg.B≤_ at l;omega))
      (fun _ l _=>hold _ (by change reg.T+10*physical u.n≤_ at l;omega))
  have early (i : Nat) (g : guard i) (h₁ : i<control t u.n) := f.early low g h₁
  exact ⟨p,⟨⟨p.place,p.strict,bounds,word,b.links.keep (fun _ _ _=>hold _ (by omega)),cards⟩,p.backup,
    (f.ix _ (by unfold guard;omega) (by omega) (by omega) (.inl (by change _<reg.T;omega))).trans d.old,
    b.due.move c.val,d.order.copy (fun i j k=>keep i (by omega) (by omega)),
    (f.ix _ (by unfold guard;omega) (by omega) (by omega) (.inl (by change _<reg.T;omega))).trans d.ptr,
    by omega,p.stripes,d.data.copy (fun _ _ _=>early _ (by unfold guard;omega) (by omega)),
    (early 22 (by unfold guard;decide) (by omega)).trans d.len⟩,pin,f⟩

variable [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem run (ok : h.Contact sc u) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (rec : Dossier copy t u h R x ys) (perm : ys.Perm (h.board.X++h.board.Y))
    (le : ys.length≤physical u.n) (short : (rack h.board).axes.length≤physical u.n)
    (base : control t u.n+17≤R) :
    ∃y,Runs sc u (pre t copy) x y (preFee u.n) ∧
      Built t u R h (allocate t u R h.board) x y ys := by
  have pos : 0<u.n:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have region:=fitting ok sp.even base short pos
  obtain ⟨m,p,a,fix⟩:=calculateRun sc sp ar dim inner
  obtain ⟨z,q,b,cnt⟩:=present ok sp a fix rec perm le short base
  obtain ⟨y,r,c,word,pin⟩:=finishRun ok sp.even short cnt
  have sz:=enough ok sp.even short
  have e : (h.board.old++h.board.new).length=h.ledger.cs.length:=ok.annotation.all.length_eq
  exact ⟨y,((p.seq q).seq r).mono (preBound pos le (by omega)),
    feed a b c region sp ar rec le word pin⟩

#print axioms preBound
#print axioms run

end Ink

end Yard
end Trim
end PortGauge
