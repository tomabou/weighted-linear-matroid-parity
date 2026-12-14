import PortChartGaugeAxisBank

/-! Read the new dummy sides in the opposite order to ledger installation. No index is obtained from an abstract gate when the machine is running. -/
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

namespace Axis
open PortChart.Replay (many manyRun)
open Form (write writeRun)
open Backup (tape)
variable {a₀ : Nat} {ds : List Nat} {o : Nat} {tag side : Bool}

variable {gs : List (Gate Nat)} {g : Gate Nat}
structure Face (x : Ctrl F P) (J : Nat) (p : Gate Nat) : Prop where
  tip : x.index J=PortTwin.tip p
  bud : x.index (J+1)=PortTwin.bud p
  side : x.index (J+2)=(!p.tipRow).toNat

def stack (x : Ctrl F P) : Nat→List (Gate Nat)→Prop
  | _,[]=>True
  | J,p::ps=>Face x (J-7) p ∧ stack x (J-7) ps

theorem stack.push (g₀ : stack x (J+7+7*gs.length) gs) (p : Face x J g) :
    stack x (J+7+7*gs.length) (gs++[g]) := by
  induction gs with
  | nil=>simp [stack,p]
  | cons s gs ih=>
    simp only [List.length_cons,show J+7+7*(gs.length+1)-7=J+7+7*gs.length by omega,
      stack,List.cons_append] at g₀ ⊢
    exact ⟨g₀.1,ih g₀.2⟩

theorem stack.unpack (g₀ : Polish.list N M A x J gs) :
    stack x (J+7*gs.length) gs.reverse := by
  induction gs generalizing J with
  | nil=>trivial
  | cons s gs ih=>
    rw [List.reverse_cons,List.length_cons,
      show J+7*(gs.length+1)=J+7+7*gs.reverse.length by rw [List.length_reverse];omega]
    apply stack.push _ ⟨g₀.1.tip,g₀.1.bud,g₀.1.mode⟩
    rw [List.length_reverse]
    exact ih g₀.2

theorem stack.keep (a : stack x E gs) (h : Patch x y X V)
    (lo : 49+7*gs.length≤E) (hi : E≤X) : stack y E gs := by
  induction gs generalizing E with
  | nil=>trivial
  | cons g gs ih=>
    rw [List.length_cons] at lo
    exact ⟨⟨(h.high (by omega) (by omega)).trans a.1.tip,
      (h.high (by omega) (by omega)).trans a.1.bud,
      (h.high (by omega) (by omega)).trans a.1.side⟩,ih a.2 (by omega) (by omega)⟩

def endpoint (rowSide : Bool) (g : Gate Nat) := if rowSide then g.row else g.col
def pull := Replay.retreat 36 7 ;;ₚ
  block [.mov 35 36,.get 28 35,.inc 35,.get 29 35,.inc 35,.get 30 35,.lit 34 0]
def port (side : Bool) := if side then 28 else 29
def publish (side : Bool) := fork (.le 30 34) (write (port side) 1) (write (port (!side)) 1)
def emit (side : Bool) := pull ;;ₚ publish side

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem pullRun (sc : Scalars P) (u : Input F P) (X : Nat)
    (pos : x.index 36=J+7) (lo : 49≤J) (a : Face x J g) :
    ∃y,Runs sc u pull x y 14 ∧ Patch x y X X ∧ y.index 27=x.index 27 ∧
      y.index 36=J ∧ y.index 28=PortTwin.tip g ∧ y.index 29=PortTwin.bud g ∧
      y.index 30=(!g.tipRow).toNat ∧ y.index 34=0 := by
  let m := setI x 36 (x.index 36-7)
  let y := after sc m [.mov 35 36,.get 28 35,.inc 35,.get 29 35,.inc 35,.get 30 35,.lit 34 0]
  have p : Runs sc u (Replay.retreat 36 7) x m 7 := Replay.retreatRun sc u x _ _
  have q : Runs sc u (block [.mov 35 36,.get 28 35,.inc 35,.get 29 35,.inc 35,.get 30 35,
    .lit 34 0]) m y 7 := straight sc u m _
  have e : m.index 36=J := by unfold m;rw [set_eq,pos];omega
  refine ⟨y,p.seq q,⟨?_,rfl,rfl,rfl⟩,rfl,e,?_,?_,?_,rfl⟩
  · intro i h _;unfold Form.fixed at h
    simp only [y,after,act,m];repeat rw [set_ne _ _ (by omega)]
  · simp [y,after,act,setI,put,m,pos,show J≠36 by omega,show J≠35 by omega,a.tip]
  · simp [y,after,act,setI,put,m,pos,show J+1≠36 by omega,show J+1≠35 by omega,show J+1≠28 by omega,a.bud]
  · simp [y,after,act,setI,put,m,pos,show J+2≠36 by omega,show J+2≠35 by omega,show J+2≠28 by omega,show J+2≠29 by omega,a.side]
#print axioms pullRun

end Axis
end Trim
end PortGauge
