import PortChartGaugeAxisOpen

/-! The tracked input area is immutable while an active stream is being published. Every one of the six stable scans has an explicit quadratic invoice. -/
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

open PortStrips (Strip Board base output)
open ForestLine.Executable (Desk)
variable {a₁ : Desk F P} {gs : List (Gate Nat)}

theorem sizeOfStrip (a : Strip t u R k xs x) :
    xs.length≤physical u.n := by
  have l := a.low
  have h := a.high
  have e := a.size
  unfold PortStrips.slab at l h
  rw [Nat.mul_succ] at h
  omega

structure Track (t : Table) (u : Input F P) (R K J E : Nat) (ys : List Nat)
    (gs : List (Gate Nat)) (x : Ctrl F P) : Prop where
  walk : Walk x K ys
  endList : K+ys.length≤E
  upper : ys.length≤4*physical u.n
  positive : 0<u.n
  header : x.index 12=base u.n R
  floor : 49≤base u.n R
  limit : output u.n R≤E
  start : x.index 21=J
  finish : x.index 18=E
  lo : 49≤J
  eq : E=J+7*gs.length
  cards : stack x E gs.reverse
  few : gs.length≤physical u.n

theorem Track.preserved (a : Track t u R K J E ys gs x) (f : Patch x y X V)
    (high : E≤X) : PortStrips.Preserved u.n R x y := by
  have l := a.floor;have r := a.limit
  exact fun _ d h=>f.high (by omega) (by omega)

theorem Track.keep (a : Track t u R K J E ys gs x) (f : Patch x y X V)
    (high : E≤X) : Track t u R K J E ys gs y := by
  have l := a.lo;have e := a.eq; have d := a.endList
  refine ⟨a.walk.keep f (by omega),a.endList,a.upper,a.positive,
    (f.low (by omega) (by decide) (by decide)).trans a.header,a.floor,a.limit,
    (f.low (by omega) (by decide) (by decide)).trans a.start,
    (f.low (by omega) (by decide) (by decide)).trans a.finish,a.lo,a.eq,?_,a.few⟩
  exact a.cards.keep f (by rw [List.length_reverse];omega) high

theorem runFee (pos : 0<N) (bound : k<4) (amount : i≤N) (len : j≤4*N) :
    issueFee k j i≤55*N*N := by
  have ll := Nat.le_mul_of_pos_right N pos
  have p := Nat.mul_le_mul amount (show 7*j+15≤43*N by omega)
  rw [Nat.mul_left_comm N 43] at p
  unfold issueFee stripFee
  rw [Nat.mul_assoc]
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem Track.old (a : Track t u R K J E ys gs x) (sc : Scalars P) (tag : Bool)
    (s : Strip t u R k xs x) (bound : k<4) (out : x.index 27=X) (high : E≤X) :
    ∃y,Runs sc u (issue k tag) x y (55*physical u.n*physical u.n) ∧
      Sent x y X (filtered tag ys xs) := by
  have e := a.limit
  have f := a.endList
  obtain ⟨y,p,g⟩ := issueRun sc tag s a.positive bound a.header a.floor (by omega) a.walk out (by omega)
  have pos := a.positive
  exact ⟨y,p.mono (runFee (by unfold physical;omega) bound (sizeOfStrip s) a.upper),g⟩

theorem Track.fresh (a : Track t u R K J E ys gs x) (sc : Scalars P) (side : Bool)
    (out : x.index 27=X) (high : E≤X) :
    ∃y,Runs sc u (suffix side) x y (22*physical u.n*physical u.n) ∧
      Sent x y X (gs.map (endpoint side)).reverse := by
  let m := setI x 36 (x.index 18)
  have p : Runs sc u (block [.mov 36 18]) x m 1 := straight sc u x _
  have f : Patch x m X X := ⟨fun _ k _=>set_ne _ _ (by unfold Form.fixed at k;omega),rfl,rfl,rfl⟩
  have e := a.eq
  have lo := a.lo
  have e' : E=J+7*gs.reverse.length := by rw [List.length_reverse];exact e
  obtain ⟨y,q,z⟩ := gatesRun sc u side ((set_eq _ _ _).trans a.finish) a.start lo e'
    (a.cards.keep f (by omega) high) out high
  rw [List.length_reverse] at q
  rw [List.map_reverse] at z
  have h := a.few
  have pos : 0<physical u.n := by have := a.positive;unfold physical;omega
  have ll := Nat.le_mul_of_pos_right (physical u.n) pos
  exact ⟨y,(p.seq q).mono (by rw [Nat.mul_assoc];omega),Sent.prefix f z⟩

#print axioms Track.fresh
#print axioms Track.old

end Axis
end Trim
end PortGauge
