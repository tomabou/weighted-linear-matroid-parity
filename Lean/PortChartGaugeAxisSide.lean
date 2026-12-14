import PortChartGaugeAxisTrack

/-! Emit one new side, then both sides, in the exact Shelf.B ++ Shelf.D ++ Shelf.N ++ Shelf.E order (not merely a permutation). -/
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

open ParityBare (swap take stay)
def line (ys rs cs ds : List Nat) (gs : List (Gate Nat)) (side : Bool) :=
  swap rs cs ys ++ ((gs.map (endpoint side)).reverse ++ stay ds ys)

theorem line.shape (ys rs cs ds : List Nat) (gs : List (Gate Nat)) (side : Bool) :
    line ys rs cs ds gs side=filtered false ys rs ++ (filtered true ys cs ++
      ((gs.map (endpoint side)).reverse ++ filtered false ys ds)) := by
  unfold line swap;rw [List.append_assoc];rfl

theorem line.swap (p : ys.Perm xs) (rs cs ds : List Nat) (gs : List (Gate Nat)) (side : Bool) :
    line ys rs cs ds gs side=line xs rs cs ds gs side := by
  rw [line.shape,line.shape,filtered.swap _ _ p,filtered.swap _ _ p,filtered.swap _ _ p]

def two (ys : List Nat) (a : Desk F P) (gs : List (Gate Nat)) :=
  line ys a.shelf.B a.shelf.N a.shelf.D gs true ++ line ys a.shelf.N a.shelf.B a.shelf.E gs false

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem Track.emitSide (a : Track t u R K J E ys gs x) (sc : Scalars P) (side : Bool)
    (r : Strip t u R i rs x) (c : Strip t u R j cs x) (d : Strip t u R k ds x)
    (ri : i<4) (ci : j<4) (di : k<4) (out : x.index 27=X) (high : E≤X) :
    ∃ y,Runs sc u (portion i j k side) x y (187*physical u.n*physical u.n) ∧
      Sent x y X (line ys rs cs ds gs side) := by
  have e := a.eq;have l := a.lo
  obtain ⟨m,p,f⟩ := a.old sc false r ri out high
  have a₁ := a.keep f.frame high
  have keep := a.preserved f.frame high
  have c₁ := c.copy a.positive ci keep
  have d₁ := d.copy a.positive di keep
  obtain ⟨v,q,g⟩ := a₁.old sc true c₁ ci f.dst (by omega)
  have a₂ := a₁.keep g.frame (by omega)
  have d₂ := d₁.copy a.positive di (a₁.preserved g.frame (by omega))
  obtain ⟨z,b,h⟩ := a₂.fresh sc side g.dst (by omega)
  have a₃ := a₂.keep h.frame (by omega)
  have d₃ := d₂.copy a.positive di (a₂.preserved h.frame (by omega))
  obtain ⟨y,k,l₃⟩ := a₃.old sc false d₃ di h.dst (by omega)
  rw [line.shape]
  exact ⟨y,(p.seq (q.seq (b.seq k))).mono (by simp only [Nat.mul_assoc];omega),
    f.combine (g.combine (h.combine l₃ (by omega)) (by omega)) (by omega)⟩

theorem Track.both (a : Track t u R K J E ys gs x) (sc : Scalars P)
    (board : Board t u R a₁ x) (out : x.index 27=X) (high : E≤X) :
    ∃ y,Runs sc u program x y (374*physical u.n*physical u.n) ∧
      Sent x y X (two ys a₁ gs) := by
  obtain ⟨m,p,f⟩ := a.emitSide sc true board.B board.N board.D (by decide) (by decide) (by decide) out high
  have a₂ := a.keep f.frame high
  have other := board.copy (a.preserved f.frame high)
  obtain ⟨y,q,g⟩ := a₂.emitSide sc false other.N other.B other.E (by decide) (by decide) (by decide)
    f.dst (by omega)
  have e := a.eq;have l := a.lo
  exact ⟨y,(p.seq q).mono (by simp only [Nat.mul_assoc];omega),f.combine g (by omega)⟩

theorem finalFee (n : Nat) (pos : 0<n) (bound : j≤4*physical n) :
    kickFee n j + 374*physical n*physical n ≤ fee n := by
  have hn : 0<physical n := by unfold physical;omega
  have lo := Nat.le_mul_of_pos_right (physical n) hn
  unfold kickFee Reroll.seekFee fee
  simp only [Nat.mul_assoc]
  omega

#print axioms Track.both
#print axioms finalFee

end Axis
end Trim
end PortGauge
