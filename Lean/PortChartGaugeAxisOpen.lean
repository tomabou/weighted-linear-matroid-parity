import PortChartGaugeAxisEmit

/-! Load the ordered stream header from Z+16, raw-walk bounds from the actual transfer registers, and post output bases from the retained ABI. Only the volatile working set changes. -/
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

open Reroll (seek seekRun takeWord takeWordRun controlFloor)
open Backup (Frame)

def kickoff (t : Table) :=
  seek t ;;ₚ takeWord 0 21 ;;ₚ takeWord 1 18 ;;ₚ takeWord 6 27 ;;ₚ takeWord 5 14 ;;ₚ
  takeWord 4 12 ;;ₚ block [.mov 15 14] ;;ₚ hop 15 22 1
def kickFee (n m : Nat) := Reroll.seekFee n+(1+(2+(7+(6+(5+(1+(m*4+2)))))))

def portion (i j k : Nat) (side : Bool) :=
  issue i false ;;ₚ issue j true ;;ₚ suffix side ;;ₚ issue k false

def program := portion 0 2 1 true ;;ₚ portion 2 0 3 false
def cmd (t : Table) := kickoff t ;;ₚ program
def fee (n : Nat) := 600*physical n*physical n

structure Loaded (x : Ctrl F P) (K m J E X R : Nat) : Prop where
  first : x.index 14=K
  last : x.index 15=K+m
  stop : x.index 21=J
  endP : x.index 18=E
  output : x.index 27=X
  header : x.index 12=R

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem kickoffRun (sc : Scalars P) (t : Table) (u : Input F P)
    (dim : x.index 1=physical u.n) (p : Words x (control t u.n) p₀)
    (given : x.index (control t u.n+16)=R) :
    ∃y,Runs sc u (kickoff t) x y (kickFee u.n (x.index 22)) ∧ Frame x y p₀.X p₀.X ∧
      Loaded y p₀.U (x.index 22) p₀.J p₀.E p₀.X R := by
  obtain ⟨m,g,v,c,keep⟩ := seekRun sc t u dim
  have lo := controlFloor t u.n
  have im : Words m (control t u.n) p₀ := held p (y:=m) (fun _ l _=>v.same _ (by omega))
  obtain ⟨v₀,r₀,g₀,c₀,a₀,d₀,h₀⟩ := unitRun sc u 21 0 0 (by decide) c lo im im.start
  obtain ⟨v₁,r₁,g₁,c₁,a₁,d₁,h₁⟩ := unitRun sc u 18 0 1 (by decide) c₀ lo a₀ a₀.stop
  obtain ⟨v₂,r₂,g₂,c₂,a₂,d₂,h₂⟩ := unitRun sc u 27 1 6 (by decide) c₁ lo a₁ a₁.labels
  obtain ⟨v₃,r₃,g₃,c₃,_,d₃,h₃⟩ := unitRun sc u 14 7 5 (by decide) c₂ lo a₂ a₂.queue
  have cc : v₃.index 35=control t u.n+12 := c₃
  obtain ⟨v₄,r₄,g₄,_,d₄,h₄⟩ := takeWordRun sc u 12 4 (by decide) cc (by omega)
  have a := Same.link v (g₀.link (g₁.link (g₂.link (g₃.link g₄))))
  have read : v₄.index 12=R := d₄.trans ((g₄.same (control t u.n+16) (by omega)).symm.trans
    ((a.same _ (by omega)).trans given))
  have eq (i : Nat) (h : Backup.fixed i) : v₄.index i=x.index i := by
    unfold Backup.fixed at h
    rw [h₄ _ (by omega) (by omega),h₃ _ (by omega) (by omega),h₂ _ (by omega) (by omega),
      h₁ _ (by omega) (by omega),h₀ _ (by omega) (by omega),keep _ (by omega) (by omega)]
  let z := setI v₄ 15 (v₄.index 14)
  let y := jumped z 15 1 (z.index 22)
  have motion : Runs sc u (block [.mov 15 14]) v₄ z 1 := straight sc u v₄ _
  have size : z.index 22=x.index 22 := eq _ (by unfold Backup.fixed;decide)
  have reach : Runs sc u (hop 15 22 1) z y (x.index 22*4+2) := by
    have q := hopRun sc u z 15 22 1 (by decide) (by decide) (by decide)
    change Runs sc u _ _ y _ at q
    rw [size] at q;exact q
  have safe (i : Nat) (i₁ : i≠11) (i₂ : i≠15) : y.index i=v₄.index i := by
    unfold y jumped z;rw [set_ne _ _ i₁,set_ne _ _ i₂,set_ne _ _ i₂]
  have first : v₄.index 14=p₀.U := (h₄ _ (by decide) (by decide)).trans d₃
  refine ⟨y,g.seq (r₀.seq (r₁.seq (r₂.seq (r₃.seq (r₄.seq (motion.seq reach)))))),
    ⟨?_,a.field,a.val,a.res⟩,⟨(safe _ (by decide) (by decide)).trans first,?_,?_,?_,?_,
      (safe _ (by decide) (by decide)).trans read⟩⟩
  · intro i h _
    have w := h;unfold Backup.fixed at w
    exact (safe _ (by omega) (by omega)).trans (eq _ h)
  · unfold y jumped;rw [set_ne _ _ (by decide),set_eq,size]
    have src : z.index 15=p₀.U := first
    rw [src];omega
  · rw [safe _ (by decide) (by decide),h₄ _ (by decide) (by decide),h₃ _ (by decide) (by decide),
      h₂ _ (by decide) (by decide),h₁ _ (by decide) (by decide),d₀]
  · rw [safe _ (by decide) (by decide),h₄ _ (by decide) (by decide),h₃ _ (by decide) (by decide),
      h₂ _ (by decide) (by decide),d₁]
  rw [safe _ (by decide) (by decide),h₄ _ (by decide) (by decide),h₃ _ (by decide) (by decide),d₂]

#print axioms kickoffRun

end Axis
end Trim
end PortGauge
