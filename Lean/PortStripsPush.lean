import PortStripsLodge
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}

def headAt (n R k : Nat) := base n R+2*k

theorem push (h : Strip t u R k xs x) (pos : 0<u.n) (lo : 128≤R) (cap : k<4)
    (right : x.index (headAt u.n R k+1)=slab u.n R (k+1))
    (room : xs.length<physical u.n) (sc : Scalars P)
    (start : Entry x (headAt u.n R k) i (bank u.n R+i) (ptr (queueBase t u) i)) :
    ∃ y,Runs sc u (block lodge) x y 10 ∧ Fence u.n R x y ∧
      Strip t u R k (i::xs) y ∧
      y.index (headAt u.n R k+1)=slab u.n R (k+1) ∧
      (∀ j, j≠44→ j<base u.n R ∨ output u.n R≤j → y.index j=x.index j) ∧
      (∀ k' ys,k'<4→k'≠k→Strip t u R k' ys x→Strip t u R k' ys y) ∧
      (∀ k',k'<4→y.index (headAt u.n R k'+1)=x.index (headAt u.n R k'+1)) := by
  have al := h.size
  rw [headAt] at right
  obtain ⟨beg,fin⟩ := slabBounds (R:=R) pos cap
  let b := x.index (base u.n R+2*k)-3
  have step : slab u.n R (k+1)=slab u.n R k+3*physical u.n := by
    rw [slab,slab,Nat.mul_add,Nat.mul_one];omega
  have b₀ : slab u.n R k≤b := by unfold b;omega
  have old : x.index (base u.n R+2*k)=b+3 := by unfold b;omega
  have low : 96<base u.n R := by unfold base;omega
  unfold headAt at start
  obtain ⟨y,r,w⟩ := lodgeRun sc u start old (by omega) (by omega)
  have outside : ∀ j, j≠44→ j<base u.n R ∨ output u.n R≤j → y.index j=x.index j := by
    intro j ne big
    exact w.keep _ ne (by omega) (by omega)
  have last : ∀ k',k'<4→y.index (headAt u.n R k'+1)=x.index (headAt u.n R k'+1) := by
    intro k' bound
    unfold headAt
    exact w.keep _ (by omega) (by omega) (by omega)
  have side := (last k cap).trans right
  refine ⟨y,r,⟨fun j n m=>outside _ (by omega) (by unfold stop at m;unfold output;omega),
    w.val,fun _ _=>congrFun w.field _,w.res⟩,⟨?_,Nat.le_of_eq side,?_,?_⟩,
    side,outside,?_,last⟩
  · exact w.written.symm ▸ b₀
  · rw [w.written,List.length_cons];change y.index (headAt u.n R k+1)=_
    rw [side];omega
  · rw [w.written,stream,List.flatMap_cons]
    apply Block.join w.block
    change Block y.index (b+3) (stream t u R xs)
    rw [←old]
    exact h.block.copy (fun j m _=>w.keep _ (by omega) (by omega) (by omega))
  intro k' ys cap' ne g
  have a := w.keep (base u.n R+2*k') (by omega) (by omega) (by omega)
  have a' := last k' cap'
  unfold headAt at a'
  refine ⟨a.symm ▸ g.low,a'.symm ▸ g.high,by rw [a,a',g.size],?_⟩
  rw [a]
  apply g.block.copy
  rw [len]
  intro j m n
  have gl := g.low
  have gh := g.high
  have gs := g.size
  obtain ⟨l,r⟩ := slabBounds (R:=R) pos cap'
  refine w.keep j (by omega) (by omega) ?_
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have le : slab u.n R (k'+1)≤slab u.n R k :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _
    omega
  have le : slab u.n R (k+1)≤slab u.n R k' :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ gt) _
  omega

#print axioms push
end PortStrips
