import PortChartGaugeForgeSweep

/-! Conjugating the donor sweep with two actual swaps restores every old owner word, including previously painted owner+0. Only the new role-address mirror remains public. -/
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

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

variable {past : Nat→Nat}
open PortSignedCap (exclude)

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open ForestLine.Executable (Desk)
open PortSignedCap (Advanced)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
set_option linter.unusedSectionVars false

namespace Forge
open PortArm (Slots)
open PortRoster.Stem (encode)
variable {func : Nat→Nat}

def begin : List Atom := [.mov 30 42,.lit 31 1,.mov 32 43,.mov 33 1,.inc 33]
def inside := block begin ;;ₚ rounds
def middle := (flip ;;ₚ inside) ;;ₚ flip

structure Map (x : Ctrl F P) (T N U B D d : Nat) : Prop where
  range : InputRegs x (offset T N) B D N d
  room : offset T N+4*N≤B
  dim : x.index 1=N
  first : x.index 42=T
  role : x.index 43=U
structure Converted (x y : Ctrl F P) (T N U : Nat) (ms : Nat→Option Nat) : Prop where
  roles : ∀j,j<N→y.index (owner T N j)=role U (ms j)
  keep : ∀j,live j→¬Work T N j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Built (x y : Ctrl F P) (N U B : Nat) (ms : Nat→Option Nat) : Prop where
  roles : ∀j,j<N→y.index (B+j)=role U (ms j)
  keep : ∀j,stable j→j<B ∨ B+N≤j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem insideRun (sc : Scalars P) (u : Input F P)
    (h : Donors T N U func ms) (g : Slots T N x func) (m : Map x T N U B D d)
    (r : ∀j,j<N→x.index (owner T N j)=encode (ms j)) :
    ∃y,Runs sc u inside x y (N*12+6) ∧ Converted x y T N U ms := by
  let z:=after sc x begin
  have s : Runs sc u (block begin) x z 5:=straight sc u x _
  have keep (i : Nat) (e : live i) : z.index i=x.index i:=by
    simp only [z,after,begin,act]
    unfold live at e
    repeat rw [set_ne _ _ (by omega)]
  have hi:=h.low
  have p : Slots T N z func:=by
    refine ⟨g.bounded,?_,?_⟩
    · intro j l;rw [keep _ (by unfold live slot;omega),g.addr _ l]
    intro j l;rw [keep _ (by unfold live slot;omega),g.name _ l]
  obtain ⟨y,b,q⟩:=sweepRun sc u h p
    (by simpa [z,begin,after,act,setI,put] using m.first)
    (by rfl) (by simpa [z,begin,after,act,setI,put] using m.role)
    (by simp [z,begin,after,act,setI,put,m.dim])
    (fun _ l=>(keep _ (by unfold live owner;omega)).trans (r _ l))
  exact ⟨y,(s.seq b).mono (by omega),fun j l=>(q.nowAt j l).trans (final h.bounded U l),
    fun j l e=>(q.keep j l e).trans (keep _ l),q.field,q.val,q.res⟩

theorem middleRun (sc : Scalars P) (u : Input F P)
    (h : Donors T N U func ms) (g : Slots T N x func) (m : Map x T N U B D d)
    (r : ∀j,j<N→x.index (B+j)=encode (ms j)) :
    ∃y,Runs sc u middle x y (34*N+18) ∧ Built x y N U B ms := by
  have lo:=h.low
  have hi:=m.room
  unfold offset at hi
  obtain ⟨v,b,l⟩:=flipRun sc u m.range (by unfold offset;omega) m.room
  have cold₁ (j : Nat) (s : stable j) (p : j<offset T N) :=
    l.rest j s (by unfold active offset;unfold offset at p;omega)
  have slots : Slots T N v func:=
    ⟨g.bounded,fun j k=>(cold₁ _ (by unfold stable slot;omega)
      (by unfold slot offset;omega)).trans (g.addr j k),
    fun j k=>(cold₁ _ (by unfold stable slot;omega)
      (by unfold slot offset;omega)).trans (g.name j k)⟩
  have map : Map v T N U B D d :=
    ⟨m.range.move (fun _ a b=>cold₁ _ (by unfold stable;omega) (by unfold offset;omega)),
      m.room,(cold₁ _ (by unfold stable;decide) (by unfold offset;omega)).trans m.dim,
      (cold₁ _ (by unfold stable;decide) (by unfold offset;omega)).trans m.first,
      (cold₁ _ (by unfold stable;decide) (by unfold offset;omega)).trans m.role⟩
  obtain ⟨z,j,q⟩:=insideRun sc u h slots map (fun i k=>(l.first i k).trans (r i k))
  have held : InputRegs z (offset T N) B D N d :=
    map.range.move (fun _ a b=>q.keep _ (by unfold live;omega) (by unfold Work owner;omega))
  obtain ⟨y,k,e⟩:=flipRun sc u held (by unfold offset;omega) m.room
  refine ⟨y,((b.seq j).seq k).mono (by omega),
    fun i f=>(e.second i f).trans (q.roles i f),?_,
    e.field.trans (q.field.trans l.field),e.val.trans (q.val.trans l.val),
    e.res.trans (q.res.trans l.res)⟩
  intro i a p
  by_cases t : active (offset T N) B N i
  · rcases t with ⟨i,w,rfl⟩|h₁
    · rw [e.first _ w,q.keep _ (by unfold live;omega)
        (by unfold Work owner;omega),l.second _ w]
    omega
  rw [e.rest _ a t,q.keep _ a (by exact fun q=>t (.inl q)),l.rest _ a t]

#print axioms insideRun
#print axioms middleRun
end Forge

end Repair

end Files
end Yard
end Trim
end PortGauge
