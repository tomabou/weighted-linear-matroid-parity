import PortPackCross
import PortChartGaugeRecordShape
import PortChartBoundaryIgnition
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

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
set_option linter.unusedSectionVars false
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

open PortReplayAt (Installed invoke)
open PortDispatchLedger (body)
open PortController (step)
open PortRosterPath (Linked)
open PortTwin.Masks (Feed boundary cutIn)
open PortCopyWalk (make finalBook Complete)
open PortTrace (Schedule)
open PortWalkPath (Prepared)
open PortBill (lines)
open BoardCalendar (Log)
variable {ret reject root : Nat} {front back pre more : Program}
    {q₀ : Log F P} {pool : List Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


open Reroll (orderBound)
open PortScanArena (Arena)
open PortCopyWalk (Done)
open PortTwin.Masks (Crossing)
variable {storage : Nat→Nat→List Nat}

def Recording (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P) (u : Input F P)
    (h : Harvest F P) (p₀ : Region) (routes : Nat→List Nat) (c₀ deg : Nat) : Prop :=
  ∀ x s, Resident a.tab u h.board p₀ x → Live a.tab u s x →
    (∀i∈(rack h.board).axes,i<physical u.n) → (rack h.board).axes.length≤physical u.n →
    eval s=h.board.table → Shadow x p₀ h → x.index (control a.tab u.n+17)=p₀.A →
    p₀.A+physical u.n≤x.index (header a.tab+1) → control a.tab u.n+18≤p₀.T →
    Recorded a sc u h p₀ x s routes c₀ deg

def replayRecorded (a : Recipe .rect (2*l) (4*l+1)) := normalize a ;;ₚ record a
def allowance (n : Nat) := 200*physical n*physical n

theorem logfile (f : Yard.Fenced t u R h.board p₀) (legal : u.Legal)
    (b : Anchor t u p₀ x y) (ar : Arena t u R x) (log : x.index (control t u.n+17)=p₀.A) :
    y.index (control t u.n+17)=p₀.A ∧ p₀.A+physical u.n≤y.index (header t+1) ∧
      control t u.n+18≤p₀.T := by
  have k:=(orderBound legal t).2.2
  have pos : 0<physical u.n:=Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le legal.1 legal.2.1)
  have lo:=f.low;have fixed:=f.fixed
  exact ⟨(b.keep _ (by omega) (by omega)).trans log,
    Nat.le_trans f.upper (b.arena f ar).safe,by omega⟩

theorem recordedResume (a : Recipe .rect (2*l) (4*l+1)) (c₀ : Nat) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (routes : Nat→List Nat)
    (q : Done a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (shadow : Shadow y p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R y)
    (log : y.index (control a.tab u.n+17)=p₀.A) (recording : Recording a sc u h p₀ routes c₀ deg) :
    ∃ z s₂ j k,Runs sc u (replayRecorded a) y z
      (resumeFee a u.n (count u) c₀ deg h.board.old.length h.board.new.length j k+allowance u.n) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) p₀.M p₀.A z s₂ p₀.E [] ∧
      Last a.tab u h p₀ z ∧ Banks a.tab u d₀ (initialLabels u h.board.B') z ∧ z.result=y.result ∧
      (∀i,p₀.E≤i → i<p₀.R → z.index i=y.index i) ∧
      (j+k)*width u.n+FiveStore.width s₂≤2*h.board.old.length+5*h.board.new.length ∧
      2*(h.board.old++h.board.new).length≤physical u.n ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h z ∧ Logged h p₀.A z ∧ Anchor a.tab u p₀ y z := by
  obtain ⟨w,r,p',bank,live,val,res,keep,one⟩ := retainedAnchor legal ok q p
  obtain ⟨m,s₁,j,g,e,cost,f,live'⟩ := Polish.cleanRun a ok (p'.bundle legal) live (FiveStore.initial_exact _)
  have low := p.place.lowerZone legal
  have ord := p.place.order
  have step := p.place.mask
  have zero : FiveStore.width (FiveStore.initial (Polish.freshMatrix h))=0 := rfl
  rw [zero,Nat.zero_add] at cost
  have bb := f.banks bank (by omega) (by omega) (by omega)
  have shadow' : Shadow m p₀ h := by
    intro i mi
    rw [Cache.raw,Deck.value,f.value,val]
    exact shadow _ mi
  obtain ⟨bound,size⟩ := boundsOn ok q
  have stage : Shield a.tab u p₀ w m :=
    ⟨f.alloc,fun _ l r k=>f.keep _ l (by omega) k,f.result⟩
  have two := one.thenStep (stage.anchor p.place legal)
  obtain ⟨ptr,room,gap⟩:=logfile region legal two ar log
  obtain ⟨z,s₂,k,o,scene,last,shield,above,edits,many,layer,logged⟩ :=
    recording _ _ (p'.peeled legal f) live' bound size e shadow' ptr room gap
  refine ⟨z,s₂,j,k,((r.seq g).seq o).mono (by unfold resumeFee normalFee allowance;omega),scene,last,shield.banks p.place legal bb,
    shield.result.trans (f.result.trans res),?_,?_,many,layer,logged,two.thenStep (shield.anchor p.place legal)⟩
  · intro i l h
    exact (above _ l h).trans ((f.keep _ (by omega) (by omega) (by omega)).trans (keep _ l h))
  rw [Nat.add_mul]
  omega

theorem closeRecorded (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (routes : Nat→List Nat)
    (q : Complete a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h p₀.A p₀.J s₂ j xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (linked : Backup.Linked (physical u.n) p₀ y h.board)
    (room : Backup.room (physical u.n) p₀ (h.board.old++h.board.new).length)
    (shadow : Shadow y p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R y)
    (log : y.index (control a.tab u.n+17)=p₀.A) (recording : Recording a sc u h p₀ routes c₀ deg) :
    y.pc=resume ∧ ∃ z s₃, Runs sc u (replayRecorded a) y z (passFee a u.n c₀ deg+allowance u.n) ∧
      Closed a.tab u d₀ h p₀ routes z s₃ ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h z ∧ Logged h p₀.A z ∧ Anchor a.tab u p₀ y z := by
  obtain ⟨x₁,x₂,L,_,_,done,_⟩:=q.core
  obtain ⟨z,s₃,i,k,r,scene,last,b,empty,keep,edits,few,layer,logged,b₁⟩:=
    recordedResume a c₀ deg legal ok routes done p shadow region ar log recording
  refine ⟨done.returned.pc,z,s₃,r.mono ?_,⟨scene,last,linked.move ?_,b,
    empty.trans done.returned.current.empty,few⟩,layer,logged,b₁⟩
  · have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
    have f := few
    rw [List.length_append] at f
    refine Nat.add_le_add (paid a hn hc _ _ _ _ _ _ ?_ f (by omega)) (Nat.le_refl _)
    have m := legal.2.1
    unfold count physical Input.n at *
    omega
  intro i lo hi
  have l := p.place.axes
  unfold Backup.base at lo hi
  unfold Backup.room at room
  exact keep _ (by omega) (by omega)

#print axioms logfile
#print axioms recordedResume
#print axioms closeRecorded
end Trim
end PortGauge
