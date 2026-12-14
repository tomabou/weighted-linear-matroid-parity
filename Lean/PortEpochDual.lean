import PortEpochReentry
import PortEpochCross
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The un-compacted split for the epoch policy. Here the next physical checkpoint
is exactly the raw reserved dual, before any relabelling of active dummy words. -/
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
open PortCopyWalk (make finalBook EpochComplete)
open PortTrace (Schedule)
open PortWalkPath (Prepared)
open PortBill (lines)
open BoardCalendar (Log)
variable {ret reject root : Nat} {front back pre more : Program}
    {q₀ : Log F P} {pool : List Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


open PortScanArena (Arena)
open PortTwin.Masks (Crossing)
variable {storage : Nat→Nat→List Nat} {start₀ : Ctrl F P}



open Reroll (orderBound)
open Polish (freshMatrix)
open PortCopyWalk (EpochDone)
theorem resumeEpoch (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (q : EpochDone a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (shadow : Shadow y p₀ h) :
    ∃ z s₂ j k,Runs sc u (postCmd a) y z
      (resumeFee a u.n (count u) c₀ deg h.board.old.length h.board.new.length j k) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) p₀.M p₀.A z s₂ p₀.E [] ∧
      Last a.tab u h p₀ z ∧ Banks a.tab u d₀ (initialLabels u h.board.B') z ∧ z.result=y.result ∧
      (∀i,p₀.E≤i → i<p₀.R → z.index i=y.index i) ∧
      (j+k)*width u.n+FiveStore.width s₂≤2*h.board.old.length+5*h.board.new.length ∧
      2*(h.board.old++h.board.new).length≤physical u.n ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h z := by
  obtain ⟨w,r,p',bank,live,val,res,keep,_⟩ := retainedEpoch legal ok q p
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
  obtain ⟨bound,size⟩ := boundsEpoch ok q
  obtain ⟨z,s₂,k,o,scene,last,shield,above,edits,many,layer⟩ :=
    gaugeRunScored a hc deg legal ok busy routes (p'.peeled legal f) live' bound size e shadow'
  refine ⟨z,s₂,j,k,(r.seq g).seq o,scene,last,shield.banks p.place legal bb,
    shield.result.trans (f.result.trans res),?_,?_,many,layer⟩
  · intro i l h
    exact (above _ l h).trans ((f.keep _ (by omega) (by omega) (by omega)).trans (keep _ l h))
  rw [Nat.add_mul]
  omega
open PortCopyWalk (EpochComplete after addrAfter)
theorem scoreEpoch (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (q : EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h p₀.A p₀.J s₂ j xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (linked : Backup.Linked (physical u.n) p₀ y h.board)
    (room : Backup.room (physical u.n) p₀ (h.board.old++h.board.new).length)
    (shadow : Shadow y p₀ h) :
    y.pc=resume ∧ ∃ z s₃, Runs sc u (postCmd a) y z (passFee a u.n c₀ deg) ∧
      Closed a.tab u d₀ h p₀ routes z s₃ ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h z := by
  obtain ⟨x₁,x₂,L,_,_,done,_⟩:=q.core
  obtain ⟨z,s₃,i,k,r,scene,last,b,empty,keep,edits,few,layer⟩:=
    resumeEpoch a hc deg legal ok busy routes done p shadow
  refine ⟨done.returned.pc,z,s₃,r.mono ?_,⟨scene,last,linked.move ?_,b,
    empty.trans done.returned.current.empty,few⟩,layer⟩
  · have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
    have f := few
    rw [List.length_append] at f
    refine paid a hn hc _ _ _ _ _ _ ?_ f (by omega)
    have m := legal.2.1
    unfold count physical Input.n at *
    omega
  intro i lo hi
  have l := p.place.axes
  unfold Backup.base at lo hi
  unfold Backup.room at room
  exact keep _ (by omega) (by omega)

theorem closeDualEpoch (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (q : EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h p₀.A p₀.J s₂ j xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (linked : Backup.Linked (physical u.n) p₀ y h.board)
    (room : Backup.room (physical u.n) p₀ (h.board.old++h.board.new).length)
    (shadow : Shadow y p₀ h)
    (sep : p₀.U+2*physical u.n≤p₀.old) (apart : p₀.old+2*physical u.n≤p₀.B) :
    y.pc=resume ∧ ∃ z s₃, Runs sc u (postCmd a ;;ₚ PortShadow.dual a.tab) y z (passFee a u.n c₀ deg + (118*physical u.n+43)) ∧
      PortShadow.Dual a.tab u d₀ h p₀ routes z s₃ := by
  obtain ⟨pc,z,s₃,r,cl,layer⟩:=scoreEpoch a hc deg legal ok busy routes q p linked room shadow
  obtain ⟨z',b,d,_⟩:=PortShadow.dualRun sc legal cl layer sep apart
  exact ⟨pc,z',s₃,r.seq b,d⟩


theorem dualEpoch (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    {e : PortLedger.Record}
    (ap : PortCopyWalk.Aperture u h) (room : PortCopyWalk.Headroom u v h)
    (prior : PortEpoch.Account u.n v)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool e)
    (desk : q₀.desk=h.front.desk)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : DualSite a ret front back reject resume pre more)
    (pc : x.pc=addr (dualEntry a pre resume))
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (feed : Feed a.tab u h p₀ x xs root) (shadow : Shadow x p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) :
    ∃w y s₂ j pairs z s₃ n,
      EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p₀.A p₀.J s₂ j pairs (addr pre) y ∧
      PortShadow.Dual a.tab u d₀ h p₀ routes z s₃ ∧ z.pc=resume ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x z n ∧
      n≤dualSupplement a u.n c₀ deg+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  have dc : PortCopyWalk.minimum a≤c₀ := Nat.le_trans (Nat.le_max_left _ _) hc
  have dp : Device.quota a≤c₀ := Nat.le_trans (Nat.le_max_right _ _) hc
  obtain ⟨w,y,s₂,j,pairs,n,out,ready,linked,e,_,first,pay⟩ :=
    PortTwin.Masks.crossEpoch ok ap room prior input desk legal dc deg link pc free perm feed
  have sh : Shadow y p₀ h := by
    intro i mi
    rw [Cache.raw,Deck.value,e]
    exact shadow i mi
  have sep : p₀.U+2*physical u.n≤p₀.old := by
    have low := region.place.lowerZone legal
    have order := region.low
    have shadow := region.shadow
    have ku := region.place.queue
    have km := region.place.mask
    omega
  obtain ⟨pos,z,s₃,p,done⟩:=closeDualEpoch a dp deg legal ok busy routes out ready linked feed.room sh
    sep region.shadow.2
  obtain ⟨k,time,cost⟩:=invoke link.returning pos p
  refine ⟨w,y,s₂,j,pairs,_,s₃,_,out,dualRelocate done _,rfl,PortController.join first time,?_⟩
  unfold dualSupplement
  omega



#print axioms dualEpoch
end Trim
end PortGauge

