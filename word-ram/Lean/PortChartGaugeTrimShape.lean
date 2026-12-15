import PortChartGaugeTrimRegion

/-! The signed proposal determines every resident cut mask, its tip and its orientation. Both retained cards and replacement cards are read in true order. -/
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

def fronts (x : Ctrl F P) (f : Nat→Gate Nat) : Nat→List Nat→Prop
  | _,[] => True
  | J,k::ks => x.index J=PortTwin.tip (f k) ∧ x.index (J+2)=(!(f k).tipRow).toNat ∧
      fronts x f (J+7) ks

variable {f : Nat→Gate Nat}
theorem headers (c : Polish.list N M A x B (ks.map f)) : fronts x f B ks := by
  induction ks generalizing B with
  | nil => trivial
  | cons k ks ih => exact ⟨c.1.tip,c.1.mode,ih c.2⟩

theorem fronts.keep (a : fronts x f B ks)
    (h : ∀i,B≤i → i<B+7*ks.length → y.index i=x.index i) : fronts y f B ks := by
  induction ks generalizing B with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at h
    exact ⟨(h _ (by omega) (by omega)).trans a.1,(h _ (by omega) (by omega)).trans a.2.1,
      ih a.2.2 (fun _ l r=>h _ (by omega) (by omega))⟩

theorem rawMasks (c : Polish.list N M A x B (ks.map f)) (a : ptrs x N B R ks)
    (e : ∀k∈ks,PortTwin.inside (f k)=fs k) : stripes x N fs B R ks := by
  induction ks generalizing B R with
  | nil => trivial
  | cons k ks ih =>
    refine ⟨a.1,?_,ih c.2 a.2 (fun i m=>e _ (List.mem_cons_of_mem _ m))⟩
    intro i hi
    rw [←a.1,c.1.source i hi,e _ List.mem_cons_self]

variable [Field F] [DecidableEq F]
theorem Resident.cards (a : Resident t u b p₀ x) :
    Polish.list (physical u.n) p₀.M p₀.A x p₀.B b.gates := by
  apply a.prior.append
  have e : b.oldGates.length=b.old.length := by simp [Proposal.oldGates]
  rw [e,←a.place.middle]
  exact Polish.list.twin a.copies

variable [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem Resident.masks (a : Resident t u h.board p₀ x) (ok : h.Contact sc u) :
    stripes x (physical u.n) h.board.zones p₀.B p₀.R (h.board.old++h.board.new) := by
  have c := a.cards
  rw [ok.annotation.gates] at c
  refine rawMasks c a.addr ?_
  intro k mk
  have idx := ok.annotation.indexed (ok.annotation.all.subset mk)
  exact funext fun j=>Bool.eq_iff_iff.mpr ((PortTwin.inside_eq _ _).trans (idx.2.same _))

theorem circle (ok : h.Contact sc u) (mk : k∈h.board.cs) :
    row (reserve h.board) k=(h.board.active k).tipRow := by
  have i := ok.annotation.indexed mk
  have r := (ok.annotation.place i.1).1
  have m : (h.board.active k).row∈(rack h.board).axes :=
    List.mem_append_left _ ((PortChart.Exit.rackRows h.board).symm.subset r)
  change PortChart.Exit.mask h.board k (h.board.active k).row = _
  rw [PortChart.Exit.maskAxis _ _ m]
  apply Bool.eq_iff_iff.mpr
  rw [←i.2.same]
  unfold ParityPeelPass.inside
  rw [(h.board.active k).mr,eq_comm]

theorem top (ok : h.Contact sc u) (mk : k∈h.board.cs) :
    PortTwin.tip (h.board.active k)=tip (reserve h.board) k := by
  rw [PortTwin.tip,←circle ok mk];rfl

theorem booklet (ok : h.Contact sc u) (sub : ks⊆h.board.cs)
    (hd : fronts x h.board.active B ks)
    (bits : stripes x N (fun k=>trim (rack h.board).axes (h.board.zones k)) B R ks)
    (q : charges x h.board.p B ks) (lo : 49≤B) (stamp : B+7*ks.length≤E)
    (left : E≤R) (right : R+N*ks.length≤A) (paid : E≤S) :
    Form.Booklet x N S E A (reserve h.board) B ks := by
  induction ks generalizing B R with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at stamp right
    rw [Nat.mul_succ N] at right
    have mk := sub List.mem_cons_self
    refine ⟨⟨⟨lo,by omega,q.1,by rw [bits.1];omega,?_⟩,
      hd.1.trans (top ok mk),?_,by rw [bits.1];omega,by rw [bits.1];omega⟩,
      ih (fun _ m=>sub (List.mem_cons_of_mem _ m)) hd.2.2 bits.2.2 q.2 (by omega)
        (by omega) (by omega) (by omega)⟩
    · intro i mi;rw [bits.1];exact bits.2.1 i mi
    rw [hd.2.1,rotate,circle ok mk]

#print axioms Resident.masks
#print axioms booklet
end Trim
end PortGauge
