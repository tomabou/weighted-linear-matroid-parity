import PortEpochCleanLoad
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

namespace Clean
open PortRoster (Finger Encoded Shows)
open PortGauge.Reroll (Maps Rebuilt chart)
open PortFreshBank (top)
variable {U₁ U₂ : List Nat}


open PortGauge.Deck (key span)
open PortFreshBank (Space)
open PortGauge.Reroll (dimensions)

open PortGauge.Trim.Yard (under endBox fence)
open PortGauge.Trim.Yard.Files (mirror)
open PortSeat (Locked depot table handle)
variable {ms : Nat→Option Nat} {s₂ : FiveStore.Store F}

open PortEpoch.Later (Live)
open PortChart.Exit.RoundState (countAxes)
open PortChart.Exit.Chronicle (reset launch nd_map)
open PortBill (lines)
open PortFreshPairs (queue)
open PortFreshBank (Loaded Meter)
open PortBufferStart (blank)
open PortWalkPath (Prepared)
open PortChart.Exit.SignedSweep (Flags)
open PortBatchArchive (Banks)
open PortPivot (Bid)
open FiveStore (initial eval)
variable {bid : Bid} {labels₀ : Labels} {v : PortPrefix.Book F P} {label : Nat→Nat} {ev : PortLedger.Record}


open PortClipVacant (Pair)
open StencilClipSpec (fresh)
open PortGauge.Trim.Yard.Ink (Dormant)
variable {g₀ : PortEpoch.Later.Live t sc u v x}

/-- The writer only needs the current front itself, not its historical high-water mark. -/
theorem free (g : PortEpoch.Later.Live t sc u v x)
    (h : g.X.line.desk.meet=some (i,j))
    (d : g.X.line.desk.ancestorAt i≠g.X.line.desk.ancestorAt j) :
    PortTwin.Vacant (eval (initial (matrix g))) (g.current.tag i j).board.newGates := by
  let H:=g.current.tag i j
  have ok:= (g.current.diary.restart g.current.present g.current.roots g.current.folios h d).contact
  have low (l : Nat) (hi : g.X.line.desk.vacant≤l) : l∉g.X.line.desk.shelf.axes :=
    fun m=> Nat.not_lt_of_le hi (Desk.spareGt m)
  rw [FiveStore.initial_exact]
  intro p b
  obtain ⟨k,m,rfl⟩:=List.mem_map.mp b
  obtain ⟨_,_,_,_,a,c⟩:=PortTwin.Masks.fresh ok m
  change Pair (g.X.line.desk.vacant+k) (H.board.active k).row at a
  change Pair (g.X.line.desk.vacant+k) (H.board.active k).col at c
  unfold Pair at a c
  exact ⟨fun _=>away (.inl (low (H.board.active k).col (by omega))),
    fun _=>away (.inr (low (H.board.active k).row (by omega)))⟩

def stripe (n R : Nat) := vault n R+4*(physical n*physical n)

structure Dense (x : Ctrl F P) (n R : Nat) (w : Books P) : Prop where
  raw : ∀k,2*k+1<physical n → k∉w.cs →
    (x.index (stripe n R+2*k),x.index (stripe n R+(2*k+1)))=w.link k
  small : ∀k,2*k+1<physical n → (w.link k).1<physical n ∧ (w.link k).2<physical n

theorem Dense.move (p : Dense x n R w)
    (fix : ∀i,stripe n R≤i→i<stripe n R+physical n→y.index i=x.index i) :
    Dense y n R w := by
  refine ⟨?_,p.small⟩
  intro k hk off
  rw [fix _ (by omega) (by omega),fix _ (by omega) (by omega),p.raw k hk off]

structure Available (t : TensorBlocks.Table) (u : Input F P) (R : Nat)
    (x : Ctrl F P) (w : Books P) : Prop extends Dense x u.n R w where
  pointer : x.index (control t u.n+17)=stripe u.n R

theorem Available.dormant (p : Available t u R x w) (hn : 0<u.n) (n : Nat) :
    Dormant true x w (roof u.n R) (physical u.n) n (control t u.n) := by
  have hi:=PortGauge.Trim.Yard.gap R hn
  have hn₀:64≤physical u.n:=by unfold physical;omega
  have big:=Nat.mul_le_mul_left (physical u.n) hn₀
  have q : PortGauge.Trim.Yard.Ink.originAt true x (control t u.n) (roof u.n R)=stripe u.n R :=
    p.pointer
  refine ⟨?_,?_,?_,fun j e=>p.small j (by omega)⟩
  · rw [q];unfold stripe;omega
  · rw [q];unfold stripe;omega
  intro j e off
  rw [q];exact p.raw _ (by omega) off

theorem transfer (c : Moved t u x y) (q : PortFreshBank.Frame t u y z)
    (plan : Plan t u R x rr a)
    (big : 64≤physical u.n) (han : ∀k∈w.cs,bud w k<physical u.n)
    (hooks : Hooks x u.n R w routes) (loc : Locator x u.n R)
    (board : Board t u R a x) (signed : Signed u.n R x a w)
    (dormant : Available t u R x w) :
    Hooks z u.n R w routes ∧ Locator z u.n R ∧ Board t u R a z ∧
    Signed u.n R z a w ∧ Available t u R z w ∧
    z.index 106=x.index 106 ∧ z.index 107=x.index 107 := by
  have b:=zone plan
  have v:=b.ceiling
  have g:=b.pool
  have e:=b.start
  have l:=b.page
  have k:=b.slots
  have lg:=b.large
  have f:=b.roster
  have fit : 128≤PortFreshBank.base t u:=by unfold PortFreshBank.base;omega
  have sq:=Nat.mul_le_mul_left (physical u.n) big
  rw [Nat.mul_comm (physical u.n) 64] at sq
  have common (i : Nat) (lo : top t u≤i) (hi : i<R+560*physical u.n) : z.index i=x.index i :=
    (q.same i (by omega) (.inr lo)).trans (c.short plan i (by omega) hi)
  have vault₀ (i : Nat) (lo : vault u.n R≤i)
      (hi : i<vault u.n R+16*(physical u.n*physical u.n)) : z.index i=x.index i :=
    (q.same i (by omega) (.inr (by omega))).trans (c.band plan _ lo hi)
  refine ⟨hooks.move han ?_ ?_,loc.transport ?_,board.copy ?_,?_,⟨dormant.toDense.move ?_,?_⟩,
    (q.low _ (by decide) (by omega)).trans c.row,(q.low _ (by decide) (by omega)).trans c.col⟩
  · intro i a₀ b₀; unfold handle at a₀ b₀;exact vault₀ i (by omega) (by omega)
  · intro i a₀ b₀; unfold depot at a₀ b₀;exact vault₀ i (by omega) (by omega)
  · intro i a₀ b₀; unfold table at a₀; unfold handle at b₀; exact vault₀ i (by omega) (by omega)
  · intro i lo hi;unfold PortStrips.base at lo;unfold PortStrips.output at hi
    exact common _ (by omega) (by omega)
  · intro i m;unfold PortDeadlineMerge.key;rw [q.val,c.value];exact signed i m
  · intro i lo hi;unfold stripe at lo hi;exact vault₀ i (by omega) (by omega)
  rw [common _ (by omega) (by omega),dormant.pointer]

#print axioms free
#print axioms transfer
#print axioms Available.dormant
end Clean
end PortEpoch.Physical.Reader

