import PortSeatPublishHooks
/-! Bind the new durable stripe pointers after role/roster reentry. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit.Compact (axis cut accounts routed chart Indexed)
open PortController (span)
open PortRefresh (Plan Prices)
open PortShadow (Signed)
open PortChart.Replay (many manyRun)
variable {G : Nat} {way : Bool}
open PortGauge.Trim.Pack (Numbered)
variable {s₀ : FiveStore.Store F} {d₀ : PortPivot.Bid}
structure Seated (t : Table) (u : Input F P) (R : Nat) (p : Region)
    (h : Harvest F P) (routes : Nat→List Nat) (x : Ctrl F P) : Prop where
  plan : Plan t u R x (packed u h routes) (compact u h routes).desk
  tags : Tagged (mark u.n R) (physical u.n) x (compact u h routes).mark
  signed : Signed u.n R x (compact u h routes).desk (goods u h)
  hooks : Hooks x u.n R (goods u h) (routed (span u) h routes)
  pointer : LinkedStripes x (physical u.n) (depot u.n R) p.B (goods u h).cs.length

theorem Returned.low (m : Returned t u R p₀ h routes x y)
    (g : Near u.n R p₀) (j : Nat) (a : j<10∨48<j) (b : j<R)
    (c : j<extent t u ∨ PortFreshBank.base t u≤j) :
    y.index j=x.index j := by
  have e:=g.free
  have k:=g.aliasing
  have l:=g.endStrips
  have i:=g.endScratch
  have d:=g.gap
  unfold depot at d
  exact m.keep _ a (by unfold outside mark PortRole.bank;omega) c (by unfold depot;omega) (by omega)

theorem Returned.pins (m : Returned t u R p₀ h routes x y)
    (g : Near u.n R p₀) (legal : u.Legal) (region : Fenced t u R h.board p₀)
    (inner : x.index 5=width u.n) (ctrl : PortGauge.Trim.Words x (control t u.n) p₀) :
    y.index 5=width u.n ∧ PortGauge.Trim.Words y (control t u.n) p₀ := by
  have a:=g.low
  have l:=controlFloor t u.n
  have q:=region.low
  have e : PortFreshBank.base t u≤control t u.n:=(PortGauge.Reroll.orderBound legal t).2.2
  have k : 5<extent t u:=by unfold extent positions queueBase flags archive;omega
  exact ⟨(m.low g _ (by decide) (by omega) (.inl k)).trans inner,
    PortGauge.Trim.held ctrl (fun i l' k'=>m.low g _ (by omega) (by omega) (by omega))⟩

theorem Returned.bound (m : Returned t u R p₀ h routes x y)
    (r : h.Restart sc u routes) (g : Near u.n R p₀)
    (size : (goods u h).cs.length≤physical u.n)
    (v : Driven true y z (handle u.n R) p₀.B (hookKeys (goods u h))) :
    Seated t u R p₀ h routes z ∧ Keep y z 10 43 (handle u.n R) (handle u.n R+physical u.n) := by
  have pos:=Nat.lt_of_lt_of_le m.plan.space.legal.1 m.plan.space.legal.2
  have va:=(PortChart.Exit.Compact.ready r).force
  have b:=keyBounds va m.plan.bound
  have q:=v.push b
  have d:=g.low
  have gap:=g.hook pos
  have low:=StencilPivotWindow.ceiling t
  have a : PortRefresh.Resident t u R y z:=by
    intro i l;exact q.same i (by omega) (by omega)
  have price : Prices t u z (compact u h routes).desk:=by
    intro i l;rw [PortDeadlineMerge.key,v.val];exact m.plan.prices _ l
  refine ⟨⟨m.plan.relocated a price,?_,?_,
    boundHooks v m.pointer m.faces va m.plan.bound d pos size,?_⟩,q⟩
  · intro i l
    exact (q.same _ (by unfold tagBank mark;omega) (by unfold tagBank mark;omega)).trans (m.tags _ l)
  · intro i l;rw [PortDeadlineMerge.key,v.val];exact m.signed _ l
  intro i l
  exact (q.same _ (by omega) (by omega)).trans (m.pointer i l)

theorem publishHooksRun (m : Returned t u R p₀ h routes x y)
    (r : h.Restart sc u routes) (g : Near u.n R p₀)
    (legal : u.Legal) (region : Fenced t u R h.board p₀)
    (inner : x.index 5=width u.n) (ctrl : PortGauge.Trim.Words x (control t u.n) p₀)
    (small : (h.board.old++h.board.new).length≤physical u.n) :
    ∃z,Runs sc u (register t true) y z (registerFee u.n) ∧
      Seated t u R p₀ h routes z ∧ Keep y z 10 43 (handle u.n R) (handle u.n R+physical u.n) := by
  have a:=m.pins g legal region inner ctrl
  have size : (goods u h).cs.length=(h.board.old++h.board.new).length:=by
    unfold goods accounts;rw [ledgerSize]
  have va : Vault sc u (compact u h routes).desk.shelf (goods u h):=
    (PortChart.Exit.Compact.ready r).force
  have endAt:=region.place.endAt
  have last:=region.place.last
  have keys:=hookKeySize (goods u h)
  have bound:=keyBounds va m.plan.bound
  obtain ⟨z,e,k⟩:=registerRun sc true m.plan.space m.plan.arena m.plan.size a.1 a.2 g
    (xs:=hookKeys (goods u h)) (by simp only [ite_true];omega) (by omega)
    (budNames m.faces) bound
    (fun _=>budNamesClean va (fun _ l=>List.mem_reverse.mp l)
      ((List.reverse_perm _).nodup_iff.mpr va.unique)) (by omega)
  exact ⟨z,e,m.bound r g (by omega) k⟩
#print axioms Returned.low
#print axioms Returned.pins
#print axioms Returned.bound
#print axioms publishHooksRun

end PortSeat
