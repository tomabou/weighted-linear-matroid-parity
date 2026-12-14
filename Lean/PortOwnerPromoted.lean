import PortOwnerTrimPromote
import PortOwnerHanded
import PortDeepReset
import PortShadowCircuit

namespace PortOwnerView.Arm
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit (Books Network)
open PortChart.Exit.Reopen (bud tip)
open PortChart.Exit.Station (forgetKey)
open PortGauge.Trim.Yard (vault roof)
open PortGauge.Trim.Yard.Files (Home priceAt rootCell zeroCell tail)
open PortGauge.Trim.Yard.Files.Repair (Registry Ready spare)
open PortFreshBank (Stored top)
open PortSeat (Locator Locked table handle depot)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortEpoch.Physical.Door (locker)
open BoardWalk (Legs)
open PortShadow (Signed)
open PortDeep (Exact)
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {t : Table} {sc : Scalars P} {u : Input F P} {R S r γ p k : Nat}
  {x y z : Ctrl F P} {s : FiveStore.Store F} {rr : PortRoster.Roster}
  {w : Books P} {a d : Desk F P} {ms ds : Nat→Option Nat}
  {f past : Nat→Nat} {routes : Nat→List Nat} {stock : List Nat} {xs : Legs}

structure Promoted (t : Table) (u : Input F P) (R S r γ p k : Nat) (xs : Legs)
    (stock : List Nat) (rr : PortRoster.Roster) (st : FiveStore.Store F) (y : Ctrl F P)
    (w : Books P) (f past : Nat→Nat) (routes : Nat→List Nat)
    (a d : Desk F P) (ms ds : Nat→Option Nat) : Prop where
  ready : Ready t u R y st rr (forgetKey w k) d ds f past
  post : Stated y S r γ (tip w k) p xs
  stored : Stored t u y stock
  loc : Locator y u.n R
  locked : Locked y u.n R (forgetKey w k) routes
  cached : Cached y (physical u.n) R (vault u.n R) (forgetKey w k)
  view : AwakeView a d ms ds
  deep : Exact u.n R y a (forgetKey w k)
  signed : Signed u.n R y d (forgetKey w k)

theorem Handed.promoteFramed (sc : Scalars P)
    (h : Handed t u R S r γ p k xs stock rr s x y w f past routes a d ms ds)
    (mk : k∈w.cs) (nw : Network u d ds (forgetKey w k))
    (start : vault u.n R+8*(physical u.n*physical u.n)≤S)
    (loc : Locator y u.n R) (buds : ∀k'∈(forgetKey w k).cs,bud w k'<physical u.n)
    (deep : Exact u.n R y a (forgetKey w k)) (signed : Signed u.n R y d (forgetKey w k)) :
    ∃ z,Runs sc u (settleCuts t) y z (settleCutsFee u.n) ∧
      Promoted t u R S r γ p k xs stock rr s z w f past routes a d ms ds ∧ Trimmed y z u.n R := by
  let old : TrimCarrier t u R y s rr w d ds f past := ⟨h.plan,h.buffer,h.tagged,h.reg,h.data⟩
  obtain ⟨z,run,ready,frame⟩:=old.settle sc mk h.ticket nw
  have hi:=ready.bank.space.upper
  have lo:=ready.bank.space.nonzero
  have above:=ready.plan.arena.above
  have before:=PortFreshBank.before t u
  have far := Nat.mul_le_mul_left (physical u.n) lo
  rw [Nat.mul_comm (physical u.n) 64] at far
  have high (i : Nat) (b : tail (vault u.n R) (physical u.n) ≤ i) : z.index i=y.index i := by
    unfold tail at b
    exact frame.indices i (by unfold PortGauge.Trim.Yard.Files.Repair.spare rootCell tail;omega) (by unfold locker;omega)
  have mid (i : Nat) (b : vault u.n R+12*physical u.n≤i)
      (j : i<vault u.n R+14*physical u.n) : z.index i=y.index i :=
    frame.indices i (by unfold PortGauge.Trim.Yard.Files.Repair.spare rootCell;omega) (by unfold locker;omega)
  have stay (i : Nat) (b : 49≤i) (j : i<rootCell R (physical u.n)) :
      z.index i=y.index i :=
    frame.indices i (by unfold PortGauge.Trim.Yard.Files.Repair.spare rootCell at *;omega) (by unfold rootCell locker at *;omega)
  have post : Stated z S r γ (tip w k) p xs :=
    ⟨(frame.registers _ (by decide)).trans h.post.left,
      (frame.registers _ (by decide)).trans h.post.right,
      (frame.registers _ (by decide)).trans h.post.stem,
      (frame.registers _ (by decide)).trans h.post.gate,
      (frame.registers _ (by decide)).trans h.post.tip,
      (frame.registers _ (by decide)).trans h.post.mate,
      h.post.source.copy (fun i l _=>high i (by unfold tail;omega))⟩
  refine ⟨z,run,⟨ready,post,h.stored.keep (fun i l j=>stay i (by omega) (by unfold rootCell;omega)),
    loc.transport (fun i l j=>mid i (by unfold table at l;omega) (by unfold handle at j;omega)),
    ?_,?_,h.view,?_,?_⟩,frame⟩
  · apply h.locked.transfer
    · intro i mi
      exact buds i mi
    · intro i l j
      unfold handle at l j
      exact mid _ (by omega) (by omega)
    intro i l _
    exact high _ (by unfold depot tail at *;omega)
  · apply h.cached.keep (by omega) ready.bank.link
    rintro i (rfl|rfl|⟨low,_⟩)
    · exact frame.indices _ (by unfold index PortGauge.Trim.Yard.Files.Repair.spare rootCell;omega)
        (by unfold index locker;omega)
    · exact frame.indices _ (by unfold index PortGauge.Trim.Yard.Files.Repair.spare rootCell;omega)
        (by unfold index locker;omega)
    exact high _ (by unfold tail;omega)
  · intro i mi
    have old:=deep i mi
    simp only [PortDeep.base,PortDeadlineMerge.key,PortLaunch.Records.ptr] at old ⊢
    rw [frame.values _ (by omega),frame.values _ (by omega)]
    exact old
  · exact PortShadow.SignedAt.transport (u:=u) signed ready.plan.bound (fun i _ h=>frame.values _ (.inl (by omega)))

theorem Handed.promote (sc : Scalars P)
    (h : Handed t u R S r γ p k xs stock rr s x y w f past routes a d ms ds)
    (mk : k∈w.cs) (nw : Network u d ds (forgetKey w k))
    (start : vault u.n R+8*(physical u.n*physical u.n)≤S)
    (loc : Locator y u.n R) (buds : ∀k'∈(forgetKey w k).cs,bud w k'<physical u.n)
    (deep : Exact u.n R y a (forgetKey w k)) (signed : Signed u.n R y d (forgetKey w k)) :
    ∃ z,Runs sc u (settleCuts t) y z (settleCutsFee u.n) ∧
      Promoted t u R S r γ p k xs stock rr s z w f past routes a d ms ds := by
  obtain ⟨z,go,done,_⟩ := h.promoteFramed sc mk nw start loc buds deep signed
  exact ⟨z,go,done⟩

#print axioms Handed.promoteFramed
#print axioms Handed.promote
end PortOwnerView.Arm
