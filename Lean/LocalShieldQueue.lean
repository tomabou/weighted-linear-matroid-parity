import LocalShieldPay
/-! The first active queue retains a shielded entrance at each completed old gate and installs a genuine tight entrance at each fresh one. -/
namespace LocalShield
open LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {x y : Nat} {w : World}
  {b c : State F P} {f g : Nat → Nat} {B N ks : List Nat} {j k : Nat}
open LocalOne RebuildGateMove RebuildGateBirth RebuildSegment
variable {M : Nat → Nat → F} {i : Nat}
open RebuildDropDual RebuildSelect

def Protected (s : State F P) (rs : List Nat) :=
  ∀ J ∈ s.w.keys, J ∉ rs → ∃ x, Inner s J x

variable [DecidableEq F] [DecidableEq P] [DecidableLE P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P)
  (e : Entrance s rs H d) (u : Wrapped e) (p : (ends s.w.G).Perm (B++N))
  (a : Axis s B N)

include u p a in
theorem persists (m : J ∈ (result e).w.keys) (ne : J ≠ H)
    (par : Uniform (result e).w J H)
    (kid : Passive (result e).w J (key s) (bud (result e).w (key s)))
    (r : Inner (result e) J x) : Inner (finish e sc) J x := by
  have v := resume e sc
  have l : Layer (result e).w H (children (result e).w H) :=
    partition (layer v) (fun _ h t => ⟨_,freshChild e sc,enclosed e u h t⟩)
  have childrenPassive : ∀ k ∈ children (result e).w H,
      Passive (result e).w J k (bud (result e).w k) := by
    intro k h
    rw [uniqueChild e sc u h]
    exact kid
  have t : Inner (afterCharge e sc) J x :=
    survivesPay (s:=result e) l _ m (inert par (tipSlot _ _)) childrenPassive r
  let c : Cmd (result e) rs := .pay H (reflect e).a (reflect e).σ
    v.queued v.positive v.scores.bare (noMinus e sc u) (noCollision e sc u p a)
  have post : Healthy (afterCharge e sc) := (execute sc v.active c).1
  exact survivesDrop (s:=afterCharge e sc) l.root post (emptyParent e sc u p a) m ne par t

include u p a in
theorem installs (real : e.g ∈ ends s.w.G) : Inner (finish e sc) (key s) e.g := by
  have m : key s ∈ (result e).w.keys := List.mem_cons_self
  have k := (layer (resume e sc)).root
  have ne := childNe (layer e.work).root
  exact persists sc e u p a m ne (protect m k ne (.inl (childBelow e))) (ownPassive m)
    (sealNew e p a real)

include u p a in
theorem retains (m : J ∈ s.w.keys) (ne : J ≠ H)
    (one : Lonely s.w J) (r : Inner s J x) : Inner (finish e sc) J x := by
  have mm := inherited e m
  have l := layer (resume e sc)
  have h := (layer e.work).root
  have no := one.leaf H h ne.symm
  have par : Uniform (result e).w J H :=
    protect mm l.root ne ((l.lam _ mm H l.root).imp_right
      (fun o => o.resolve_left (fun c => no ((oldLow e h m).mp c))))
  have k : key s ∈ (result e).w.keys := List.mem_cons_self
  have old : Uniform (result e).w J (key s) :=
    protect mm k (childNe m).symm ((l.lam _ mm _ k).imp_right
      (fun o => o.resolve_left (fun c => no (belowOnly e m c))))
  exact persists sc e u p a mm ne par (inert old (budSlot _ _)) (stillOld e r m old)

theorem each (q : Ready s (H::rs)) (prior : Protected s (H::rs))
    (part : (ends s.w.G).Perm (B++N)) (ax : Axis s B N) :
    Protected (finish (LocalOne.step q) sc) rs := by
  let d := LocalOne.step q
  have w : Wrapped d := wraps (work q) (solo q) _
  intro J m endJ
  obtain ⟨ne,live⟩ := (result d).w.unique.mem_erase_iff.mp (show J ∈ (result d).w.keys.erase H from m)
  rcases List.mem_cons.mp live with rfl|old
  · exact ⟨d.g,installs sc d w part ax (discovered (work q) (solo q)).2.1⟩
  have past : J ∉ H::rs := fun h => endJ ((List.mem_cons.mp h).resolve_left ne)
  obtain ⟨x,r⟩ := prior _ old past
  exact ⟨x,retains sc d w part ax old ne (q.sparse.lonely q.active.occupied old) r⟩

variable {T : Type} {A : T → Nat → F} {rows : List T} {K : Nat → Nat → F}

theorem all (q : Ready s rs) (rep : BT1 s A rows B N K) (ax : Axis s B N)
    (prior : Protected s rs) : Protected (drain sc rs q rep ax).chart [] := by
  induction rs generalizing s K with
  | nil => rw [drain]; exact prior
  | cons H rs ih =>
    rw [drain]
    have n := LocalOne.next sc q rep ax
    exact ih n.1 n.2.1 n.2.2.1 (each sc q prior rep.1 ax)

#print axioms persists
#print axioms installs
#print axioms retains
#print axioms each
#print axioms all

end LocalShield
