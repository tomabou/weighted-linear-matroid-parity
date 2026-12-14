import PortStripsCache
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open PortChart.Replay (Untouched hop hopRun jumped)
open PeelArray (Block)
open ForestLine.Executable (Desk Shelf)
open PortRefresh (Plan)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t:Table} {u:Input F P} {x y z:Ctrl F P} {sc:Scalars P}
  {r p q i j h l k n N R S T W :Nat} {xs ys zs:List Nat}
  {a b:Desk F P} {rr:PortRoster.Roster}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortFreshBank (Stored)
open PortOrder (Quiet)
variable {r₁:PortRoster.Roster}
theorem stowedFresh (sc : Scalars P) (stored : Stored t u x xs)
    (pos : 0<physical u.n) (high : 128≤R) (wide : 128≤header t)
    {w : Ctrl F P} (m : Quiet x w) (l : w.index 10=PortFreshBank.base t u)
    (whereAt : w.index 36=scratch u.n R) :
    ∃ y, Runs sc u (block [.get 62 10,.get 62 62,.save 36 62]) w y 3 ∧
      Fence u.n R x y ∧ Preserved u.n R x y ∧ (∀ i,22≤i→i≤35→y.index i=x.index i) ∧ (∀ k ys, xs=k::ys → y.index (scratch u.n R)=2*k) := by
  let v := w.index (w.index 10)
  let z := setI (setI w 62 v) 62 ((setI w 62 v).index v)
  have r : Quiet x z := (m.set v (i:=62) (by decide)).set _ (i:=62) (by decide)
  let y := setI z (z.index 36) (z.index 62)
  have eq : z.index 36=scratch u.n R := whereAt
  refine ⟨y,straight sc u w [.get 62 10,.get 62 62,.save 36 62],
    ⟨?_,r.val,r.field,r.res⟩,?_,?_,?_⟩
  · intro i a b
    have ne : i≠z.index 36 := by rw [eq];unfold base stop at b;unfold scratch;omega
    exact (set_ne z _ ne).trans (r.keep i (by omega))
  · intro i a b
    unfold base at a
    unfold output at b
    have ne : i≠z.index 36 := by rw [eq];unfold scratch;omega
    exact (set_ne z _ ne).trans (r.keep i (by omega))
  · intro i lo hi
    have ne : i≠z.index 36 := by rw [eq];unfold scratch;omega
    exact (set_ne z _ ne).trans (r.keep i (by omega))
  intro k ys ed
  subst xs
  have hi := PortFreshBank.before t u
  have ptr := stored.low
  have raw := stored.entries 0 k rfl
  rw [Nat.add_zero] at raw
  have fix : v=x.index (PortFreshBank.base t u) := by
    unfold v
    rw [l,m.keep (PortFreshBank.base t u) (by omega)]
  unfold y
  rw [eq,set_eq]
  change (setI w 62 v).index v=_
  rw [fix,set_ne _ _ (show x.index (PortFreshBank.base t u)≠62 by omega),
    m.keep (x.index (PortFreshBank.base t u)) (by omega),raw]

theorem stashFresh (sc : Scalars P) (plan : Plan t u R x r₁ a) (wide : 128≤header t)
    (stored : Stored t u x xs) :
    ∃ y, Runs sc u (stash t) x y (220*physical u.n+67) ∧ Fence u.n R x y ∧
      Preserved u.n R x y ∧ (∀ i,22≤i→i≤35→y.index i=x.index i) ∧ (∀ k ys, xs=k::ys → y.index (scratch u.n R)=2*k) := by
  have ge := plan.geo wide
  obtain ⟨v,h,e,q,_,p⟩ := combinedRun sc plan.space wide plan.arena
  have dim := (e.keep 1 (by decide)).trans plan.size
  let w := jumped v 36 55 (v.index 1)
  have d := hopRun sc u v 36 1 55 (by decide) (by decide) (by decide)
  have m : Quiet x w := (e.set _ (i:=36) (by decide)).set _ (i:=11) (by decide)
  have whereAt : w.index 36=scratch u.n R := by
    change v.index 36+v.index 1*55=_
    rw [p,dim,Nat.mul_comm _ 55];rfl
  have l : w.index 10=PortFreshBank.base t u := q
  have pos : 0<physical u.n := by have := plan.space.legal;unfold physical;omega
  obtain ⟨y,k,r,s⟩ := stowedFresh sc stored pos ge.2.2.2 wide m l whereAt
  refine ⟨y,((h.seq d).seq k).mono ?_,r,s⟩
  rw [dim]
  omega


#print axioms stowedFresh
#print axioms stashFresh
end PortStrips
