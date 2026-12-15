import BoardReserveJourney
/-!
# True rates in every reserve

We do not postulate equality on all hidden labels. In particular, the
stored role of a hidden label in a forward block may carry a different
velocity from its ledger. Those labels are never opened by a cap.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar
open ParityProgressWitness (height)
open ParityShieldPort (depth)
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [IntModule P] {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j k d x y r t b : Nat} {c : Cutout}

def TrueRate (a : Desk F P) (mark : Nat → Option Nat) (w : Books P) :=
  ∀ i ∈ a.shelf.axes, ∀ d, mark (a.s.g.block i) = some d → a.s.g.role d ≠ .minus →
    a.s.g.h i = height w.sets w.cs w.p w.q i ∧
      (i ≠ d → a.s.g.role i = reverseRole (a.s.g.role d))

theorem TrueRate.empty (none : ∀ k, mark k=none) : TrueRate a mark w := by
  intro i _ d e; rw [none] at e; contradiction

namespace TrueRate
variable (v : TrueRate a mark w) (n : Network u a mark w)
include v n
open Pulse

theorem ticked (z : Ports a mark w) (δ : Lex P) :
    TrueRate (a.bump δ) mark (w.tick a mark δ) := by
  intro i mi d key role
  change mark (a.s.g.block i) = some d at key
  obtain ⟨eq,rate⟩ := v i mi d key role
  refine ⟨?_,rate⟩
  let out := w.tick a mark δ
  change move (a.s.g.role i) (a.s.g.h i) δ = height out.sets out.cs out.p out.q i
  rw [eq]
  symm
  change w.p i + velocity a mark δ i - depth w.sets out.q w.cs i =
    move (a.s.g.role i) (w.p i-depth w.sets w.q w.cs i) δ
  rw [amount_depth,amount_depth]
  obtain ⟨l,m,mask,changeQ,static⟩ := z.owner n key δ
  have rest : ∀ r∈w.cs,r≠l→w.sets r i=true→out.q r=w.q r :=
    fun _ mr ne on=>static _ mr ne (n.atKey mr on)
  rw [amount_one n.unique m rest changeQ]
  have yes := mask i mi
  by_cases e : i=d
  · subst d
    have no : w.sets l i=false := Bool.eq_false_iff.mpr (fun on=>((yes.mp on).2 rfl))
    rw [shift0 _ (w.p i - _)]
    simp only [velocity,key,no,Bool.false_eq_true,↓reduceIte]
    grind
  have on := yes.mpr ⟨rfl,e⟩
  rw [rate e,reverse0]
  simp only [velocity,key,ite_eq_right e,on,↓reduceIte]
  grind

variable [Field F]
omit n in
theorem scrub (i r : Nat) : TrueRate (a.scrub i r) mark w := v

theorem swing (key : mark (a.s.g.block i)=some i) (r : Nat) :
    TrueRate (a.swing i r) mark w := by
  intro j mj d md role
  change mark (a.s.g.block j) = some d at md
  change (a.s.reorient i).g.role d ≠ .minus at role
  have off : a.s.g.block j ≠ a.s.g.block i := by
    intro eq
    rw [eq,key] at md
    have xx := Option.some.inj md
    subst d
    simp [Book.reorient] at role
  have nd : a.s.g.block d ≠ a.s.g.block i := fun h => off ((n.marks _ _ md).2.1.symm.trans h)
  have gd := Book.Turning.outside (s:=a.s) nd
  obtain ⟨price,rule⟩ := v j mj d md (fun e => role (gd.trans e))
  refine ⟨price,?_⟩
  intro diff
  change (a.s.reorient i).g.role j = reverseRole ((a.s.reorient i).g.role d)
  rw [Book.Turning.outside off,gd,rule diff]

variable [LE P] {sc : Scalars P}

theorem rose (live : a.LiveState sc)
    (rest : a.Sleeping sc mark s.pool) (quiet : a.Quiet s.pool)
    (hit : a.Discovery x y) :
    TrueRate (a.wake (s.pool y) x y) mark w := by
  intro i mi d md role
  change mark (a.s.g.block i) = some d at md
  change (a.s.wake (s.pool y) x y).g.role d ≠ .minus at role
  have loc := (n.marks _ _ md).2.1
  by_cases eq : a.s.g.block i = a.s.g.block y
  · have old := hit.real live
    obtain ⟨ok,_,acts⟩ := rest y old hit.idle
    have tag : mark (a.s.g.block y) = some d := eq ▸ md
    rw [tag] at acts
    have zero := quiet _ old hit.idle d (.inl acts.2)
    refine ⟨(v i mi d md (by rw [zero];decide)).1,?_⟩
    have dk := loc.trans eq
    have chosen : (s.pool y).send y d := by
      apply Classical.byContradiction
      intro nz
      apply role
      simp only [Book.wake,dk,↓reduceIte,ite_eq_right nz]
    have rev : y ≠ (s.pool y).stem := by
      intro e
      have out : d ∉ (s.pool y).ports := acts.2.symm ▸ ok.apart
      rw [Roster.send,ite_eq_left e] at chosen
      exact out chosen
    intro ne
    have diff : i ≠ (s.pool y).stem := fun e => ne (e.trans acts.2.symm)
    change (a.s.wake (s.pool y) x y).g.role i =
      reverseRole ((a.s.wake (s.pool y) x y).g.role d)
    have miss : ¬(s.pool y).send y i := by rw [Roster.send,ite_eq_right rev];exact diff
    simp only [Book.wake,dk,eq,↓reduceIte,ite_eq_left chosen,ite_eq_right miss,reverseRole]
  have keep : (a.s.wake (s.pool y) x y).g.role d = a.s.g.role d := by
    simp [Book.wake,loc,eq]
  have keep' : (a.s.wake (s.pool y) x y).g.role i = a.s.g.role i := by
    simp [Book.wake,eq]
  obtain ⟨fee,rate⟩ := v i mi d md (fun e => role (keep.trans e))
  exact ⟨fee,fun ne => keep'.trans ((rate ne).trans (congrArg reverseRole keep.symm))⟩

#print axioms ticked
#print axioms swing
#print axioms rose
end TrueRate
end PortChart.Exit
