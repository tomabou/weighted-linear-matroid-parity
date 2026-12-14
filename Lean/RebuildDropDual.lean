import RebuildGraftDual
import RebuildBorder

/-! Retiring a zero-price gate preserves the feasible dual system.
Only the support mask on the *smaller* chart needs to be specified;
the edge and price inequalities on it are derived. -/
namespace RebuildDropDual
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildGraft RebuildGraftDual RebuildBorderShape RebuildBorder

variable {F P : Type} [Field F] [IntModule P] {s b : State F P} {i j k : Nat}

def Supported (s : State F P) := ∀ i j, s.M i j ≠ 0 → i ∈ s.w.panel ∧ j ∈ s.w.panel

variable (a : Border s b k)
include a

theorem separations (i j : Nat) : sep b.w.S b.p.q b.cs i j = sep s.w.S s.p.q s.cs i j := by
  rw [ParityInvariantCuts.permutation a.charged,sep,a.zero,a.cuts]
  have rest : ∀ ts : List Nat, ts ⊆ s.cs →
      sep s.w.S b.p.q ts i j = sep s.w.S s.p.q ts i j := by
    intro ts sub
    induction ts with
    | nil => rfl
    | cons h ts ih =>
      rw [sep,sep,a.oldQ _ (sub List.mem_cons_self),ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
  rw [rest _ (fun _ h => h)]
  split <;> grind

theorem lowerCoherent (c : Coherent b.w b.cs) : Coherent s.w s.cs := by
  have sub : s.cs ⊆ b.cs := fun _ h => a.charged.mem_iff.mpr (List.mem_cons_of_mem _ h)
  constructor
  · intro t ht l hl
    rw [←a.cuts]
    exact c.lam _ (sub ht) _ (sub hl)
  intro t ht l hl ne
  rw [←a.cuts,←a.wires]
  exact c.other _ (embed a.toExt ht) _ (sub hl) ne

theorem raiseCoherent (c : Coherent s.w s.cs)
    (loc : ∀ j ∈ s.cs, Below s.w.S k j ∨ Below s.w.S j k ∨
      ∀ x, s.w.S k x = true → s.w.S j x = false) : Coherent b.w b.cs := by
  constructor
  · intro t ht l hl
    rw [a.cuts]
    rcases List.mem_cons.mp (a.charged.mem_iff.mp ht) with rfl|mt <;>
      rcases List.mem_cons.mp (a.charged.mem_iff.mp hl) with rfl|ml
    · exact .inl (fun _ h => h)
    · exact loc _ ml
    · rcases loc _ mt with low|high|off
      · exact .inr (.inl low)
      · exact .inl high
      · exact .inr (.inr (fun _ h => Bool.eq_false_iff.mpr
          (fun e => Bool.false_ne_true ((off _ e).symm.trans h))))
    exact c.lam _ mt _ ml
  intro t ht l hl ne
  rcases List.mem_cons.mp (a.charged.mem_iff.mp hl) with rfl|ml
  · exact Classical.byContradiction (fun e =>
      ne ((b.w.own _ (member a.toExt) _ ht).mp e))
  rw [a.cuts,a.wires]
  rcases List.mem_cons.mp (a.keys.mem_iff.mp ht) with rfl|mt
  · exact a.apart _ ml
  exact c.other _ mt _ ml ne

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem dropValid (v : Feasible b.w b.cs b.M b.p) (mask : Supported s) :
    Feasible s.w s.cs s.M s.p := by
  have sub : s.cs ⊆ b.cs := fun _ h => a.charged.mem_iff.mpr (List.mem_cons_of_mem _ h)
  have fees : ∀ j ∈ s.cs, 0 ≤ s.p.q j := by
    intro j hj
    rw [←a.oldQ _ hj]
    exact v.nonneg _ (sub hj)
  refine ⟨s.keys,s.nd,mask,fees,?_,?_⟩
  · intro i j nz
    obtain ⟨hi,hj⟩ := mask _ _ nz
    rw [←a.oldA _ hi,←a.oldA _ hj]
    by_cases old : b.M i j ≠ 0
    · rw [←separations a]
      exact v.dual _ _ old
    have diff : schur b.M (R s k) (C s k) i j ≠ b.M i j := by
      rw [a.sch _ hi _ hj]
      exact fun h => old (h ▸ nz)
    obtain ⟨left,right⟩ := changed diff
    have x := v.dual _ _ left
    have y := v.dual _ _ right
    rw [separations a] at x y
    have cm := four (w:=s.w) (r:=R s k) (b:=C s k) (j:=j) i fees
      (fun _ m => .inl (a.apart _ m))
    have p := a.pair
    have z : 0 ≤ sep s.w.S s.p.q s.cs (R s k) (C s k) := by
      have zero : ∀ ts : List Nat, ts ⊆ s.cs → sep s.w.S s.p.q ts (R s k) (C s k) = 0 := by
        intro ts below
        induction ts with
        | nil => rfl
        | cons t ts ih =>
          rw [sep,ite_eq_left (a.apart _ (below List.mem_cons_self)),
            ih (fun _ m => below (List.mem_cons_of_mem _ m))]
          grind
      rw [zero _ (fun _ m => m)]
      grind
    grind
  intro t ht
  have x : (s.w.t t).1 ∈ s.w.panel :=
    List.mem_append_right _ (slotEnd ht (.inl rfl))
  have y : (s.w.t t).2 ∈ s.w.panel :=
    List.mem_append_right _ (slotEnd ht (.inr rfl))
  have eq := v.paid _ (embed a.toExt ht)
  rw [a.wires,a.oldA _ x,a.oldA _ y,a.oldQ _ (s.keys ht)] at eq
  exact eq

#print axioms separations
#print axioms lowerCoherent
#print axioms raiseCoherent
#print axioms dropValid

end RebuildDropDual
