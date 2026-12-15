import PortPivotChoose

/-! Each two-column operation is a shear. It preserves all parity bases (not arbitrary non-pair bases) and the optimum; at the maximal live sending row the follower entry is exactly zero. -/
set_option linter.deprecated false

namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F]
variable {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


def shear (A : Nat → Nat → F) (p : Nat → F) (i k : Nat) : F :=
  if k % 2 = 0 then A i k else A i k - p (k/2) * A i (k-1)

def coeff (p c : Nat → F) (k : Nat) : F :=
  if k % 2 = 0 then c k - p (k/2) * c (k+1) else c k

def Aligned (G : Pairs Nat) := ∀ e ∈ G, ∃ i, e = pair i

variable {G B : Pairs Nat} {rs : List Nat} {A : Nat → Nat → F} {p : Nat → F}

omit [DecidableEq F] in
theorem shear_even (A : Nat → Nat → F) (p : Nat → F) (i j : Nat) :
    shear A p i (2*j) = A i (2*j) := by
  rw [shear,if_pos (by omega)]

omit [DecidableEq F] in
theorem shear_odd (A : Nat → Nat → F) (p : Nat → F) (i j : Nat) :
    shear A p i (2*j+1) = A i (2*j+1) - p j * A i (2*j) := by
  rw [shear,if_neg (by omega),show (2*j+1)/2=j by omega,Nat.add_sub_cancel]

omit [DecidableEq F] in
theorem mv_shear (A : Nat → Nat → F) (p c : Nat → F) (i : Nat) (g : Aligned G) :
    mv (shear A p) (ends G) c i = mv A (ends G) (coeff p c) i := by
  induction G with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j,rfl⟩ := g _ List.mem_cons_self
    change shear A p i (2*j) * c (2*j) +
      (shear A p i (2*j+1) * c (2*j+1) + mv (shear A p) (ends es) c i) =
      A i (2*j) * coeff p c (2*j) +
        (A i (2*j+1) * coeff p c (2*j+1) + mv A (ends es) (coeff p c) i)
    rw [shear_even,shear_odd,ih (fun z hz => g z (List.mem_cons_of_mem _ hz)),
      coeff,if_pos (by omega),show 2*j/2=j by omega,coeff,if_neg (by omega)]
    grind

theorem Aligned.neighbor (g : Aligned G) (h : i ∈ ends G) (e : i%2=0) :
    i+1 ∈ ends G := by
  induction G with
  | nil => contradiction
  | cons z es ih =>
    obtain ⟨j,rfl⟩ := g _ List.mem_cons_self
    change i ∈ 2*j::(2*j+1)::ends es at h
    change i+1 ∈ 2*j::(2*j+1)::ends es
    rcases List.mem_cons.mp h with eq|h
    · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (by omega)))
    rcases List.mem_cons.mp h with eq|h
    · omega
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (ih (fun z hz => g z (List.mem_cons_of_mem _ hz)) h))

omit [DecidableEq F] in
theorem shear_preserve (g : Aligned G) (h : Basis A rs (ends G)) :
    Basis (shear A p) rs (ends G) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro c rel i hi
  have z := h.2.2 (coeff p c) (fun r hr => (mv_shear A p c r g).symm.trans (rel r hr))
  have zi := z i hi
  rw [coeff] at zi
  split at zi
  · have zn := z _ (g.neighbor hi (by assumption))
    rw [coeff,if_neg (by omega)] at zn
    grind
  · exact zi

omit [DecidableEq F] in
theorem shear_basis (g : Aligned G) : Basis (shear A p) rs (ends G) ↔ Basis A rs (ends G) := by
  have undo : shear (shear A p) (fun i => -p i) = A := by
    funext i k
    by_cases e : k%2=0
    · rw [shear,if_pos e,shear,if_pos e]
    rw [shear,if_neg e,shear,if_neg e,shear,if_pos (by omega)]
    grind
  exact ⟨fun h => undo ▸ shear_preserve (p:=fun i => -p i) g h,shear_preserve g⟩

omit [DecidableEq F] in
theorem shear_minimum [IntModule P] [LE P] {w : Nat × Nat → P} (g : Aligned G)
    (h : ParityTerminal.Minimum (shear A p) rs G w B) : ParityTerminal.Minimum A rs G w B := by
  obtain ⟨N,part⟩ := h.1
  have sub : Aligned B := fun e he => g e (part.mem_iff.mpr (List.mem_append_left N he))
  refine ⟨h.1,(shear_basis sub).mp h.2.1,?_⟩
  intro use alt
  exact h.2.2 use (shear_preserve (fun e he => g e (List.mem_filter.mp he).1) alt)

omit [Field F] [DecidableEq F] in
theorem aligned (even : u.m%2=0) : Aligned (ordinary u ++ units u) := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · obtain ⟨i,_,eq⟩ := ParityPriceDigits.paired u e h
    exact ⟨i,eq⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨count u+i,by rw [launchIndex u even]; rfl⟩

def amount (u : Input F P) (j : Nat) :=
  if j < count u ∧ X u j (gate u j) ≠ 0 then Y u j (gate u j) / X u j (gate u j) else 0

def normalized (u : Input F P) := shear (augmented u) (amount u)

theorem terminal [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P) (even : u.m%2=0)
    (h : ParityTerminal.Minimum (normalized u) u.rows (ordinary u ++ units u) (fullCost u sc) B) :
    u.right (ParityPenalty.decode u.G (extra u) u.w (penalty u sc) B) :=
  SinglePortStart.finish u sc even (shear_minimum (aligned even) h)

end PortPivot

