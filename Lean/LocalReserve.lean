import LocalUnits
/-! Allocate an unused key and two fresh axes without assuming an oracle
for future gates. Old inactive zero cuts may be discarded (represented
by empty masks); every other mask is pulled back along a surjection that
fixes the old panel and sends both new axes to the tip of parent H. -/
namespace LocalReserve
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine RebuildHistory
  RebuildProgram LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram LocalUnits

def after : List Nat → Nat
  | [] => 0
  | x::xs => max (x+1) (after xs)

theorem beyond {x : Nat} {xs : List Nat} (m : x ∈ xs) : x < after xs := by
  induction xs with
  | nil => contradiction
  | cons i is ih =>
    rw [after,Nat.max_def]
    rcases List.mem_cons.mp m with rfl|a
    · split <;> omega
    have := ih a
    split <;> omega

variable {F P : Type} {s : State F P} {H i j k x : Nat} {U : Nat → Bool} {up : Bool}
def key (s : State F P) := after s.cs
def row (s : State F P) := after s.w.panel
def col (s : State F P) := row s + 1

theorem unused (s : State F P) : key s ∉ s.cs := fun m => Nat.lt_irrefl _ (beyond m)
theorem rowFree (s : State F P) : row s ∉ s.w.panel := fun m => Nat.lt_irrefl _ (beyond m)
theorem colFree (s : State F P) : col s ∉ s.w.panel := by
  intro m
  have h : col s < row s := beyond m
  unfold col at h; omega

def project (s : State F P) (H x : Nat) :=
  if x < row s then x else if x ≤ col s then tip s.w H else x-2

theorem fix (h : x ∈ s.w.panel) : project s H x = x := ite_eq_left (beyond h)
theorem projectRow (s : State F P) (H : Nat) : project s H (row s) = tip s.w H := by
  simp [project,col]
theorem projectCol (s : State F P) (H : Nat) : project s H (col s) = tip s.w H := by
  simp [project,col] <;> omega
theorem onto (s : State F P) (H i : Nat) : ∃ x, project s H x = i := by
  by_cases h : i < row s
  · exact ⟨i,ite_eq_left h⟩
  refine ⟨i+2,?_⟩
  unfold project col
  split
  · omega
  split <;> omega

def mask (s : State F P) (H : Nat) (U : Nat → Bool) (up : Bool) (x : Nat) :=
  if x = row s then up else if x = col s then !up else U (project s H x)
theorem maskRow (s : State F P) (H : Nat) (U : Nat → Bool) (up : Bool) :
    mask s H U up (row s) = up := ite_eq_left rfl
theorem maskCol (s : State F P) (H : Nat) (U : Nat → Bool) (up : Bool) :
    mask s H U up (col s) = !up := by simp [mask,col]
theorem maskOld (h : x ∈ s.w.panel) : mask s H U up x = U x := by
  have a : x ≠ row s := fun e => rowFree s (e ▸ h)
  have b : x ≠ col s := fun e => colFree s (e ▸ h)
  rw [mask,ite_eq_right a,ite_eq_right b,fix h]

def wires (s : State F P) (j : Nat) :=
  if j = key s then (row s,col s) else s.w.t j

theorem oldWire (m : j ∈ s.w.keys) : wires s j = s.w.t j :=
  ite_eq_right (fun (e : j = key s) => unused s (e ▸ s.keys m))

theorem sameWires (s : State F P) : s.w.keys.map (wires s) = s.w.keys.map s.w.t :=
  List.map_congr_left (fun _ m => oldWire m)

theorem left (m : j ∈ s.w.keys) : (s.w.t j).1 ∈ s.w.panel :=
  List.mem_append_right _ (slotEnd m (.inl rfl))
theorem right (m : j ∈ s.w.keys) : (s.w.t j).2 ∈ s.w.panel :=
  List.mem_append_right _ (slotEnd m (.inr rfl))

variable [IntModule P] [DecidableEq P]
def keep (s : State F P) (j : Nat) := j ∈ s.w.keys ∨ s.p.q j ≠ 0
instance (s : State F P) (j : Nat) : Decidable (keep s j) := by unfold keep; infer_instance

def cuts (s : State F P) (H : Nat) (U : Nat → Bool) (up : Bool) (j x : Nat) :=
  if j = key s then mask s H U up x
  else if keep s j then s.w.S j (project s H x) else false

theorem existing (m : j ∈ s.cs) (v : keep s j) :
    cuts s H U up j x = s.w.S j (project s H x) := by
  rw [cuts,ite_eq_right (show j ≠ key s from fun e => unused s (e ▸ m)),ite_eq_left v]

theorem erased (m : j ∈ s.cs) (v : ¬keep s j) : cuts s H U up j x = false := by
  rw [cuts,ite_eq_right (show j ≠ key s from fun e => unused s (e ▸ m)),ite_eq_right v]

theorem old (m : j ∈ s.w.keys) (h : x ∈ s.w.panel) :
    cuts s H U up j x = s.w.S j x := by
  rw [existing (s.keys m) (.inl m),fix h]

def world (s : State F P) (H : Nat) (U : Nat → Bool) (up : Bool) : World where
  G := s.w.G
  S := cuts s H U up
  keys := s.w.keys
  t := wires s
  unique := s.w.unique
  labels := by rw [sameWires]; exact s.w.labels
  real := by
    intro k m e h
    rw [old m (List.mem_append_left _ (ParityTight.ends_iff.mpr ⟨_,h,.inl rfl⟩)),
      old m (List.mem_append_left _ (ParityTight.ends_iff.mpr ⟨_,h,.inr rfl⟩))]
    exact s.w.real _ m _ h
  own := by
    intro k m j n
    rw [oldWire n,old m (left n),old m (right n)]
    exact s.w.own _ m _ n

def reserve (s : State F P) (H : Nat) (U : Nat → Bool) (up : Bool) : State F P :=
  ⟨world s H U up,s.cs,s.M,s.p,s.nd,s.keys⟩

theorem panel (s : State F P) (H : Nat) (U : Nat → Bool) (up : Bool) :
    (reserve s H U up).w.panel = s.w.panel := by
  change ends s.w.G ++ ends (s.w.keys.map (wires s)) = _
  rw [sameWires]; rfl

theorem fresh (s : State F P) (H : Nat) (U : Nat → Bool) (up : Bool) (x : Nat) :
    (reserve s H U up).w.S (key s) x = mask s H U up x := ite_eq_left rfl

theorem oldBelow (m : j ∈ s.cs) (n : k ∈ s.cs) (v : keep s j) (t : keep s k) :
    Below (cuts s H U up) j k ↔ Below s.w.S j k := by
  constructor
  · intro low i h
    obtain ⟨x,p⟩ := onto s H i
    have hx := low x
    rw [existing m v,existing n t,p] at hx
    exact hx h
  intro low x h
  rw [existing m v] at h
  rw [existing n t]
  exact low _ h

theorem oldApart (m : j ∈ s.cs) (n : k ∈ s.cs) (v : keep s j) (t : keep s k)
    (sep : ∀ i, s.w.S j i = true → s.w.S k i = false) :
    ∀ i, cuts s H U up j i = true → cuts s H U up k i = false := by
  intro x h
  rw [existing m v] at h
  rw [existing n t]
  exact sep _ h

theorem coherent (h : Coherent s.w s.cs) : Coherent (reserve s H U up).w s.cs := by
  constructor
  · intro j m k n
    by_cases a : keep s j
    · by_cases b : keep s k
      · rcases h.lam j m k n with p|p|p
        · exact .inl ((oldBelow m n a b).mpr p)
        · exact .inr (.inl ((oldBelow n m b a).mpr p))
        exact .inr (.inr (oldApart m n a b p))
      exact .inr (.inr (fun _ _ => erased n b))
    exact .inl (fun _ p => False.elim (Bool.false_ne_true ((erased m a).symm.trans p)))
  intro k n j m ne
  change cuts s H U up j (wires s k).1 = cuts s H U up j (wires s k).2
  change k ∈ s.w.keys at n
  rw [oldWire n]
  by_cases a : keep s j
  · rw [existing m a,existing m a,fix (left n),fix (right n)]
    exact h.other _ n _ m ne
  rw [erased m a,erased m a]

#print axioms beyond
#print axioms unused
#print axioms rowFree
#print axioms colFree
#print axioms fix
#print axioms projectRow
#print axioms projectCol
#print axioms onto
#print axioms maskRow
#print axioms maskCol
#print axioms maskOld
#print axioms oldWire
#print axioms sameWires
#print axioms left
#print axioms right
#print axioms existing
#print axioms erased
#print axioms old
#print axioms panel
#print axioms fresh
#print axioms oldBelow
#print axioms oldApart
#print axioms coherent

end LocalReserve
