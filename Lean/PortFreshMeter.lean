import PortFreshUntaken

/-! A simple numerical invariant ties the size of the whole live shelf
to the number of pairs *actually removed* from the physical queue.
Ghost labels, hard-to-reach live buds and row/column permutations
therefore cannot use unaccounted-for exchange space. -/
namespace PortFreshBank
open Lean.Grind ParityCode BoardCalendar
open PortLedger (Record names cuts)
open PortFreshPairs (quota demand)
open ForestLine.Executable (Desk Frontline Cutout)
open PortBill (lines physical)
open TensorBlocks (Table)

variable {F P : Type} {s q : Log F P} {g k i j : Nat} {xs ys : List Nat}
    {z : Record} {c : Cutout} {a : Desk F P} {u : Input F P} {t : Table} {x : Ctrl F P}

def Meter (g k : Nat) (s : Log F P) (xs : List Nat) :=
  s.desk.shelf.axes.length+2*xs.length ≤ 2*g+2*k+2*quota g

theorem Meter.launch (a : Desk F P) (size : a.shelf.axes.length≤2*g+2*k)
    (lim : xs.length≤quota g) : Meter g k (init a) xs := by
  exact Nat.add_le_add size (Nat.mul_le_mul_left _ lim)

theorem Meter.limit (h : Meter g (cuts z.start).length s xs)
    {W : Nat} (r : PortFreshLog.Stock W g z s xs) :
    s.desk.shelf.axes.length≤names g z := by
  have a := r.account
  unfold Meter at h
  unfold demand at a
  unfold names
  omega

theorem Meter.restrict (h : Meter g k s xs) (len : q.desk.shelf.axes.length≤s.desk.shelf.axes.length)
    (pool : ys.length≤xs.length) : Meter g k q ys := by
  unfold Meter at *
  omega

theorem Meter.sub (h : Meter g k s xs) (once : q.desk.shelf.axes.Nodup)
    (few : q.desk.shelf.axes⊆s.desk.shelf.axes) : Meter g k q xs :=
  h.restrict (PortLedger.placed ⟨once,few⟩) (Nat.le_refl _)

theorem Meter.layout (h : Meter g k s xs) (eq : a.shelf.axes.Perm s.desk.shelf.axes) :
    Meter g k (s.rebind a) xs := h.restrict (Nat.le_of_eq eq.length_eq) (Nat.le_refl _)

theorem Meter.wake (h : Meter g k s xs) (p : ForestLine.Executable.Roster) (i j : Nat) :
    Meter g k (s.wake p i j) xs := h

theorem Meter.paste (h : Meter g k s xs) (M K : Nat→Nat→F) : Meter g k (s.paste M K) xs := h

variable [Field F]

theorem Meter.scrub (h : Meter g k s xs) (i j : Nat) : Meter g k (s.scrub i j) xs := h

theorem Meter.swing (h : Meter g k s xs) (i j : Nat) : Meter g k (s.swing i j) xs := h

variable [IntModule P]

omit [Field F] in
theorem Meter.tick (h : Meter g k s xs) (δ : ParityPrice.Lex P) : Meter g k (s.tick δ) xs := h

theorem Meter.fold [LE P] (h : Meter g k s (i::xs)) (c : Cutout) :
    Meter g k (s.fold c (2*i) (2*i+1)) xs := by
  have b := Frontline.foldSize (a:=s.desk) (c:=c) (t:=2*i) (d:=2*i+1)
  unfold Meter at *
  rw [List.length_cons] at h
  change (s.desk.clip c (2*i) (2*i+1)).shelf.axes.length+_≤_
  omega

#print axioms Meter.limit
#print axioms Meter.sub
#print axioms Meter.fold
end PortFreshBank
