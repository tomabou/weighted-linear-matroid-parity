import PortAliasSchur
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Conjugation of masks, active cuts and all signed prices. -/
namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

open Reopen
variable {a b : Alias} {x y l : Nat} {L K : List Nat}

open ParityConnectGate (Below)
open ParityShieldPort (depth)
open ParityProgressWitness (height)

theorem Alias.every (a : Alias) {p : Nat→Prop} : (∀i,p i) ↔ ∀i,p (a.put i) :=
  ⟨fun h i=>h _,fun h i=>by simpa only [a.encode] using h (a.get i)⟩

theorem Alias.list (a : Alias) {p : Nat→Prop} : (∀i∈L.map a.put,p i) ↔ ∀i∈L,p (a.put i) := by
  constructor
  · exact fun h i m=>h _ (a.mem.mpr m)
  intro h j m
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp m
  exact h i mi

theorem inCut (a b : Alias) (w : Books P) (k i : Nat) :
    (ledger a b w).sets (b.put k) (a.put i)=w.sets k i := by simp [ledger,a.decode,b.decode]

theorem below (a b : Alias) (w : Books P) (k l : Nat) :
    Below (ledger a b w).sets (b.put k) (b.put l) ↔ Below w.sets k l := by
  unfold Below
  rw [a.every]
  simp only [inCut]

theorem top (a b : Alias) (w : Books P) (k : Nat) :
    Top (ledger a b w) (b.put k) ↔ Top w k := by
  unfold Top
  change b.put k∈w.cs.map b.put ∧ (∀l∈w.cs.map b.put,_) ↔ _
  rw [b.mem,b.list]
  simp only [below,b.put_eq]

theorem topology (a b : Alias) (v : Topology w) : Topology (ledger a b w) := by
  constructor
  · intro i mi j mj
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mi
    obtain ⟨l,ml,rfl⟩:=List.mem_map.mp mj
    rw [below,below,a.every]
    simpa only [inCut] using v.lam _ mk _ ml
  change (w.cs.map b.put).reverse.Pairwise _
  rw [←List.map_reverse,List.pairwise_map]
  simpa only [below] using v.order

theorem cabin_eq (a b : Alias) (mk : k∈w.cs) :
    cabin (ledger a b w) (b.put k) (a.put i)=cabin w k i := by
  simp only [cabin,bud_eq _ _ mk,inCut,a.put_eq]

theorem firstMatch {f h : Nat→Bool} (p : ∀i∈L,f i=h i) :
    L.find? f=L.find? h := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.find?_cons,List.find?_cons,p i List.mem_cons_self,ih (fun _ m=>p _ (List.mem_cons_of_mem _ m))]

theorem head (a b : Alias) (w : Books P) (i : Nat) :
    headKey (ledger a b w) (a.put i)=(headKey w i).map b.put := by
  unfold headKey
  change (w.cs.map b.put).find? _=_
  rw [List.find?_map]
  exact congrArg (Option.map b.put) (firstMatch (fun _ m=>cabin_eq a b m))

variable [IntModule P]
theorem separation (a b : Alias) (w : Books P) (i j : Nat) (xs : List Nat) :
    sep (ledger a b w).sets (ledger a b w).q (xs.map b.put) i j =
      sep w.sets w.q xs (a.get i) (a.get j) := by
  induction xs with
  | nil => rfl
  | cons k L ih =>
    rw [List.map_cons,sep,sep,ih];simp only [ledger,b.decode]

theorem height_eq (a b : Alias) (w : Books P) (i : Nat) :
    H (ledger a b w) i=H w (a.get i) := by
  have eq (xs : List Nat) :
      depth (ledger a b w).sets (ledger a b w).q (xs.map b.put) i =
      depth w.sets w.q xs (a.get i) := by
    induction xs with
    | nil => rfl
    | cons k L ih =>
      rw [List.map_cons,depth,depth,ih];simp only [ledger,b.decode]
  change w.p (a.get i)-depth (ledger a b w).sets (ledger a b w).q (w.cs.map b.put) i=_
  rw [eq]
  rfl

#print axioms topology
#print axioms head
#print axioms height_eq
end PortChart.Exit.Compact
