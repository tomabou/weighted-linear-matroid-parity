import TensorSeed
import TensorAVZ

set_option linter.deprecated false

/-!
Translate integral rank witnesses into finite coefficient tables.
Only a finite set of entries is used. The bound on integer magnitudes
is computed from the actual wires and becomes part of the fixed cost.
-/
namespace TensorSeedCast
open TensorSeed TensorForms TensorBlocks TensorCertificate

variable {d b r q e : Nat}

def clip (cap : Nat) (z : Int) : Signed cap :=
  ⟨⟨min z.toNat cap,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
    ⟨min (-z).toNat cap,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩

theorem clip_ok {cap : Nat} {z : Int} (le : z.natAbs ≤ cap) :
    num (clip cap z) = z := by
  have p : z.toNat ≤ cap := by omega
  have n : (-z).toNat ≤ cap := by omega
  simp only [clip,num,Nat.min_eq_left p,Nat.min_eq_left n]
  exact Int.toNat_sub_toNat_neg _

theorem summand {T : Type} (xs : List T) (f : T → Nat) {i : T} (hi : i ∈ xs) :
    f i ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|mem
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

def bound (a : Fin r → Cell → Int) (d : Nat) :=
  ((List.finRange r).map fun i => ((grid d d).map (fun x => (a i x).natAbs)).sum).sum

theorem bound_ok (a : Fin r → Cell → Int) (i : Fin r) {x : Cell} (h : x ∈ grid d d) :
    (a i x).natAbs ≤ bound a d :=
  Nat.le_trans (summand (grid d d) (fun x => (a i x).natAbs) h)
    (summand (List.finRange r) (fun j => ((grid d d).map (fun y => (a j y).natAbs)).sum)
      (List.mem_finRange i))

def read (a : Fin r → Cell → Int) (i : Nat) (x : Cell) :=
  if h : i < r then a ⟨i,h⟩ x else 0

def cap (a : Wires d b r) := bound a.left d + bound a.right d + bound a.out d

def table (a : Wires d b r) (hd : 1 < d) (hb : 0 < b) (hle : b ≤ d) : Table where
  d := d
  b := b
  r := r
  L := 1
  cap := cap a
  src s i x := clip (cap a) (if s then read a.right i x else read a.left i x)
  dst z i := clip (cap a) (read a.out i z)
  wide := hd
  thin := hb
  le := hle

theorem exact_table (a : Wires d b r) (hd : 1 < d) (hb : 0 < b) (hle : b ≤ d) :
    (table a hd hb hle).L = 1 ∧ Certificate (table a hd hb hle) 0 := by
  refine ⟨rfl,?_⟩
  intro z hz x hx y hy
  change z ∈ grid d d at hz
  change x ∈ grid d b at hx
  change y ∈ grid b d at hy
  obtain ⟨xa,xb⟩ := grid_mem.mp hx
  obtain ⟨ya,yb⟩ := grid_mem.mp hy
  obtain ⟨za,zb⟩ := grid_mem.mp hz
  have xx : x ∈ grid d d := grid_mem.mpr ⟨xa,Nat.lt_of_lt_of_le xb hle⟩
  have yy : y ∈ grid d d := grid_mem.mpr ⟨Nat.lt_of_lt_of_le ya hle,yb⟩
  have equal : (List.range r).map (raw (table a hd hb hle) z x y) =
      List.ofFn (fun i => a.left i x * a.right i y * a.out i z) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have ir : i < r := by simpa using hi
    let l : Fin r := ⟨i,ir⟩
    have left : (a.left l x).natAbs ≤ cap a := by
      have h := bound_ok a.left l xx; unfold cap; omega
    have right : (a.right l y).natAbs ≤ cap a := by
      have h := bound_ok a.right l yy; unfold cap; omega
    have out : (a.out l z).natAbs ≤ cap a := by
      have h := bound_ok a.out l hz; unfold cap; omega
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,raw,table,read,
      dif_pos ir,Bool.false_eq_true,if_false,if_true]
    rw [clip_ok out,clip_ok left,clip_ok right,Int.mul_comm (a.out l z)]
  change (0:Int) ∣ ((List.range r).map (raw (table a hd hb hle) z x y)).sum -
    (if hit z x y then (1:Int)^3 else 0)
  rw [equal,a.invariant x y z xa xb ya yb za zb]
  have eq : (if x.1=z.1 ∧ x.2=y.1 ∧ y.2=z.2 then (1:Int) else 0) =
      if hit z x y then (1:Int)^3 else 0 := by
    simp [hit,eq_comm]
  rw [eq,Int.sub_self]
  exact Int.dvd_zero _

/-- Definitionally the Cofinal interface of TensorIntegralBridge. Kept
dependency-light so this file does not need the control-flow library. -/
def Exact (sh : TensorAVZ.Shape) (q e : Nat) : Prop :=
  ∃ C : Nat, ∀ B : Nat, ∃ t : Table, t.d = TensorAVZ.side sh t.b ∧ B ≤ t.d ∧
    (t.L = 1 ∧ Certificate t 0) ∧ t.r^(q*2) ≤ C*t.d^(2*e-1)

theorem cofinal {a : Nat} {sh : TensorAVZ.Shape} (h : Seeds a q e) (ha : 0 < a)
    (shape : ∀ n : Nat, n^a = TensorAVZ.side sh n) : Exact sh q e := by
  refine ⟨1,?_⟩
  intro B
  obtain ⟨b,r,hb,le,⟨w⟩,low⟩ := h B
  have cover := Nat.le_self_pow (Nat.ne_of_gt ha) b
  have hd := Nat.lt_of_lt_of_le hb cover
  exact ⟨table w hd (by omega) cover,shape b,Nat.le_trans le cover,
    exact_table w hd (by omega) cover,by rw [Nat.one_mul]; exact low⟩

theorem rectangle (h : Seeds 2 q e) : Exact .rect q e :=
  cofinal h (by decide) (fun _ => rfl)

theorem square (h : Seeds 1 q e) : Exact .square q e :=
  cofinal h (by decide) Nat.pow_one

#print axioms clip_ok
#print axioms summand
#print axioms bound_ok
#print axioms exact_table
#print axioms cofinal
#print axioms rectangle
#print axioms square
end TensorSeedCast
