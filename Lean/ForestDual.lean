import ForestLocate

/-!
Construct the actual post-insertion dual, including the new zero
cut. Real signed prices and all older cut prices are unchanged. The
only possible new mixed entries have slack equal to the sum of two
old slacks. No assumptions on rank or characteristic are used.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPricePlain ParityPriceMotion ParityBud ParityProgressNext
  ParityTight ParityProgressWitness ParityShieldPort
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y g : Nat} {r : Axis u t z}

abbrev burden (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  depth S (fun _ => z.time) (cuts u t)

abbrev charge (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  sep S (fun _ => z.time) (cuts u t)

omit [DecidableEq P] [DecidableLE P] [LT P] [LE P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem separated (ne : x/2 ≠ y/2) :
    charge u t z x y = burden u t z x + burden u t z y := by
  apply ParityProgressNext.separate
  intro k _ hx
  simp [S] at hx ⊢
  exact fun eq => ne (hx.trans eq.symm)

theorem previousDF (w : Certificate u sc t z) (e : Touch t.M x y) :
    charge u t z x y ≤ physical u t z.h z.time x + physical u t z.h z.time y := by
  rcases e with e|e
  · exact w.df _ _ e
  rw [charge,sep_symm,AddCommMonoid.add_comm]
  exact w.df _ _ e

theorem previousSlack (w : Certificate u sc t z) (e : Touch t.M x y) (ne : x/2 ≠ y/2) :
    0 ≤ z.h x + z.h y := by
  have a := previousDF w e
  rw [separated ne,physical,physical] at a
  unfold burden at a
  grind

#print axioms separated
#print axioms previousDF
#print axioms previousSlack

namespace Post
variable (q : Post w)

def reduced (x : Nat) : Lex P :=
  match q.parent with
  | none => z.h x
  | some r => if x = tip u then z.h r.val else if x = bud u then -z.h r.val else z.h x

def signed (x : Nat) := q.reduced x + burden u t z x
noncomputable def zone : Option Nat → Nat → Bool
  | none => (fun x => mask q.lines x || (q.parent.isSome && decide (x = tip u)))
  | some k => S k

def rate (z : Result P) : Option Nat → Lex P
  | none => 0
  | some _ => z.time

def keys (u : Input F P) (t : ParityInit.Table Nat F) :=
  none :: (cuts u t).map some

theorem chargeEq (x y : Nat) :
    sep q.zone (rate z) (keys u t) x y = charge u t z x y := by
  unfold keys charge
  rw [sep]
  have aux (cs : List Nat) : sep q.zone (rate z) (cs.map some) x y =
      sep S (fun _ => z.time) cs x y := by
    induction cs with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons,sep,sep,ih]; rfl
  rw [aux,rate]
  split <;> grind

theorem burdenEq (x : Nat) :
    depth q.zone (rate z) (keys u t) x = burden u t z x := by
  unfold keys burden
  rw [depth]
  have aux (cs : List Nat) : depth q.zone (rate z) (cs.map some) x =
      depth S (fun _ => z.time) cs x := by
    induction cs with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons,depth,depth,ih]; rfl
  rw [aux,rate]
  split <;> grind

theorem oldHeight (h : x/2 ∈ ids u) : q.reduced x = z.h x := by
  obtain ⟨ht,hd⟩ := fresh h
  cases pr : q.parent <;> simp [reduced,pr,ht,hd]

theorem oldPrice (h : x/2 ∈ ids u) : q.signed x = physical u t z.h z.time x := by
  rw [signed,q.oldHeight h]
  rfl

theorem tipHeight (pr : q.parent = some r) : q.reduced (tip u) = z.h r.val := by
  simp [reduced,pr]

theorem budHeight (pr : q.parent = some r) : q.reduced (bud u) = -z.h r.val := by
  simp [reduced,pr,bud]

theorem fromNonneg (nn : 0 ≤ q.reduced x + q.reduced y) :
    charge u t z x y ≤ q.signed x + q.signed y := by
  have e : charge u t z x y ≤ burden u t z x + burden u t z y :=
    sep_le S x y (fun _ _ => w.nn)
  rw [signed,signed]
  grind

theorem fromOld (v : ParityPriceEvent.Valid u sc t) (e : Touch t.M x y) :
    charge u t z x y ≤ q.signed x + q.signed y := by
  obtain ⟨hx,hy⟩ := real v e
  rw [q.oldPrice hx,q.oldPrice hy]
  exact previousDF w e

theorem mixed (v : ParityPriceEvent.Valid u sc t)
    (pr : q.parent = some r) (out : ¬q.lines (r.val/2)) (ing : q.lines (g/2))
    (eq : z.h r.val + z.h g = 0)
    (e : Border.Contact t.M (mask q.lines) r.val g (tip u) (bud u) x y) :
    charge u t z x y ≤ q.signed x + q.signed y := by
  have xg (x : Nat) (hx : mask q.lines x = false) (nz : Touch t.M x g) :
      0 ≤ q.reduced x + z.h g := by
    rw [q.oldHeight (real v nz).1]
    exact previousSlack w nz (fun he => by rw [mask,he] at hx; simp [ing] at hx)
  have ry (y : Nat) (hy : mask q.lines y = true) (nz : Touch t.M r.val y) :
      0 ≤ z.h r.val + q.reduced y := by
    rw [q.oldHeight (real v nz).2]
    exact previousSlack w nz (fun he => by rw [mask,←he] at hy; simp [out] at hy)
  cases e with
  | real nz => exact q.fromOld v nz
  | mix h₁ h₂ e₁ e₂ =>
    apply q.fromNonneg
    have := xg _ h₁ e₁
    have := ry _ h₂ e₂
    grind
  | tip hi nz =>
    apply q.fromNonneg
    rw [q.tipHeight pr]
    exact ry _ hi nz
  | bud ho nz =>
    apply q.fromNonneg
    rw [q.budHeight pr]
    have := xg _ ho nz
    grind
  | pair =>
    apply q.fromNonneg
    rw [q.tipHeight pr,q.budHeight pr]
    grind

theorem feasible (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q)
    (x y : Nat) (e : Touch q.table x y) :
    sep q.zone (rate z) (keys u t) x y ≤ q.signed x + q.signed y := by
  rw [q.chargeEq]
  cases ok with
  | source pr _ _ _ _ _ =>
    simp only [table,pr] at e
    exact q.fromOld v e
  | normal r g pr pg out ing _ eq _ =>
    rcases q.contact pr pg e with a|a
    · exact q.mixed v pr out ing eq a
    rw [charge,sep_symm,AddCommMonoid.add_comm]
    exact q.mixed v pr out ing eq a

def graph : ParityBR.Graph Nat where
  edge i j := Touch q.table i j ∧ charge u t z i j = q.signed i + q.signed j
  pos c := ∃ k ∈ cuts u t, 0 < z.time ∧ c = (fun i => S k i = true)

noncomputable def dual (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q) :
    Dual q.graph (Touch q.table) (Option Nat) (Lex P) where
  h := q.signed
  S := q.zone
  q := rate z
  cs := keys u t
  nonneg := by
    intro k _
    cases k
    · exact Std.le_refl _
    exact w.nn
  feasible := q.feasible v ok
  edge := by intro x y; rw [q.chargeEq]; rfl
  pos := by
    intro c
    constructor
    · rintro ⟨k,hk,p,e⟩
      exact ⟨some k,List.mem_cons_of_mem _ (List.mem_map_of_mem hk),p,e⟩
    rintro ⟨k,hk,p,e⟩
    rcases List.mem_cons.mp hk with rfl|hm
    · rw [rate] at p; grind
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact ⟨j,hj,p,e⟩

theorem heightEq (x : Nat) :
    height q.zone (keys u t) q.signed (rate z) x = q.reduced x := by
  rw [height,q.burdenEq,signed]
  grind

theorem dummyDF (pr : q.parent = some r) :
    q.signed (tip u) + q.signed (bud u) = 0 ∧
    sep q.zone (rate z) (keys u t) (tip u) (bud u) = 0 := by
  have dt : tip u / 2 ∉ cuts u t := fun h =>
    (fresh (u:=u) (k:=tip u) (List.mem_filter.mp h).1).1 rfl
  have dd : bud u / 2 ∉ cuts u t := fun h =>
    (fresh (u:=u) (k:=bud u) (List.mem_filter.mp h).1).2 rfl
  constructor
  · rw [signed,signed,q.tipHeight pr,q.budHeight pr,burden,
      depth_eq _ (nodup u t),depth_eq _ (nodup u t),ite_eq_right dt,ite_eq_right dd]
    grind
  rw [q.chargeEq]
  apply internal_sep
  unfold bud tip
  omega
#print axioms chargeEq
#print axioms burdenEq
#print axioms oldHeight
#print axioms oldPrice
#print axioms tipHeight
#print axioms budHeight
#print axioms fromNonneg
#print axioms fromOld
#print axioms mixed
#print axioms feasible
#print axioms heightEq
#print axioms dummyDF

end Post
end ForestLine
