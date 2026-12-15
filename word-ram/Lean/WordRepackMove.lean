import WordRepackCube
namespace WordRAM.Native.Repack
open Ordinary WordGram
set_option maxHeartbeats 1800000
variable {b m r w j t d n a k : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank} {V : Values}
  {x z : Reg} {S : Nat→Nat} {both : Bool}
def select (q : Reg) : Expr := .load .label .zero (.reg q) .zero

def shadow (x : Reg) : Expr := .add (.reg x) (.reg .blk)
def read (both : Bool) (c : Bank) : Expr :=
  .load c (.reg .blk) (select .old) (if both then select .dig else .reg .dig)
def gather (both : Bool) (c : Bank) (x z : Reg) :=
  swept x z (.store c (shadow x) (.reg .old) (.reg .dig) (read both c))
def restore (c : Bank) (x z : Reg) :=
  swept x z (.store c (.reg .blk) (.reg .old) (.reg .dig)
    (.load c (shadow x) (.reg .old) (.reg .dig)))
def move (both : Bool) (c : Bank) (x z : Reg) :=
  Cmd.both (gather both c x z) (restore c x z)
def gatherFee (both : Bool) := 3+1+1+(1+4+(if both then 4 else 1)+1)+1

structure Readout (S : Nat→Nat) (h : Mem b) (n m : Nat) : Prop where
  atSlot : ∀i<n,get h .label 0 i 0=S i
  bounds : ∀i<n,S i<m

structure Rect (ρ : Env b) (r n w : Nat) (x z : Reg) : Prop where
  block : atReg ρ x r
  rows : atReg ρ .labels n
  cols : atReg ρ z w
  top : Small b (2*r)
  xb : x≠.blk ∧ x≠.old ∧ x≠.dig
  zd : z≠.blk ∧ z≠.old

structure Local (ρ : Env b) (t i d : Nat) : Prop where
  block : atReg ρ .blk t
  row : atReg ρ .old i
  col : atReg ρ .dig d

theorem Rect.point {i : Nat} (p : Rect ρ r n w x z) (ht : t<r) (hi : i<n) (hd : d<w) :
    let q := bind (bind (bind ρ .blk t) .old i) .dig d
    Local q t i d ∧ Eval h q (shadow x) (r+t : Nat) 3 := by
  have blk := one_bound (ρ:=ρ) (i:=.blk) (p.block.small.down (Nat.le_of_lt ht))
  have b := one_saved (j:=.dig) (k:=d) (one_saved (j:=.old) (k:=i) blk (by decide)) (by decide)
  refine ⟨⟨b,one_saved (one_bound (p.rows.small.down (Nat.le_of_lt hi))) (by decide),
    one_bound (p.cols.small.down (Nat.le_of_lt hd))⟩,?_⟩
  rw [Int.natCast_add]
  exact .add (var_read (one_saved (one_saved (one_saved p.block p.xb.1) p.xb.2.1) p.xb.2.2))
    (var_read b) (p.top.down (by omega))

theorem Rect.readAt {i : Nat} (p : Rect ρ r n w x z) (ht : t<r) (hi : i<n) (hd : d<w)
    (src : Readout S h n m) (sm : Small b m) (mode : both=true → w=n)
    (distinct : c≠.label) (prior : Same h g c (cube r r n w)) :
    Eval g (bind (bind (bind ρ .blk t) .old i) .dig d) (read both c)
      (get h c t (S i) (if both then S d else d)) (1+4+(if both then 4 else 1)+1) := by
  let q := bind (bind (bind ρ .blk t) .old i) .dig d
  have u := (p.point (h:=g) ht hi hd).1
  have key (k : Nat) (lt : k<n) (a : Reg) (v : atReg q a k) :
      Eval g q (select a) (S k) 4 := by
    rw [←src.atSlot _ lt,←prior .label 0 k 0 small_zero v.small small_zero (.inl (Ne.symm distinct))]
    exact .load zero_read (var_read v) zero_read
  have pos : Small b (if both then S d else d) := by
    split
    · apply sm.down;exact Nat.le_of_lt (src.bounds d (by rw [←mode (by assumption)];exact hd))
    exact u.col.small
  rw [←prior c t (S i) _ u.block.small (sm.down (Nat.le_of_lt (src.bounds i hi))) pos
    (.inr (by rw [inside];omega))]
  unfold read
  cases both with
  | true =>
    exact .load (var_read u.block) (key i hi _ u.row) (key d (by rw [←mode rfl];exact hd) _ u.col)
  | false =>
    exact .load (var_read u.block) (key i hi _ u.row) (var_read u.col)

def entry (h : Mem b) (c : Bank) (both : Bool) (S : Nat→Nat) : Values :=
  fun t i j=>get h c t (S i) (if both then S j else j)

theorem load (p : Rect ρ r n w x z) (src : Readout S h n m) (sm : Small b m)
    (mode : both=true → w=n) (distinct : c≠.label) :
    ∃g,Exec h ρ (gather both c x z) g (tariff r n w (gatherFee both)) ∧
      Done h g c (cube r r n w) (fun t=>entry h c both S (t-r)) := by
  refine cubeOK p.block p.rows p.cols p.zd ?_
  intro t ht i hi d hd g prior
  obtain ⟨u,pos⟩ := p.point (h:=g) ht hi hd
  rw [Nat.add_sub_cancel_left]
  exact ⟨.store pos (var_read u.row) (var_read u.col) (p.readAt ht hi hd src sm mode distinct prior),
    (h _ _ _ _).property⟩

theorem unload (p : Rect ρ r n w x z)
    (data : Done h g c (cube r r n w) (fun t=>V (t-r))) :
    ∃y,Exec g ρ (restore c x z) y (tariff r n w 10) ∧ Done g y c (cube 0 r n w) V := by
  refine cubeOK p.block p.rows p.cols p.zd ?_
  intro t ht i hi d hd y prior
  obtain ⟨u,pos⟩ := p.point (h:=y) ht hi hd
  have st := p.top.down (show r+t≤2*r by omega)
  have v := data.data (r+t) i d st u.row.small u.col.small (by rw [inside];omega)
  rw [Nat.add_sub_cancel_left,←prior c (r+t) i d st u.row.small u.col.small
    (.inr (by rw [inside];omega))] at v
  rw [Nat.zero_add,←v]
  exact ⟨.store (var_read u.block) (var_read u.row) (var_read u.col)
    (.load pos (var_read u.row) (var_read u.col)),(y _ _ _ _).property⟩

def charge (both : Bool) (r n w : Nat) := tariff r n w (gatherFee both)+tariff r n w 10
structure Moved (h g : Mem b) (c : Bank) (both : Bool) (S : Nat→Nat) (r n w : Nat) : Prop where
  keep : ∀k,k≠c → g k=h k
  data : ∀t<r,∀i<n,∀j<w,get g c t i j=get h c t (S i) (if both then S j else j)

theorem transfer (p : Rect ρ r n w x z) (src : Readout S h n m) (sm : Small b m)
    (mode : both=true → w=n) (distinct : c≠.label) :
    ∃g,Exec h ρ (move both c x z) g (charge both r n w) ∧ Moved h g c both S r n w := by
  obtain ⟨y,a,v⟩ := load p src sm mode distinct
  obtain ⟨g,u,d⟩ := unload (V:=entry h c both S) p v
  refine ⟨_,.both a u,?_,?_⟩
  · intro k ne
    funext t i j
    have e := (d.keep k t i j t.isLt i.isLt j.isLt (.inl ne)).trans
      (v.keep k t i j t.isLt i.isLt j.isLt (.inl ne))
    unfold get at e
    rw [show idx b t.val=t from Fin.ext (idx_eq t.isLt),
      show idx b i.val=i from Fin.ext (idx_eq i.isLt),show idx b j.val=j from Fin.ext (idx_eq j.isLt)] at e
    exact Subtype.ext e
  intro t ht i hi j hj
  exact d.data _ _ _ (p.block.small.down (Nat.le_of_lt ht)) (p.rows.small.down (Nat.le_of_lt hi))
    (p.cols.small.down (Nat.le_of_lt hj)) (by rw [inside];omega)

#print axioms transfer
end WordRAM.Native.Repack
