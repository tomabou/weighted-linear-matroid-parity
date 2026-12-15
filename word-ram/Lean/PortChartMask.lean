import PortChartBanks

/-! The stage has nonzeros only at active rows and ordinary columns. A row boundary may skip every passive row and the unused right tail without writing anything. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


variable {D : Job F P}

def Job.sheet (D : Job F P) : Page F :=
  ⟨D.N,D.base,D.E,0,0,(stage D.u).M,D.long,D.long,D.sep⟩

theorem Job.rootBound (D : Job F P) (hi : i < D.u.m) : root D.u i < D.N := by
  have h := D.dim
  unfold span at h
  unfold root
  omega

theorem Job.colBound (D : Job F P) (hj : j < 2*count D.u) : j < D.N := by
  have h := D.dim
  have := D.launch
  unfold span at h
  omega

theorem Job.ordinary (D : Job F P) (hj : j < 2*count D.u) : j ∈ nonbasis D.u := by
  rw [nonbasis,ordinaryLabels D.u D.even]
  exact List.mem_append.mpr (.inl (List.mem_range.mpr (by have := D.launch;omega)))

theorem Job.support (D : Job F P) (h : (stage D.u).M i j ≠ 0) :
    ∃ k < D.u.m, i=root D.u k ∧ j<2*count D.u := by
  obtain ⟨a,b⟩ := stage_panel h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp a
  have hm := List.mem_range.mp hk
  have low := stage_low D.even hm b h
  exact ⟨k,hm,rfl,by omega⟩

theorem PriceInput.keep (p : PriceInput D x)
    (ix : ∀ i,i<51 ∨ 100≤i→ y.index i=x.index i) (v : y.value=x.value) :
    PriceInput D y :=
  ⟨p.regs.move (fun i hi=>ix i (by omega)),v.trans p.values,(ix 49 (by decide)).trans p.lead,
    (ix 50 (by decide)).trans p.trail,fun j hj=>
      (ix _ (.inr (by unfold Job.coef;omega))).trans (p.gate j hj),fun j hj=>
      (ix _ (.inr (by unfold Job.coef;omega))).trans (p.kind j hj)⟩

structure Shield (D : Job F P) (x : Ctrl F P) : Prop where
  price : PriceInput D x
  raw : Raw D x
  zero : x.field D.E=0
  coef : ∀ j < count D.u, x.field (D.coef+j)=PortPivot.amount D.u j
  result : x.result=D.x.result

theorem Prepared.shield (h : Prepared D x) : Shield D x :=
  ⟨h.prices,h.raw,h.zero,h.coef,h.result⟩

theorem Shield.edit (p : Shield D x) (h : Free 51 x y) : Shield D y :=
  ⟨p.price.keep h.ix h.val,fun i hi j hj=>(congrFun h.field _).trans (p.raw i hi j hj),
    (congrFun h.field _).trans p.zero,fun j hj=>(congrFun h.field _).trans (p.coef j hj),
    h.res.trans p.result⟩

theorem Shield.write (p : Shield D x) (a : Nat) (ha : D.base ≤ a) (v : F) :
    Shield D (setF x a v) := by
  have low (k : Nat) (hk : k<D.base) : (setF x a v).field k=x.field k := ite_eq_right (by omega)
  have s := D.sep
  refine ⟨p.price.keep (fun _ _=>rfl) rfl,?_,(low _ (by omega)).trans p.zero,?_,p.result⟩
  · intro i hi j hj
    exact (low _ (by have := D.rawLimit hi hj;omega)).trans (p.raw i hi j hj)
  · intro j hj
    exact (low _ (by have := D.room;omega)).trans (p.coef j hj)

def Marks (D : Job F P) (x : Ctrl F P) (a b : Nat) : Prop :=
  ∀ i<D.N, ∀ j<D.N, x.field (D.sheet.addr i j) =
    if i<root D.u a ∨ i=root D.u a ∧ j<b then (stage D.u).M i j else 0

theorem Prepared.marks (p : Prepared D x) : Marks D x 0 0 := by
  intro i _ j _
  rw [p.blank _ (D.sheet.low i j)]
  split
  · exact Eq.symm (Classical.byContradiction fun nz => by
      obtain ⟨k,_,e,_⟩ := D.support nz
      unfold root at *
      omega)
  · rfl

theorem Marks.edit (h : Marks D x a b) (f : y.field=x.field) : Marks D y a b :=
  fun i hi j hj=>(congrFun f _).trans (h i hi j hj)

theorem Marks.write (h : Marks D x a b) (hb : b<D.N) (v : F)
    (e : v=(stage D.u).M (root D.u a) b) :
    Marks D (setF x (D.sheet.addr (root D.u a) b) v) a (b+1) := by
  intro i hi j hj
  change put x.field (D.sheet.addr (root D.u a) b) v _=_
  rw [put]
  split
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := D.sheet.injective hj hb eq
    rw [ite_eq_left (by omega)]
    exact e
  · rename_i ne
    have off : ¬(i=root D.u a ∧ j=b) := by rintro ⟨rfl,rfl⟩;exact ne rfl
    rw [h i hi j hj]
    split <;> split <;> first | rfl | omega

theorem Marks.close (h : Marks D x a (2*count D.u)) : Marks D x (a+1) 0 := by
  intro i hi j hj
  rw [h i hi j hj]
  by_cases nz : (stage D.u).M i j ≠ 0
  · obtain ⟨k,_,e,l⟩ := D.support nz
    unfold root at *
    split <;> split <;> first | rfl | omega
  · have z := Classical.byContradiction (fun p=>nz p)
    rw [z];split <;> split <;> rfl

theorem Marks.all (h : Marks D x D.u.m 0) :
    ∀ i<D.N, ∀ j<D.N, x.field (D.sheet.addr i j)=(stage D.u).M i j := by
  intro i hi j hj
  rw [h i hi j hj]
  split
  · rfl
  · exact Eq.symm (Classical.byContradiction fun nz=>by
      obtain ⟨k,hk,e,_⟩ := D.support nz
      unfold root at *
      omega)

end PortChart
