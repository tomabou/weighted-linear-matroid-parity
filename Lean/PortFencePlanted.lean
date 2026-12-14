import PortFenceMaterial
import PortRecordAll

/-! The genuine raw sorter and materializer only place child links within a prescribed region. -/
namespace PortFence
open PortIndexFootprint (Safe)
variable {fr : Nat → Prop}
set_option maxHeartbeats 1500000
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key
open PortRecordArena
open PortDeadlineMerge (key)
open PortRecordArena.Zone (tag)
open PortRecordScale (Source Done ptr width output Built Assembled)
open FiveScanIndex (Tree)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P}
  {g : Zone} {x y z : Ctrl F P} {n l r : Nat} {xs ys : List Nat}
  {f : Nat → Nat} {t : Tree Nat Nat}
open PortRecordStable (Ties source)
open PortRecordScale (rootCell)

omit [Std.IsLinearOrder P] in
theorem planted (s : Done x y n xs ys) (b : Source x n l r xs)
    (upper : ∀ i, x.index 97≤i → fr i) (tags : ∀ i∈xs, fr (ptr x i))
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ z t, Runs sc u (PortRecordScale.build l r) y z (183*xs.length+17) ∧ Built y z f ys t ∧
      Safe fr (y.index 85+4*ys.length) f z.index t (z.index (z.index 60)) ∧
      ∀ i, y.index 85+6*ys.length<i → z.index i=y.index i := by
  have bound : y.index l+ys.length=y.index r := by
    rw [s.keep l (.inl b.left),s.keep r (.inl b.right),s.total]; exact b.length
  obtain ⟨a,p,c,bk⟩ := PortRecordPlace.run (sc:=sc) (u:=u)
    (show r<60 from Nat.lt_trans b.right (by decide)) bound
  have lo : 100≤output x n := by
    obtain ⟨v,_,_⟩ := s.room b
    have := b.arena
    have := b.base
    omega
  have ll := s.finish
  have card := s.total
  have addr : a.index 80=output x n := by rw [c.first];omega
  have end' := c.last
  have high : 100≤y.index 85 := by omega
  have actual (i) (h : i<ys.length) : a.index (a.index 80+i)=ys[i] := by
    rw [addr,c.ix _ (by omega)]
    exact PortRecordScale.readBlock s.block i h
  have stamped (i) (m : i∈ys) : 100≤i ∧ i<y.index 85 ∧ a.index i=f i+1 ∧ fr i := by
    obtain ⟨lo,up,eq⟩ := s.present b blocks i m
    refine ⟨lo,up,(c.ix i (.inr lo)).trans eq,?_⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (s.perm.mem_iff.mp m)
    exact tags j hj
  obtain ⟨z,t,q,eq,pic,h,ls,d,w,v,e,rst⟩ := PortFence.runAll
    (sc:=sc) (u:=u) (base:=y.index 85+4*ys.length) f ys high
    (by rw [addr];exact lo) (Nat.le_refl _) (by omega) (by omega) c.base bk c.size c.ptr
    c.z c.zz (fun i hi => upper i (by have := (s.room b).1;omega)) actual stamped
  refine ⟨z,t,(p.seq q).mono (by omega),⟨?_,v.trans c.val,e.trans c.field,rst.trans c.res,
    eq,?_,h,ls,d⟩,?_,?_⟩
  · intro i hi
    exact (w i (by omega)).trans (c.ix i (by omega))
  · rw [eq];exact pic.resident
  · rw [eq];exact pic
  intro i hi
  exact (w i (by omega)).trans (c.ix i (by omega))


theorem built (b : Source x n l r xs)
    (upper : ∀ i, x.index 97≤i → fr i) (tags : ∀ i∈xs, fr (ptr x i))
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ z ys t, Runs sc u (PortRecordScale.install l r) x z
        (PortRecordScale.price n xs.length+(183*xs.length+17)) ∧
      Assembled x z n xs ys f t ∧ Ties z ys ∧
      Safe fr (rootCell x n xs.length) f z.index t (z.index (z.index 60)) ∧
      ∀ i, PortRecordBank.top (x.index 97) n≤i → z.index i=x.index i := by
  obtain ⟨y,ys,p,s,ord,e⟩ := source (sc:=sc) (u:=u) b
  obtain ⟨z,t,q,a,safe,h⟩ := planted (sc:=sc) (u:=u) s b upper tags blocks
  refine ⟨z,ys,t,p.seq q,s.assemble b a,?_,?_,?_⟩
  · simpa only [Ties,key,a.vals] using! ord
  · have finish := s.finish
    have len := s.total
    have eq : y.index 85+4*ys.length=rootCell x n xs.length := by unfold rootCell;omega
    exact eq ▸ safe
  intro i hi
  have lim : output x n+7*xs.length+4<PortRecordBank.top (x.index 97) n := by
    obtain ⟨_,_,_,bound⟩ := b.geometry
    rw [b.dim] at bound
    unfold PortRecordScale.rootCell at bound
    unfold PortRecordBank.top
    omega
  have := s.finish
  have := s.total
  exact (h i (by omega)).trans (e i (by omega))

#print axioms planted
#print axioms built

end PortFence
