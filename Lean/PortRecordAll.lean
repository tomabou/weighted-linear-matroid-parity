import PortRecordOutside
import PortRecordStable
import PortIndexMaterializeAll

/-! The same full sort and builder, now also preserving the directory
above the reserved region and stable order for equal-price endpoints. -/
namespace PortRecordStable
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

theorem sorted (b : g.Begin x xs) :
    ∃ z ys, Runs sc u sortCmd x z (g.fee xs.length) ∧ g.Sorted x z xs ys ∧
      Ties z ys ∧ ∀ i, z.index 85≤i → z.index i=x.index i := by
  obtain ⟨y,r,s,p,m⟩ := Zone.make (sc:=sc) (u:=u) b
  obtain ⟨z,vs,t,h,order,count,a,loReg,pres,val,f,rst,extra⟩ :=
    PortDeadlineSort.sortAll (sc:=sc) (u:=u) m
  have e := p.permutation b.ordered b.small h
  have len := e.length_eq
  rw [List.length_map,List.length_map] at len
  rw [←count,len] at t
  refine ⟨z,vs.map (tag y),r.seq t,⟨s.afterSort b loReg pres val f rst,?_,?_,e,?_⟩,?_,?_⟩
  · rw [a.1,s.output,len]
  · rw [←s.output]; exact Zone.blockOfStream a
  · simpa only [key,val] using! p.inOrder h order
  · simpa only [Ties,key,val] using! ties p h
  intro i le
  have := m.out
  have := m.split
  have := m.lo
  have := a.1
  exact (extra i le).trans (s.mem _ (by omega) (by omega))

theorem source (b : Source x n l r xs) :
    ∃ z ys, Runs sc u (PortRecordScale.sort l r) x z (PortRecordScale.price n xs.length) ∧
      Done x z n xs ys ∧ Ties z ys ∧ ∀ i, z.index 85≤i → z.index i=x.index i := by
  obtain ⟨y,t,m,p,out⟩ := PortRecordScale.launch (sc:=sc) (u:=u) b
  obtain ⟨z,ys,f,s,stable,extra⟩ := sorted (sc:=sc) (u:=u) p
  have v := t.seq f
  rw [PortRecordScale.price_eq] at v
  refine ⟨z,ys,v,PortRecordScale.done m p out s,stable,?_⟩
  intro i h
  have := s.finish
  have := p.out
  obtain ⟨_,_,_,_⟩ := p.sep.levels
  exact (extra i h).trans (m.keep i (by omega))

omit [Std.IsLinearOrder P] in
theorem material (s : Done x y n xs ys) (b : Source x n l r xs)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ z t, Runs sc u (PortRecordScale.build l r) y z (183*xs.length+17) ∧ Built y z f ys t ∧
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
  have stamped (i) (m : i∈ys) : 100≤i ∧ i<y.index 85 ∧ a.index i=f i+1 := by
    obtain ⟨lo,up,eq⟩ := s.present b blocks i m
    exact ⟨lo,up,(c.ix i (.inr lo)).trans eq⟩
  obtain ⟨z,t,q,eq,pic,h,ls,d,w,v,e,rst⟩ := PortIndexMaterializeAll.runAll
    (sc:=sc) (u:=u) (base:=y.index 85+4*ys.length) f ys high
    (by rw [addr];exact lo) (Nat.le_refl _) (by omega) (by omega) c.base bk c.size c.ptr
    c.z c.zz actual stamped
  refine ⟨z,t,(p.seq q).mono (by omega),⟨?_,v.trans c.val,e.trans c.field,rst.trans c.res,
    eq,?_,h,ls,d⟩,?_⟩
  · intro i hi
    exact (w i (by omega)).trans (c.ix i (by omega))
  · rw [eq];exact pic
  intro i hi
  exact (w i (by omega)).trans (c.ix i (by omega))


theorem assemble (b : Source x n l r xs)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ z ys t, Runs sc u (PortRecordScale.install l r) x z
        (PortRecordScale.price n xs.length+(183*xs.length+17)) ∧
      Assembled x z n xs ys f t ∧ Ties z ys ∧
      ∀ i, PortRecordBank.top (x.index 97) n≤i → z.index i=x.index i := by
  obtain ⟨y,ys,p,s,ord,e⟩ := source (sc:=sc) (u:=u) b
  obtain ⟨z,t,q,a,h⟩ := material (sc:=sc) (u:=u) s b blocks
  refine ⟨z,ys,t,p.seq q,s.assemble b a,?_,?_⟩
  · simpa only [Ties,key,a.vals] using! ord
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

#print axioms sorted
#print axioms source
#print axioms material
#print axioms assemble

end PortRecordStable
