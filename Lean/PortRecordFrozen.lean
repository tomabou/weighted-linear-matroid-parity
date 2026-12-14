import PortRecordImage

/-! The concrete placement invariant: the last four words of each
fixed-width region carry the complete read-only handle. The root
address, sorted labels and cached subtree summaries are all real. -/
namespace PortRecordBank
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key
open PortRecordScale (Source Assembled width)
open PortRecordPlace (Path Signed hop sealOps)
open PortDeadlineMerge (key)
open FiveScanIndex (Tree items)

variable {F P : Type} {x y z w : Ctrl F P} {n l r : Nat} {xs ys : List Nat}
  {f : Nat → Nat} {t : Tree Nat Nat}

theorem bounds (b : Source x n l r xs) :
    100≤x.index 97 ∧ x.index 97≤strip (x.index 97) n ∧
      strip (x.index 97) n+xs.length≤cell (x.index 97) n xs.length ∧
      cell (x.index 97) n xs.length+4<top (x.index 97) n := by
  obtain ⟨lo,m,e,d⟩ := b.geometry
  rw [b.dim] at d
  refine ⟨lo,m,e,?_⟩
  change PortRecordScale.rootCell x n xs.length+4<x.index 97+6*(64*n)
  omega

variable [LE P]

theorem hopAddress (b : Source x n l r xs) (saved : x.index 58=x.index 97)
    (a : Assembled x y n xs ys f t) (p : Path y l xs.length (y.index 1) z) :
    z.index 87=top (x.index 97) n := by
  rw [p.stop,a.keep _ (.inl (by decide)),a.keep _ (.inl (by decide)),saved,b.dim]
  rfl

set_option maxHeartbeats 1200000

theorem close (b : Source x n l r xs) (saved : x.index 58=x.index 97)
    (a : Assembled x y n xs ys f t) (p : Path y l xs.length (y.index 1) z)
    (e : Signed z w) :
    Fixed (x.index 97) x w ∧ w.index 97=top (x.index 97) n ∧
      Image w n (x.index 97) (x.index 23) xs f t := by
  obtain ⟨lo,m,u,v⟩ := bounds b
  have last := hopAddress b saved a p
  have rwCell : y.index 60=cell (x.index 97) n xs.length := a.cell
  have mem (i : Nat) (free : i<60 ∨ 100≤i ∧ i<top (x.index 97) n-4) :
      w.index i=y.index i := (e.keep _ (by omega)).trans (p.ix _ (by omega))
  have price := e.val.trans p.val
  have actual : w.index (top (x.index 97) n-1)=y.index (y.index 60) := by
    rw [←last,e.root,p.root,p.ix _ (by omega)]
  have len : ys.length=xs.length := by simpa using! a.perm.length_eq
  refine ⟨⟨fun i h => (mem i (by omega)).trans (a.keep i (by omega)),
    fun i h => (congrFun price i).trans (a.vals i (by omega)),
    e.field.trans (p.field.trans a.field),e.res.trans (p.res.trans a.result)⟩,
    e.top.trans last,lo,?_,⟨u,v⟩,?_,?_,?_,?_,?_,?_,?_,?_,a.good,a.height⟩
  · intro i mi
    have := b.small _ mi
    have := b.arena
    have := b.base
    unfold point
    omega
  · rw [actual,mem _ (by omega),rwCell]
  · rw [←last,e.labels,p.labels,rwCell,cell];omega
  · rw [←last,e.length,p.size]
  · rw [←last,e.cell,p.root,rwCell]
  · rw [a.nodes]
    have arr : PeelArray.Block y.index (strip (x.index 97) n) ys := a.array
    exact arr.copy (fun i _ _ => mem _ (by omega))
  · rw [a.nodes];exact a.perm
  · rw [a.nodes]
    simpa only [key,price] using! a.ordered
  rw [actual]
  apply PortIndexUnwind.Resident.extend (a:=cell (x.index 97) n xs.length) (by omega)
  exact a.live.transport (fun i _ h => mem _ (by
    change i<cell (x.index 97) n xs.length at h
    omega))

def freeze (l r : Nat) := hop l r ;;ₚ block sealOps

variable [Field F] [DecidableEq F] [IntModule P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

theorem freezeBank (b : Source x n l r xs) (saved : x.index 58=x.index 97)
    (a : Assembled x y n xs ys f t) :
    ∃ w, Runs sc u (freeze l r) y w (9*xs.length+9*(64*n)+17) ∧
      Fixed (x.index 97) x w ∧ w.index 97=top (x.index 97) n ∧
      Image w n (x.index 97) (x.index 23) xs f t := by
  have len : y.index l+xs.length=y.index r := by
    rw [a.keep _ (.inl b.left),a.keep _ (.inl b.right),b.length]
  obtain ⟨z,h,p⟩ := PortRecordPlace.hopRun (sc:=sc) (u:=u)
    (Nat.lt_trans b.right (by decide)) len
  have dest := hopAddress b saved a p
  obtain ⟨lo,m,g,v⟩ := bounds b
  rw [a.keep _ (.inl (by decide)),b.dim] at h
  exact ⟨_,h.seq (straight sc u z sealOps),close b saved a p
    (PortRecordPlace.commit sc z (by omega))⟩

#print axioms bounds
#print axioms hopAddress
#print axioms close
#print axioms freezeBank

end PortRecordBank
