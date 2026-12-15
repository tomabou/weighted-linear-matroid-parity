import BoardSlumber
/-!
Backward cards through a release. The only change to an exterior
parent is the rerouting of the retiring bud, not of its own gate.
For a visited child the orientation follows from its actual entry
in the ordered pre-existing route.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ForestChain
variable {P : Type} [IntModule P] [LE P]
  {a b : Book P} {i k : Nat} {sc : Scalars P}

theorem ReverseAt.reassigned (prior : a.ReverseAt sc i)
    (ls : b.ls=a.ls) (sign : b.sign=a.sign) (price : b.g.h=a.g.h)
    (sub : ∀ j,a.Own (a.g.block i) j → b.Own (b.g.block i) j)
    (atSide : ∀ j,b.At (b.g.block i) j ↔ a.At (a.g.block i) j)
    (ports : ∀ j,b.Exposed (b.g.block i) j ↔ a.Exposed (a.g.block i) j)
    (pa : b.prev (b.g.block i)≠none)
    (gate : b.gate (b.g.block i)=a.gate (a.g.block i)) :
    b.ReverseAt sc i := by
  obtain ⟨n,q⟩ := prior
  have next : ∃ z : Node Nat b.ls (b.Own (b.g.block i)),
      z.live=n.live ∧ z.Normal b.sign ∧ z.Price sc b.g.h (-b.g.h i) := by
    rw [ls,sign,price]
    exact ⟨n.region sub,rfl,n.regionNormal sub q.normal,
      n.regionPrice sub q.price (fun _ _=>rfl) rfl⟩
  obtain ⟨z,f,norm,enc⟩ := next
  refine ⟨z,pa,fun j=>(atSide j).trans (q.names j),?_,?_,?_,enc,norm⟩
  · intro j
    rw [f]
    exact (ports j).trans (q.ports j)
  · rw [f];exact q.stem
  rw [f,gate];exact q.entry

end ForestLine.Executable.Book

namespace BoardCalendar.Log
open Lean.Grind ParityPrice ParityCode ForestLine.Executable BoardWalk
variable {F P : Type} [IntModule P] [LE P] {sc : Scalars P}
  {z : Log F P} {q : Tiles} {pool : Nat→Roster} {x y r m i : Nat}

theorem Booked.reversed (v : z.Booked q pool r m x y)
    (site : (pool (q.key x)).site x)
    (opposite : x≠(pool (q.key x)).stem)
    (ready : z.desk.Resting sc (pool (q.key x)) (z.desk.s.g.block x))
    (plus : z.desk.s.g.role i=.plus) (key : z.desk.s.g.block i=z.desk.s.g.block x) :
    (pool (q.key x)).stem=i ∧ z.desk.s.ReverseAt sc i := by
  have unique : ∀ j,z.desk.s.At (z.desk.s.g.block x) j ↔ j=(pool (q.key x)).stem := by
    intro j
    constructor
    · rintro ⟨send,index⟩
      have fact := (v.states _ index).1.mp send
      rw [Roster.send,ite_eq_right opposite] at fact
      exact fact
    intro eq
    have loc := (ready.live _ (.inl eq)).2
    exact ⟨(v.states _ loc).1.mpr (by rw [Roster.send,ite_eq_right opposite];exact eq),loc⟩
  have id := (unique _).mp ⟨plus,key⟩
  obtain ⟨n,joint,norm,fee⟩ := ready.node
  refine ⟨id.symm,?_⟩
  rw [Book.ReverseAt,key,id]
  refine ⟨n,by rw [v.parent];simp,unique,?_,?_,?_,fee,norm⟩
  · intro j
    rw [joint]
    constructor
    · rintro ⟨cand,idx⟩
      exact ((v.states _ idx).2.1.mp cand).symm
    intro here
    have idx := (ready.live j here.symm).2
    exact ⟨(v.states _ idx).2.1.mpr here.symm,idx⟩
  · rw [joint];exact ready.apart
  rw [v.input,joint]
  exact site.resolve_left opposite

#print axioms Book.ReverseAt.reassigned
#print axioms Booked.reversed
end BoardCalendar.Log
