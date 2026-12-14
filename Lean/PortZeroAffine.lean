import PortZeroLoop

/-! A separate compiled affine path when receiver pointers are
consecutive. This needs no high scratch, no precomputed permutation,
and no pointer array. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [Std.IsLinearOrder P] [OrderedAdd P]

def directStep (tab : Table) (row : Bool) :=
  block [.mov 42 40,.inc 40] ;;ₚ probe tab row ;;ₚ branch
def directPass (tab : Table) (row : Bool) := loop (.le 39 40) (directStep tab row)

def Affine (p : Nat) : List Nat → Prop
  | [] => True
  | j::xs => p=j ∧ Affine (p+2) xs

theorem advance {v : Outcome} (head : 128≤header tab) (ok : Arena tab u R x)
    (data : Buffer tab s (physical u.n) (width u.n) (directory tab u.n) (tape x))
    (room : physical u.n≤64*width u.n*width u.n)
    (bank : Resident n b x.index t (x.index 41)) (sorted : Ordered (key x) t)
    (a : ∀ i ∈ items t, raw x i<physical u.n)
    (readJ : x.index 40=j) (hi : 100≤j) (c : raw x j<physical u.n)
    (law : Law s x row t j v) :
    ∃ y, Runs sc u (directStep tab row) x y (salary tab u.n t+6) ∧
      Outer x y ∧ answer y=v ∧
      y.index 40=(if y.index 92=0 then x.index 40+2 else x.index 39) := by
  let w := after sc x [.mov 42 40,.inc 40]
  have wy : w.index 42=j := readJ
  have f : Outer x w := by
    refine ⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
    exact fun _ _ r h=>(set_ne _ _ r).trans (set_ne _ _ h)
  have keep := f.protectedAt (u:=u) (R:=R) head
  have a' : ∀ i∈items t,raw w i<physical u.n := by
    intro i m
    rw [f.slot (high bank m)];exact a i m
  have c' : raw w (w.index 42)<physical u.n := by rw [wy,f.slot hi];exact c
  obtain ⟨z,r,g,p,e,test⟩ := point (sc:=sc) row head (keep.arena ok) (keep.buffer ok data)
    room (f.bank bank) (by rwa [wy]) (f.sorted bank sorted) a' c'
  obtain ⟨y,cost,vw,sel,out,stop⟩ := switch sc u z
  have eq : z.index 42=j := (g.keep 42 (by unfold fixed;decide)).trans wy
  have fg := f.trans (Outer.ofStable g)
  refine ⟨y,((straight sc u x [.mov 42 40,.inc 40]).seq (r.seq cost)).mono ?_,fg.trans vw,?_,?_⟩
  · simp only [List.length_cons,List.length_nil];omega
  · unfold answer
    rw [sel,test,out,eq,wy]
    rw [wy] at e
    exact law.next f bank hi p e
  have pr : z.index 40=x.index 40+1 := g.keep 40 (by unfold fixed;decide)
  rw [stop,sel,pr,fg.endEq]


def stride (tab : Table) (row : Bool) := erase ;;ₚ directPass tab row

def pathCost (tab : Table) (n : Nat) (t : Tree Nat Nat) (len : Nat) :=
  len*(salary tab n t+8)+1

variable {f : Nat→Outcome} {xs : List Nat}
open PeelArray (Block)

theorem traverse (head : 128≤header tab) (ok : Arena tab u R x)
    (data : Buffer tab s (physical u.n) (width u.n) (directory tab u.n) (tape x))
    (room : physical u.n≤64*width u.n*width u.n)
    (bank : Resident n b x.index t (x.index 41)) (sorted : Ordered (key x) t)
    (a : ∀ i ∈ items t, raw x i<physical u.n)
    (stream : Affine (x.index 40) xs)
    (lo : 100≤x.index 40) (stop : x.index 39=x.index 40+2*xs.length)
    (entries : ∀ j∈xs,100≤j ∧ raw x j<physical u.n ∧ Law s x row t j (f j))
    (nil : x.index 92=0) :
    ∃ y, Runs sc u (directPass tab row) x y (pathCost tab u.n t xs.length) ∧
      Outer x y ∧ answer y=first f xs := by
  induction xs generalizing x with
  | nil =>
    have e : test x (.le 39 40) := by simp [test,stop]
    refine ⟨x,(Runs.stop sc u e (directStep tab row)).mono ?_,.refl _,?_⟩
    · simp [pathCost]
    simp only [answer,pair,nil,↓reduceIte,first]
  | cons j xs ih =>
    rw [List.length_cons] at stop
    obtain ⟨hi,c,law⟩ := entries j List.mem_cons_self
    have enter : ¬test x (.le 39 40) := by rw [test];omega
    obtain ⟨v,r,g,e,pos⟩ := advance (sc:=sc) head ok data room bank sorted a stream.1 hi c law
    have fee : pathCost tab u.n t (j::xs).length =
        salary tab u.n t+6+2+pathCost tab u.n t xs.length := by
      unfold pathCost;rw [List.length_cons,Nat.succ_mul];omega
    by_cases zero : v.index 92=0
    · simp only [zero,↓reduceIte] at pos
      have protected' := g.protectedAt (R:=R) (u:=u) head
      have rest : Affine (v.index 40) xs := by
        rw [pos]
        exact stream.2
      have a' : ∀ i∈items t, raw v i<physical u.n := by
        intro i m;rw [g.slot (high bank m)];exact a i m
      have tail : ∀ i∈xs,100≤i ∧ raw v i<physical u.n ∧ Law s v row t i (f i) := by
        intro i m
        obtain ⟨l,b,d⟩ := entries i (List.mem_cons_of_mem j m)
        rw [g.slot l]
        exact ⟨l,b,d.next g bank l⟩
      obtain ⟨y,q,w,res⟩ := ih (protected'.arena ok) (protected'.buffer ok data)
        (g.bank bank) (g.sorted bank sorted) a' rest (by omega)
        (by rw [g.endEq];omega) tail zero
      refine ⟨y,(Runs.again enter r q).mono (by rw [fee];exact Nat.le_refl _),g.trans w,?_⟩
      rw [first,←e]
      simp only [answer,pair,zero,↓reduceIte]
      exact res
    simp only [zero,↓reduceIte] at pos
    have done : test v (.le 39 40) := by rw [test,pos,g.endEq];exact Nat.le_refl _
    refine ⟨v,(Runs.again enter r (Runs.stop sc u done (directStep tab row))).mono ?_,g,?_⟩
    · rw [fee];unfold pathCost;omega
    rw [first,←e]
    simp only [answer,pair,zero,↓reduceIte]

theorem strideRun (head : 128≤header tab) (ok : Arena tab u R x)
    (data : Buffer tab s (physical u.n) (width u.n) (directory tab u.n) (tape x))
    (room : physical u.n≤64*width u.n*width u.n)
    (bank : Resident n b x.index t (x.index 41)) (sorted : Ordered (key x) t)
    (a : ∀ i ∈ items t, raw x i<physical u.n)
    (slots : Affine (x.index 40) xs)
    (lo : 100≤x.index 40) (stop : x.index 39=x.index 40+2*xs.length)
    (entries : ∀ j∈xs,100≤j ∧ raw x j<physical u.n ∧ Law s x row t j (f j)) :
    ∃ y, Runs sc u (stride tab row) x y (1+pathCost tab u.n t xs.length) ∧
      Outer x y ∧ answer y=first f xs := by
  let v := after sc x [.lit 92 0]
  have g : Outer x v := by
    refine ⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
    intro i h _ _
    exact set_ne _ _ (by unfold fixed at h;omega)
  have p := g.protectedAt (R:=R) (u:=u) head
  have rest : Affine (v.index 40) xs :=
    slots
  have a' : ∀ i∈items t, raw v i<physical u.n := by
    intro i m;rw [g.slot (high bank m)];exact a i m
  have tail : ∀ i∈xs,100≤i ∧ raw v i<physical u.n ∧ Law s v row t i (f i) := by
    intro i m
    obtain ⟨l,b,d⟩ := entries i m
    rw [g.slot l]
    exact ⟨l,b,d.next g bank l⟩
  obtain ⟨y,r,w,res⟩ := traverse (sc:=sc) head (p.arena ok) (p.buffer ok data) room
    (g.bank bank) (g.sorted bank sorted) a' rest lo stop tail rfl
  exact ⟨y,(straight sc u x [.lit 92 0]).seq r,g.trans w,res⟩


#print axioms strideRun
end PortZero
