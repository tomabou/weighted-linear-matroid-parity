import PortZeroRound

/-! Correctness of the first-available loop with respect to a pointwise
specification; the specification may mention the original chart rather
than the working tape. -/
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

abbrev Outcome := Option (Nat×Nat)

def Law (s : Store F) (x : Ctrl F P) (row : Bool) (t : Tree Nat Nat)
    (j : Nat) (response : Outcome) : Prop :=
  ∀ p, Exact (key x) (-key x j) t p → pair (answerAt s x row p j) j=response

omit [DecidableLE P] [OrderedAdd P] [Std.IsLinearOrder P] [LE P] in
theorem Law.next {v : Outcome} (law : Law s x row t j v)
    (f : Outer x y) (bank : Resident n b x.index t r) (hi : 100≤j) :
    Law s y row t j v := by
  intro p e
  have ex : Exact (key x) (-key x j) t p := by
    rcases e with ⟨z,h⟩|⟨lo,m,h⟩
    · refine .inl ⟨z,?_⟩
      intro i im
      have a := h i im
      rw [f.prices (high bank im),f.prices hi] at a
      exact a
    rw [f.prices lo,f.prices hi] at h
    exact .inr ⟨lo,m,h⟩
  have same : answerAt s y row p j=answerAt s x row p j := by
    rcases e with ⟨z,_⟩|⟨lo,_⟩
    · simp only [answerAt,z,↓reduceIte]
    unfold answerAt allow
    rw [f.slot lo,f.slot hi,f.above lo,f.above hi]
  rw [same]
  exact law p ex

theorem turn {v : Outcome} (head : 128≤header tab) (ok : Arena tab u R x)
    (data : Buffer tab s (physical u.n) (width u.n) (directory tab u.n) (tape x))
    (room : physical u.n≤64*width u.n*width u.n)
    (bank : Resident n b x.index t (x.index 41)) (sorted : Ordered (key x) t)
    (a : ∀ i ∈ items t, raw x i<physical u.n)
    (readJ : x.index (x.index 40)=j) (hi : 100≤j) (c : raw x j<physical u.n)
    (law : Law s x row t j v) :
    ∃ y, Runs sc u (step tab row) x y (salary tab u.n t+5) ∧
      Outer x y ∧ answer y=v ∧
      y.index 40=(if y.index 92=0 then x.index 40+1 else x.index 39) := by
  let w := after sc x [.get 42 40]
  have wy : w.index 42=j := readJ
  have f : Outer x w := by
    refine ⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
    exact fun _ _ _ h=>set_ne _ _ h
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
  refine ⟨y,((straight sc u x [.get 42 40]).seq (r.seq cost)).mono ?_,fg.trans vw,?_,?_⟩
  · simp only [List.length_cons,List.length_nil];omega
  · unfold answer
    rw [sel,test,out,eq,wy]
    rw [wy] at e
    exact law.next f bank hi p e
  have pr : z.index 40=x.index 40 := g.keep 40 (by unfold fixed;decide)
  rw [stop,sel,pr,fg.endEq]

#print axioms turn
end PortZero
