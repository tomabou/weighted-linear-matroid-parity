import PortZeroRead

/-! The physical zero-contact test rejects both absent matrix entries
and same-block coincidences. It uses ≤1 live store probe per receiver;
the case of no matching height does not issue a read at all. -/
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

def pairTags := block [.get 61 92,.get 62 42]
def erase := block [.lit 92 0]
def inspect := fork (.zero (.reg 1)) erase
  (fork (.le 61 62) (fork (.le 62 61) erase skip) skip)
def checked (tab : Table) (row : Bool) :=
  fetch tab row ;;ₚ pairTags ;;ₚ inspect

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

omit [DecidableEq F] [DecidableLE P] in
theorem tags (lo : 100≤x.index 42) :
    let y := after sc x [.get 61 92,.get 62 42]
    Stable x y ∧ y.index 61=x.index (x.index 92) ∧ y.index 62=x.index (x.index 42) ∧
      y.index 92=x.index 92 := by
  have no : x.index 42≠61 := by omega
  refine ⟨⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩,rfl,?_,rfl⟩
  · intro i h
    unfold fixed at h
    have h1 : i≠61 := by omega
    have h2 : i≠62 := by omega
    simp only [after,act,setI,put,h1,h2,↓reduceIte]
  simp [after,act,setI,put,no]

theorem detect (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y, Runs sc u inspect x y 6 ∧ Stable x y ∧
      y.index 92=(if x.field 1=0 ∨ x.index 61=x.index 62 then 0 else x.index 92) := by
  let y := after sc x [.lit 92 0]
  have same : Stable x y := by
    refine ⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
    intro i h
    exact set_ne _ _ (by unfold fixed at h;omega)
  have e : Runs sc u erase x y 1 := straight sc u x _
  have s := Runs.skip sc u x
  by_cases hit : x.field 1=0
  · refine ⟨y,(Runs.yes (d:=.zero (.reg 1)) hit e _).mono (by decide),same,?_⟩
    simp only [hit,true_or,↓reduceIte];rfl
  by_cases lo : x.index 61≤x.index 62
  · by_cases hi : x.index 62≤x.index 61
    · refine ⟨y,(Runs.no (d:=.zero (.reg 1)) hit (Runs.yes (d:=.le 61 62) lo
        (Runs.yes (d:=.le 62 61) hi e skip) skip) erase).mono (by decide),same,?_⟩
      simp only [Nat.le_antisymm lo hi,or_true,↓reduceIte];rfl
    refine ⟨x,(Runs.no (d:=.zero (.reg 1)) hit (Runs.yes (d:=.le 61 62) lo
      (Runs.no (d:=.le 62 61) hi s erase) skip) erase).mono (by decide),.refl _,?_⟩
    split <;> grind
  refine ⟨x,(Runs.no (d:=.zero (.reg 1)) hit (Runs.no (d:=.le 61 62) lo s
    (fork (.le 62 61) erase skip)) erase).mono (by decide),.refl _,?_⟩
  split <;> grind

def allow (s : Store F) (x : Ctrl F P) (row : Bool) (i j : Nat) :=
  if valAt (eval s) row (raw x i) (raw x j)=0 ∨ x.index i=x.index j then 0 else i

theorem direct (row : Bool) (head : 128≤header tab) (ok : Arena tab u R x)
    (data : Buffer tab s (physical u.n) (width u.n) (directory tab u.n) (tape x))
    (room : physical u.n≤64*width u.n*width u.n)
    (lo : 100≤x.index 92) (hi : 100≤x.index 42)
    (a : raw x (x.index 92)<physical u.n) (b : raw x (x.index 42)<physical u.n) :
    ∃ y, Runs sc u (checked tab row) x y (14+StencilRawRead.cost tab (width u.n)) ∧
      Stable x y ∧ y.index 92=allow s x row (x.index 92) (x.index 42) := by
  obtain ⟨v,r,q,p,k⟩ := rawRun (sc:=sc) row head ok data room lo hi a b
  have eq := q.keep 42 (by unfold fixed;decide)
  let z := after sc v [.get 61 92,.get 62 42]
  obtain ⟨g,l,m,n⟩ := tags (sc:=sc) (x:=v) (by rwa [eq])
  obtain ⟨y,c,f,h⟩ := detect sc u z
  refine ⟨y,(r.seq ((straight sc u v [.get 61 92,.get 62 42]).seq c)).mono ?_,
    q.trans (g.trans f),?_⟩
  · simp only [List.length_cons,List.length_nil];omega
  have fld : z.field 1=valAt (eval s) row (raw x (x.index 92)) (raw x (x.index 42)) := k
  rw [h,fld,l,m,n,p,eq,q.above lo,q.above hi]
  rfl

omit [IntModule P] [LE P] [DecidableLE P] in
theorem lookupAllow (row : Bool) {a : Nat} (h : Thin x y) (lo : 100≤a) (hi : 100≤i) :
    allow s y row a i=allow s x row a i := by
  unfold allow raw
  rw [h.stable.above lo,h.stable.above hi,h.stable.above (show 100≤a+1 by omega),
    h.stable.above (show 100≤i+1 by omega)]

#print axioms direct
end PortZero
