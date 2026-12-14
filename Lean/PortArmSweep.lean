import PortClipPC
import PortScanBand
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One direct two-hop sweep. Each slot carries the actual current
owner address; no arithmetic-address instruction is assumed. The first
word of each owner is a fresh arm mark. The two fresh labels inherit
the new owner but their old-panel mask bits are zero by definition. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

def slot (T i : Nat) := T+2*i
def owner (T N k : Nat) := T+2*N+4*k
def limit (T N : Nat) := T+6*N

def target (i t b L p : Nat) (yes : Bool) :=
  if i=t ∨ i=b then L else if yes then L else p

def flag (i t b : Nat) (yes : Bool) :=
  if i=t ∨ i=b then false else yes

structure Range (A T N : Nat) : Prop where
  low : 37≤A
  apart : A+N≤T

structure Supply (x : Ctrl F P) (T N : Nat) (f : Nat→Nat) (g : Nat→Bool) : Prop where
  ptr : ∀ i,i<N→x.index (slot T i)=f i
  high : ∀ i,i<N→slot T N≤f i
  bits : ∀ i,i<N→x.index (f i)=(g i).toNat

structure At (x : Ctrl F P) (A T N t b L i : Nat) : Prop where
  addr : x.index 10=A+i
  ptr : x.index 12=slot T i
  zero : x.index 11=0
  label : x.index 15=i
  dim : x.index 1=N
  tip : x.index 22=t
  bud : x.index 23=b
  leader : x.index 26=L

structure Frame (x y : Ctrl F P) (A T i : Nat) : Prop where
  keep : ∀ j,j<10 ∨ 21<j→j<A ∨ A+i≤j→j<T ∨ slot T i≤j→y.index j=x.index j
  odd : ∀ j,j<i→y.index (slot T j+1)=x.index (slot T j+1)
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Frame.refl (x : Ctrl F P) (A T : Nat) : Frame x x A T 0 :=
  ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩

structure State (x y : Ctrl F P) (A T N t b L i : Nat) (f : Nat→Nat) (g : Nat→Bool) : Prop where
  pos : At y A T N t b L i
  frame : Frame x y A T i
  masks : ∀ j,j<i→y.index (A+j)=(flag j t b (g j)).toNat
  owners : ∀ j,j<i→y.index (slot T j)=target j t b L (f j) (g j)

def fetch : List Atom := [.get 13 12,.get 14 13]
def fresh := block [.mov 13 26,.lit 14 0]
def ordinary := fork (.le 14 11) skip (block [.mov 13 26])
def choose := equal 15 22 fresh (equal 15 23 fresh ordinary)
def write : List Atom := [.save 10 14,.save 12 13,.inc 10,.inc 12,.inc 12,.inc 15]
def body := block fetch ;;ₚ choose ;;ₚ block write
def sweep := loop (.le 1 15) body

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem select (sc : Scalars P) (u : Input F P) (h : At x A T N t b L i)
    (read : x.index 13=p) {yes : Bool} (bit : x.index 14=yes.toNat) :
    ∃ y, Runs sc u choose x y 9 ∧ Untouched x y 13 14 ∧
      y.index 13=target i t b L p yes ∧ y.index 14=(flag i t b yes).toNat := by
  have markFresh (e : i=t ∨ i=b) :
      ∃ y, Runs sc u fresh x y 2 ∧ Untouched x y 13 14 ∧
        y.index 13=target i t b L p yes ∧ y.index 14=(flag i t b yes).toNat := by
    let y := after sc x [.mov 13 26,.lit 14 0]
    refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
    · intro j b'
      simp [y,after,act,setI,put,show j≠13 by omega,show j≠14 by omega]
    · rw [target,if_pos e]; exact h.leader
    rw [flag,if_pos e];rfl
  by_cases a : i=t
  · obtain ⟨y,w,o,p₁,p₂⟩ := markFresh (.inl a)
    exact ⟨y,(Runs.eq (by rw [h.label,h.tip,a]) w _).mono (by decide),o,p₁,p₂⟩
  by_cases c : i=b
  · obtain ⟨y,w,o,p₁,p₂⟩ := markFresh (.inr c)
    exact ⟨y,(Runs.ne (by rw [h.label,h.tip];exact a)
      (Runs.eq (by rw [h.label,h.bud,c]) w _) _).mono (by decide),o,p₁,p₂⟩
  have n₁ : x.index 15≠x.index 22 := by rw [h.label,h.tip];exact a
  have n₂ : x.index 15≠x.index 23 := by rw [h.label,h.bud];exact c
  have neq : ¬(i=t ∨ i=b) := by omega
  simp only [target,flag,if_neg neq]
  cases yes with
  | false =>
    have e : test x (.le 14 11) := by rw [test,bit,h.zero];decide
    exact ⟨x,(Runs.ne n₁ (Runs.ne n₂ (Runs.yes e (Runs.skip sc u x) _) _) _).mono
      (by decide),⟨fun _ _=>rfl,rfl,rfl,rfl⟩,read,bit⟩
  | true =>
    have e : ¬test x (.le 14 11) := by rw [test,bit,h.zero];decide
    exact ⟨setI x 13 (x.index 26),Runs.ne n₁ (Runs.ne n₂
      (Runs.no e (straight sc u x [.mov 13 26]) _) _) _,
      ⟨fun _ r=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,h.leader,bit⟩

#print axioms select
end PortArm
