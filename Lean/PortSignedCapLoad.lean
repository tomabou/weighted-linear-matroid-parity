import PortSignedCapResult
import PortRoleDeck

namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortChart.Exit (Books)
open ForestLine.Executable (Desk)
open PortDeadlineMerge (key cell)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

-- Compile a true equality test using the two available index comparisons.
def eqWord (i j : Nat) (yes no : Cmd) : Cmd :=
  fork (.le i j) (fork (.le j i) yes no) no

theorem eqHit {i j fee : Nat} {yes no : Cmd} (h : x.index i=x.index j)
    (run : Runs sc u yes x y fee) : Runs sc u (eqWord i j yes no) x y (fee+3) := by
  have l : test x (.le i j) := by simp [test,h]
  have r : test x (.le j i) := by simp [test,h]
  exact (Runs.yes l (Runs.yes r run no) no).mono (by omega)

theorem eqMiss {i j fee : Nat} {yes no : Cmd} (h : x.index i≠x.index j)
    (run : Runs sc u no x y fee) : Runs sc u (eqWord i j yes no) x y (fee+3) := by
  by_cases l : test x (.le i j)
  · have r : ¬test x (.le j i) := by
      change x.index i≤x.index j at l
      change ¬x.index j≤x.index i
      omega
    exact Runs.yes l (Runs.no r run yes) no
  · exact (Runs.no l run (fork (.le j i) yes no)).mono (by omega)

/-- Only four descriptor words: charge address, mark-cell address, and
both endpoint addresses on the role tape.  The mark-cell holds a role
address or zero. Scratch indices 75–82 are borrowed before scan. -/
def load : List Atom :=
  [.mov 75 86,.get 76 75,.inc 75,.get 77 75,.get 78 77,
   .inc 75,.get 79 75,.inc 75,.get 80 75,.get 81 78,.lit 82 1,.lit 77 0]
def deposit (i : Nat) : Cmd := block [.save 87 i]
def confirmRole : Cmd := eqWord 81 82 (deposit 76) (deposit 77)
def chooseRole : Cmd := eqWord 78 79 confirmRole (eqWord 78 80 confirmRole (deposit 77))
def loadCard : Cmd := block load ;;ₚ chooseRole

def charge (x : Ctrl F P) := x.index (x.index 86)
def markPtr (x : Ctrl F P) := x.index (x.index (x.index 86+1))
def edge₁ (x : Ctrl F P) := x.index (x.index 86+2)
def edge₂ (x : Ctrl F P) := x.index (x.index 86+3)
abbrev accepted (x : Ctrl F P) := (markPtr x=edge₁ x ∨ markPtr x=edge₂ x) ∧ x.index (markPtr x)=1

structure CardLoaded (x y : Ctrl F P) : Prop where
  charge : y.index 76=charge x
  zero : y.index 77=0
  markRead : y.index 78=markPtr x
  edge₁ : y.index 79=edge₁ x
  edge₂ : y.index 80=edge₂ x
  role : y.index 81=x.index (markPtr x)
  plus : y.index 82=1
  out : y.index 87=x.index 87
  keep : ∀i,i<75 ∨ 82<i→ y.index i=x.index i
  value : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem loadedCard (rec : 100≤x.index 86)
    (mk : 100≤x.index (x.index 86+1)) (pt : markPtr x<75 ∨ 82<markPtr x) :
    CardLoaded x (after sc x load) := by
  have H (j : Nat) (h : j<75 ∨ 82<j) : j≠75 ∧ j≠76 ∧ j≠77 ∧ j≠78 ∧ j≠79 ∧ j≠80 ∧ j≠81 ∧ j≠82 := by omega
  have R (k : Nat) := H (x.index 86+k) (.inr (by omega))
  have M := H (x.index (x.index 86+1)) (.inr (by omega))
  have D := H (markPtr x) pt
  change _ ≠ 75 ∧ _ ≠ 76 ∧ _ ≠ 77 ∧ _ ≠ 78 ∧ _ ≠ 79 ∧ _ ≠ 80 ∧ _ ≠ 81 ∧ _ ≠ 82 at D
  have Q : x.index (x.index (x.index 86+1)) = markPtr x := rfl
  have R0 := (R 0)
  simp only [Nat.add_zero] at R0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i hi
  all_goals (try simp [load,after,act,setI,put,charge,edge₁,edge₂,R0,R 1,R 2,R 3,M,Q,D,
    show x.index 86+1+1=x.index 86+2 by omega,
    show x.index 86+1+1+1=x.index 86+3 by omega])
  all_goals (first | (have v := H i hi; simp [v]) | (assumption))


theorem depositRun (p : Nat) :
    Runs sc u (deposit p) x (setI x (x.index 87) (x.index p)) 1 :=
  straight sc u x _

theorem chooseRoleRun (h : CardLoaded x y) :
    Runs sc u chooseRole y (setI y (x.index 87) (if accepted x then charge x else 0)) 10 := by
  by_cases k : x.index (markPtr x)=1
  · have hz : y.index 81=y.index 82 := by rw [h.role,h.plus,k]
    have role := eqHit (no:=deposit 77) hz (depositRun (sc:=sc) (u:=u) (x:=y) 76)
    rw [h.out,h.charge] at role
    have code : Runs sc u confirmRole y (setI y (x.index 87) (charge x)) 4 := role
    by_cases l : markPtr x=edge₁ x
    · have yes : y.index 78=y.index 79 := by rw [h.markRead,h.edge₁,l]
      have t := eqHit (no:=eqWord 78 80 confirmRole (deposit 77)) yes code
      rw [ite_eq_left ⟨.inl l,k⟩]
      exact t.mono (by decide)
    have no : y.index 78≠y.index 79 := by rwa [h.markRead,h.edge₁]
    by_cases r : markPtr x=edge₂ x
    · have yes : y.index 78=y.index 80 := by rw [h.markRead,h.edge₂,r]
      have t := eqMiss (yes:=confirmRole) no (eqHit (no:=deposit 77) yes code)
      rw [ite_eq_left ⟨.inr r,k⟩]
      exact t
    have nr : y.index 78≠y.index 80 := by rwa [h.markRead,h.edge₂]
    have t := eqMiss (yes:=confirmRole) no (eqMiss (yes:=confirmRole) nr (depositRun (sc:=sc) (u:=u) (x:=y) 77))
    rw [h.out,h.zero] at t
    rw [ite_eq_right (fun H=>H.1.elim l r)]
    exact t.mono (by decide)
  · have hz : y.index 81≠y.index 82 := by rwa [h.role,h.plus]
    have role := eqMiss (yes:=deposit 76) hz (depositRun (sc:=sc) (u:=u) (x:=y) 77)
    rw [h.out,h.zero] at role
    have code : Runs sc u confirmRole y (setI y (x.index 87) 0) 4 := role
    rw [ite_eq_right (fun H=>k H.2)]
    by_cases l : markPtr x=edge₁ x
    · have yes : y.index 78=y.index 79 := by rw [h.markRead,h.edge₁,l]
      exact (eqHit (no:=eqWord 78 80 confirmRole (deposit 77)) yes code).mono (by decide)
    have no : y.index 78≠y.index 79 := by rwa [h.markRead,h.edge₁]
    by_cases r : markPtr x=edge₂ x
    · have yes : y.index 78=y.index 80 := by rw [h.markRead,h.edge₂,r]
      exact eqMiss (yes:=confirmRole) no (eqHit (no:=deposit 77) yes code)
    have nr : y.index 78≠y.index 80 := by rwa [h.markRead,h.edge₂]
    have t := eqMiss (yes:=confirmRole) no (eqMiss (yes:=confirmRole) nr (depositRun (sc:=sc) (u:=u) (x:=y) 77))
    rw [h.out,h.zero] at t
    exact t.mono (by decide)

theorem loadCardRun (rec : 100≤x.index 86) (_dst : 100≤x.index 87)
    (mk : 100≤x.index (x.index 86+1)) (pt : markPtr x<75 ∨ 82<markPtr x) :
    ∃ y,Runs sc u loadCard x y 22 ∧
      y.index (x.index 87)=(if accepted x then charge x else 0) ∧
      (∀i,i<75 ∨ 82<i→ i≠x.index 87→y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let z := after sc x load
  let out := if accepted x then charge x else 0
  have inv : CardLoaded x z := loadedCard rec mk pt
  refine ⟨setI z (x.index 87) out,(straight sc u x load).seq (chooseRoleRun inv),?_,?_,
    inv.value,inv.field,inv.result⟩
  · simp [setI,put,out]
  · intro i hi apart
    simp [setI,put,apart,inv.keep i hi]

#print axioms loadCardRun

section Book
variable {w : Books P} {a : Desk F P} {mark : Nat→Option Nat} {k n R p dest q : Nat}

def roleAt (n R i : Nat) := PortRole.bank n R+i

/-- The descriptor is a set of physical pointers, not a cached classification.
A mark points directly to the current role word of the marked vertex. -/
structure Card (x : Ctrl F P) (w : Books P) (a : Desk F P) (mark : Nat→Option Nat)
    (n R p q k : Nat) : Prop where
  low : 100≤p
  gap : 100≤PortRole.bank n R
  price : x.index p=q
  markCell : 100≤x.index (p+1)
  marked : x.index (x.index (p+1)) =
    ((mark (a.s.g.block (w.link k).1)).map (roleAt n R)).getD 0
  left : x.index (p+2)=roleAt n R (w.link k).1
  right : x.index (p+3)=roleAt n R (w.link k).2

theorem roleOne (r : ParityGuard.Role) : PortClockShift.code r=1 ↔ r=.plus := by
  cases r <;> decide

theorem Card.ready (h : Card x w a mark n R p q k) (pc : x.index 86=p)
    (ds : x.index 87=dest) (hi : 100≤dest)
    (role : PortRole.Words n R x a) (net : PortChart.Exit.Network u a mark w) :
    ∃ y,Runs sc u loadCard x y 22 ∧
      y.index dest=(if w.falling a mark k then q else 0) ∧
      (∀i,i<75 ∨ 82<i→ i≠dest→y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  have p' : 100≤x.index 86 := pc.symm ▸ h.low
  have d' : 100≤x.index 87 := ds.symm ▸ hi
  have mk : 100≤x.index (x.index 86+1) := by rw [pc];exact h.markCell
  have V : markPtr x = ((mark (a.s.g.block (w.link k).1)).map (roleAt n R)).getD 0 := by
    unfold markPtr
    rw [pc,h.marked]
  have L : edge₁ x=roleAt n R (w.link k).1 := by unfold edge₁;rw [pc,h.left]
  have U : edge₂ x=roleAt n R (w.link k).2 := by unfold edge₂;rw [pc,h.right]
  have fr : markPtr x<75 ∨ 82<markPtr x := by
    rw [V]
    have lo := h.gap
    cases mark (a.s.g.block (w.link k).1) with
    | none => exact .inl (by simp)
    | some i =>
      simp only [Option.map_some,Option.getD_some,roleAt]
      omega
  have price : charge x=q := by unfold charge;rw [pc,h.price]
  obtain ⟨y,run,out,keep,mf,vf,rr⟩ := loadCardRun (sc:=sc) (u:=u) p' d' mk fr
  have check : accepted x ↔ w.falling a mark k=true := by
    unfold Books.falling
    cases e : mark (a.s.g.block (w.link k).1) with
    | none =>
      have h0 : markPtr x=0 := by simp [V,e]
      simp only [accepted,h0,L,U,Bool.false_eq_true,iff_false]
      have gap := h.gap
      unfold roleAt
      omega
    | some i =>
      have valp : markPtr x=roleAt n R i := by simp [V,e]
      have mem := (net.marks _ _ e).1
      have A : x.index (markPtr x)=PortClockShift.code (a.s.g.role i) := valp.symm ▸ role i mem
      unfold accepted
      rw [A]
      simp [valp,L,U,roleOne,roleAt]
  rw [ds,price] at out
  refine ⟨y,run,?_,?_,mf,vf,rr⟩
  · simpa [check] using out
  · simpa [ds] using keep
end Book

#print axioms Card.ready
end PortSignedCap
