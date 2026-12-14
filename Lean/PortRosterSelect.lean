import PortRosterPicks
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Selection from a *single* physical visit list. Its order need
not be row/column grouped or even duplicate-free. Prior selections
are erased first; both the global roles and the input list survive. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

namespace Picks
open Merge (Safe)
open PeelArray (Block bound)
variable {r : Roster} {L S T : List Nat}

def selected (r : Roster) (L : List Nat) := paint (fun i=>(r i).clear) L

theorem all (v : Shows N r false R C) (L : List Nat) :
    Shows N (selected r L) false R C := by
  constructor
  · intro i hi;rw [←v.rows i hi]
    by_cases m : i∈L <;> cases e : r i <;>
      simp [selected,paint,e,m,Slot.rows,Slot.pick,Slot.clear]
  intro i hi;rw [←v.cols i hi]
  by_cases m : i∈L <;> cases e : r i <;>
    simp [selected,paint,e,m,Slot.cols,Slot.pick,Slot.clear]

theorem proper (v : Shows N r false R C) (left : S⊆R) (right : T⊆C)
    (walk : ∀ i, i∈L ↔ i∈S ∨ i∈T) : Shows N (selected r L) true S T := by
  have disjoint (i : Nat) (hi : i<N) (l : i∈R) (c : i∈C) : False := by
    have a := (v.rows i hi).mpr l
    have b := (v.cols i hi).mpr c
    cases e : r i <;> simp [e,Slot.rows,Slot.cols] at a b
  constructor
  · intro i hi
    have eq : Slot.rows true (selected r L i)=true ↔ Slot.rows false (r i)=true ∧ i∈L := by
      by_cases m : i∈L <;> cases e : r i <;>
        simp [selected,paint,e,m,Slot.rows,Slot.pick,Slot.clear]
    rw [eq,v.rows i hi,walk]
    exact ⟨fun h=>h.2.elim id (fun p=>False.elim (disjoint i hi h.1 (right p))),
      fun h=>⟨left h,.inl h⟩⟩
  intro i hi
  have eq : Slot.cols true (selected r L i)=true ↔ Slot.cols false (r i)=true ∧ i∈L := by
    by_cases m : i∈L <;> cases e : r i <;>
      simp [selected,paint,e,m,Slot.cols,Slot.pick,Slot.clear]
  rw [eq,v.cols i hi,walk]
  exact ⟨fun h=>h.2.elim (fun p=>False.elim (disjoint i hi (left p) h.1)) id,
    fun h=>⟨right h,.inr h⟩⟩

def load (t : Table) := sweep t .clear ;;ₚ cmd t
def cost (N n : Nat) := fee N + tariff N n

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem reset (sc : Scalars P) (h : Layout t u x) (e : Encoded t u r x) :
    ∃ y, Runs sc u (sweep t .clear) x y (fee (64*u.n)) ∧ Safe t u x y ∧
      Encoded t u (fun i=>(r i).clear) y := by
  obtain ⟨y,p,f,g⟩ := sweepRun sc h .clear
  refine ⟨y,p,⟨?_,f.field,f.val,f.res⟩,?_⟩
  · intro k hk he
    by_cases b : k<queueBase t u ∨ positions t u≤k
    · exact f.same k hk b he
    have := (regions t u).bitmap
    by_cases a : k<queueBase t u+64*u.n
    · let i := k-queueBase t u
      have u1 : i<64*u.n := by unfold i;omega
      have u2 : k=queueBase t u+i := by unfold i;omega
      rw [u2]
      exact congrArg Word.left (g i u1)
    let i := k-(queueBase t u+64*u.n)
    have u1 : i<64*u.n := by unfold i;omega
    have u2 : k=queueBase t u+64*u.n+i := by unfold i;omega
    rw [u2]
    exact congrArg Word.right (g i u1)
  intro i hi
  have w := congrArg Word.slot (g i hi)
  change y.index (extent t u+i)=(Slot.ofCode (x.index (extent t u+i))).clear.code at w
  rw [w,e i hi,Slot.decode]

theorem loadRun (sc : Scalars P) (h : Layout t u x) (e : Encoded t u r x)
    (data : Block x.index (queueBase t u) L) (length : x.index 22=L.length)
    (small : L.length≤64*u.n) (lim : bound (64*u.n) L) :
    ∃ y, Runs sc u (load t) x y (cost (64*u.n) L.length) ∧ Safe t u x y ∧
      Encoded t u (selected r L) y := by
  obtain ⟨v,p,g,k⟩ := reset sc h e
  have edge := (regions t u).bitmap
  have a : Block v.index (queueBase t u) L :=
    data.copy (fun _ l b=>g.bank _ l (by omega))
  obtain ⟨y,q,f,d⟩ := run sc (g.frame.layout h) k a
    ((g.frame.arg (by decide) (by decide)).trans length) small lim
  exact ⟨y,p.seq q,g.trans f,d⟩

theorem path (sc : Scalars P) (h : Layout t u x) (e : Encoded t u r x)
    (v : Shows (64*u.n) r false R C) (left : S⊆R) (right : T⊆C)
    (walk : L.Perm (S++T)) (distinct : L.Nodup)
    (data : Block x.index (queueBase t u) L) (length : x.index 22=L.length)
    (lim : bound (64*u.n) L) :
    ∃ y, Runs sc u (load t) x y (cost (64*u.n) L.length) ∧ Safe t u x y ∧
      Encoded t u (selected r L) y ∧ Shows (64*u.n) (selected r L) false R C ∧
      Shows (64*u.n) (selected r L) true S T := by
  have len := FiveScanCost.capacity (xs:=L) distinct
    (show ∀ i, i∈L → i∈List.range (64*u.n) from fun i hi=>List.mem_range.mpr (lim i hi))
  rw [List.length_range] at len
  obtain ⟨y,p,g,k⟩ := loadRun sc h e data length len lim
  exact ⟨y,p,g,k,all v L,proper v left right (fun _=>walk.mem_iff.trans List.mem_append)⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem paid (hn : 0<u.n) (n : Nat) :
    cost (64*u.n) n≤(n+2)*(129*((64*u.n)*FiveBound.width u.n)) := by
  unfold cost tariff
  have hi := Nat.mul_le_mul_left (n+2) (price hn)
  rw [Nat.succ_mul (n+1)] at hi
  rw [Nat.add_comm (fee _)]
  exact hi

#print axioms all
#print axioms proper
#print axioms path
#print axioms paid
end Picks
end PortRoster
