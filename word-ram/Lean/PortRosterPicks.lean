import PortRosterSorted
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A resident coordinate stream can select a proper subminor without
touching either matrix data or the currently compacted endpoint records.
Repeated visits are idempotent. Selection does not infer row/column
orientation from visit order. -/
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
variable {r : Roster} {L : List Nat}

def paint (r : Roster) (L : List Nat) : Roster :=
  fun i=>if i∈L then (r i).pick else r i

theorem nil (r : Roster) : paint r []=r := by funext i;simp [paint]

theorem cons (r : Roster) (i : Nat) (L : List Nat) :
    paint r (i::L)=paint (edit r i Slot.pick) L := by
  funext j
  by_cases a : j=i
  · subst j
    cases e : r i <;> simp [paint,edit,e,Slot.pick]
  simp [paint,edit,a]

structure At (t : Table) (u : Input F P) (r : Roster) (i : Nat) (L : List Nat)
    (x : Ctrl F P) : Prop where
  keys : Keys x
  data : Block x.index (queueBase t u+i) L
  ptr : x.index 10=queueBase t u+i
  bank : x.index 12=extent t u
  pos : x.index 15=i
  length : x.index 22=i+L.length
  small : i+L.length≤64*u.n
  bound : PeelArray.bound (64*u.n) L
  encoded : Encoded t u r x

def actOne := block [.get 13 10] ;;ₚ changeAt Slot.pick ;;ₚ block [.lit 11 0,.inc 10,.inc 15]

def scan := loop (.le 22 15) actOne
def cmd (t : Table) := prep t ;;ₚ scan
def tariff (N n : Nat) := (n+1)*fee N

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem actRun (sc : Scalars P) (h : At t u r i (j::L) x) :
    ∃ y, Runs sc u actOne x y (4*(64*u.n)+19) ∧ Safe t u x y ∧
      At t u (edit r j Slot.pick) (i+1) L y := by
  have := bounds t u
  have := (regions t u).bitmap
  have hj := h.bound j List.mem_cons_self
  have hn := h.small
  have len := h.length
  rw [List.length_cons] at hn len
  let a := setI x 13 j
  have g : Runs sc u (block [.get 13 10]) x a 1 := by
    have p := straight sc u x [.get 13 10]
    simp only [after,act,h.ptr,h.data.1] at p;exact p
  have ak : Keys a := ⟨h.keys.zero,h.keys.one,h.keys.two,h.keys.three⟩
  have ea : Encoded t u r a :=
    h.encoded.scratch ⟨fun k l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  obtain ⟨b,q,w,d⟩ := changeRun sc Slot.pick ea ak h.bank (j:=j) rfl hj
  let c := after sc b [.lit 11 0,.inc 10,.inc 15]
  have last : Runs sc u (block [.lit 11 0,.inc 10,.inc 15]) b c 3 := straight sc u b _
  have p : Safe t u x c := by
    refine ⟨?_,w.field,w.val,w.res⟩
    intro k l m
    have ne : k≠extent t u+j := by omega
    have fixed := w.same k (by omega) (by omega) (by omega) ne
    simp only [c,after,act,key,if_neg (show k≠10 by omega),if_neg (show k≠11 by omega),
      if_neg (show k≠15 by omega),fixed]
    exact set_ne _ _ (by omega)
  have low (k : Nat) (hk : k≤18) (d1 : k≠11) (d2 : k≠13) : b.index k=x.index k :=
    (w.same k d1 (by omega) (by omega) (by omega)).trans (set_ne _ _ d2)
  have cur : b.index 10=queueBase t u+i := (low _ (by decide) (by decide) (by decide)).trans h.ptr
  have pos : b.index 15=i := (low _ (by decide) (by decide) (by decide)).trans h.pos
  have keys : Keys c :=
    ⟨rfl,(low 16 (by decide) (by decide) (by decide)).trans h.keys.one,
      (low 17 (by decide) (by decide) (by decide)).trans h.keys.two,
      (low 18 (by decide) (by decide) (by decide)).trans h.keys.three⟩
  have enc : Encoded t u (edit r j Slot.pick) c := by
    apply d.scratch
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k l
    simp only [c,after,act,key,if_neg (show k≠10 by omega),if_neg (show k≠11 by omega),
      if_neg (show k≠15 by omega)]
  refine ⟨c,(g.seq (q.seq last)).mono (by omega),p,keys,?_,?_,
    (low 12 (by decide) (by decide) (by decide)).trans h.bank,
    congrArg (·+1) pos,?_,by omega,h.bound.tail,enc⟩
  · rw [←Nat.add_assoc]
    exact h.data.2.copy (fun k l m=>p.bank k (by omega) (by omega))
  · exact (congrArg (·+1) cur).trans (Nat.add_assoc _ _ _)
  rw [p.frame.arg (by decide) (by decide),len];omega

theorem scanRun (sc : Scalars P) (h : At t u r i L x) :
    ∃ y, Runs sc u scan x y (L.length*(4*(64*u.n)+21)+1) ∧ Safe t u x y ∧
      Encoded t u (paint r L) y := by
  induction L generalizing i r x with
  | nil =>
    have e : test x (.le 22 15) := by rw [test,h.length,h.pos];simp
    rw [nil r]
    exact ⟨x,(Runs.stop sc u e actOne).mono (by simp),⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩,h.encoded⟩
  | cons j L ih =>
    have e : ¬test x (.le 22 15) := by rw [test,h.length,h.pos,List.length_cons];omega
    obtain ⟨w,p,a,b⟩ := actRun sc h
    obtain ⟨y,q,c,d⟩ := ih b
    rw [cons r j L]
    exact ⟨y,(Runs.again e p q).mono (by rw [List.length_cons,Nat.succ_mul L.length];omega),a.trans c,d⟩

theorem run (sc : Scalars P) (h : Layout t u x) (e : Encoded t u r x)
    (data : Block x.index (queueBase t u) L) (length : x.index 22=L.length)
    (small : L.length≤64*u.n) (lim : bound (64*u.n) L) :
    ∃ y, Runs sc u (cmd t) x y (tariff (64*u.n) L.length) ∧ Safe t u x y ∧
      Encoded t u (paint r L) y := by
  obtain ⟨v,p,f,k⟩ := prepRun sc h
  have := bounds t u
  have a : Safe t u x v := ⟨fun _ l _=>f.same _ l,f.field,f.val,f.res⟩
  have ready : At t u r 0 L v :=
    ⟨k.toKeys,data.copy (fun j l _=>f.same j (by omega)),k.left,k.memory,k.cursor,
      (f.same 22 (by decide)).trans (by rw [length,Nat.zero_add]),by omega,lim,e.scratch f⟩
  obtain ⟨y,q,b,d⟩ := scanRun sc ready
  have high := Nat.mul_le_mul_left L.length (show 4*(64*u.n)+21≤fee (64*u.n) by unfold fee;omega)
  exact ⟨y,(p.seq q).mono (by unfold tariff;rw [Nat.succ_mul L.length];unfold fee at *;omega),a.trans b,d⟩

#print axioms actRun
#print axioms scanRun
#print axioms run
end Picks
end PortRoster
