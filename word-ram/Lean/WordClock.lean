import WordOrbit
/-! Shared clock for the *actual* signed tick. All live raw prices,
all true depths (including hidden points), and the stored (possibly
shadow) sender heights use one and the same clock increment. -/
namespace WordOrbit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open ParityShieldPort (depth)
open ParityProgressWitness (height)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s : Frontline F P} {w : Books P} {i j k d : Nat} {C δ : Lex P}

def raw (s : Frontline F P) (i : Nat) : Role :=
  match s.mark (s.desk.s.g.block i) with
  | none => s.desk.s.g.role i
  | some d => if i=d then s.desk.s.g.role d else .idle

def inner (s : Frontline F P) (i : Nat) : Role :=
  match s.mark (s.desk.s.g.block i) with
  | none => .idle
  | some d => if i=d then .idle else s.desk.s.g.role d

def depthAt (w : Books P) (i : Nat) := depth w.sets w.q w.cs i
def shifted (s : Frontline F P) (w : Books P) (δ : Lex P) := w.tick s.desk s.mark δ

theorem rawTick (s : Frontline F P) (w : Books P) (i : Nat) (δ : Lex P) :
    (shifted s w δ).p i=move (raw s i) (w.p i) δ := by
  rw [Pulse.shift0]
  simp only [shifted,Books.tick,velocity,raw]
  cases h : s.mark (s.desk.s.g.block i) with
  | none => rfl
  | some d => by_cases e : i=d <;> simp [e,move]

theorem depthTick (st : Station sc u s w) (axis : i∈s.desk.shelf.axes) (δ : Lex P) :
    depthAt (shifted s w δ) i = move (inner s i) (depthAt w i) δ := by
  have p := st.ports
  have net := st.escrow.toNetwork
  let z := shifted s w δ
  change depth w.sets z.q w.cs i = move (inner s i) (depth w.sets w.q w.cs i) δ
  rw [Pulse.amount_depth,Pulse.amount_depth]
  cases key : s.mark (s.desk.s.g.block i) with
  | none =>
    have eq : ∀ r∈w.cs,w.sets r i=true → z.q r=w.q r :=
      fun _ m on=>False.elim (Bool.false_ne_true ((p.unmarked net key m).symm.trans on))
    rw [Pulse.amount_eq eq]
    simp [inner,key,move]
  | some d =>
    obtain ⟨l,m,mask,changeQ,static⟩ := p.owner net key δ
    have eq : ∀ r∈w.cs,r≠l→w.sets r i=true→z.q r=w.q r :=
      fun _ mr ne on=>static _ mr ne (net.atKey mr on)
    rw [Pulse.amount_one net.unique m eq changeQ]
    have bit : w.sets l i=decide (i≠d) := Bool.eq_iff_iff.mpr (by simp [(mask i axis)])
    rw [bit]
    by_cases e : i=d
    · simp [inner,e,move] <;> grind
    simp only [inner,key,ite_eq_right e,decide_eq_true e,ite_true]
    exact (Pulse.shift0 _ _ _).symm

def anchor (r : Role) (v C : Lex P) := v-move r 0 C
def read (r : Role) (A C : Lex P) := A+move r 0 C

theorem across (r : Role) (v C δ : Lex P) :
    read r (anchor r v C) (C+δ)=move r v δ := by
  cases r <;> simp only [anchor,read,move] <;> grind

theorem clock (st : Station sc u s w) (axis : i∈s.desk.shelf.axes) (C δ : Lex P) :
    let z := shifted s w δ
    let h := s.desk.s.g
    read (raw s i) (anchor (raw s i) (w.p i) C) (C+δ)=z.p i ∧
    read (inner s i) (anchor (inner s i) (depthAt w i) C) (C+δ)=depthAt z i ∧
    read (h.role i) (anchor (h.role i) (h.h i) C) (C+δ)=(s.shift δ).desk.s.g.h i := by
  exact ⟨(across _ _ _ _).trans (rawTick _ _ _ _).symm,
    (across _ _ _ _).trans (depthTick st axis δ).symm,across _ _ _ _⟩

theorem tiny (st : Station sc u s w) (k : Nat) :
    ∃ points : List Nat, points.length≤2 ∧
      ∀ i∈s.desk.shelf.axes,s.desk.s.g.block i=k → raw s i ≠ .idle → i∈points := by
  by_cases h : ∃ i, i∈s.desk.shelf.axes ∧ s.desk.s.g.block i=k
  · obtain ⟨i,mi,rfl⟩:=h
    cases p : s.mark (s.desk.s.g.block i) with
    | none =>
      obtain ⟨e,_,g⟩ := st.plain.tiny i mi p
      exact ⟨[e.1,e.2],by simp,fun j mj q _=>by simpa using (g j mj).mp q⟩
    | some d =>
      refine ⟨[d],by simp,?_⟩
      intro j _ eq live
      simp only [raw,eq,p] at live
      simp;split at live <;> grind
  exact ⟨[],by simp,fun i mi hk _ => False.elim (h ⟨i,mi,hk⟩)⟩

#print axioms clock
#print axioms tiny
end WordOrbit
