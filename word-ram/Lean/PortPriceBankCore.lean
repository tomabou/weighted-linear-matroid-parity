import PortChartConfig

/-! Relocatable licensed-price arithmetic for the actual signed price
bank. Lex comparisons and each component operation are real ParityCode
instructions; no comparison of a ghost Lex value occurs at runtime. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)

structure At where
  main : Adr
  aux : Adr

def regs (a : Nat) : At := ⟨.reg a,.reg (a+1)⟩
def ptrs (a b : Nat) : At := ⟨.ptr a,.ptr b⟩
def read (x : Ctrl F P) (p : At) : Lex P :=
  ⟨x.value (p.main.atReg x.index),x.value (p.aux.atReg x.index)⟩

def lex (a b : At) (yes no : Cmd) :=
  fork (.cost b.main a.main)
    (fork (.cost a.main b.main) (fork (.cost a.aux b.aux) yes no) no) yes

def sub (d a b : At) : List Atom :=
  [.subW d.main a.main b.main,.subW d.aux a.aux b.aux]
def add (d a b : At) : List Atom :=
  [.addW d.main a.main b.main,.addW d.aux a.aux b.aux]
def half (d a : At) : List Atom := [.half d.main a.main,.half d.aux a.aux]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P} {p : At} {L R : Cmd} {k : Nat}

omit [Std.IsLinearOrder P] in
theorem yes {a b : At} (h : read x a≤read x b) (s : Runs sc u L x y k) :
    Runs sc u (lex a b L R) x y (k+6) := by
  change x.value (a.main.atReg x.index) ≤ x.value (b.main.atReg x.index) ∧
    (x.value (b.main.atReg x.index) ≤ x.value (a.main.atReg x.index) →
      x.value (a.aux.atReg x.index) ≤ x.value (b.aux.atReg x.index)) at h
  by_cases e : test x (.cost b.main a.main)
  · exact ((Runs.yes e (Runs.yes (d:=.cost a.main b.main) h.1 (Runs.yes (d:=.cost a.aux b.aux) (h.2 e) s R) R) L)).mono (by omega)
  · exact (Runs.no e s _).mono (by omega)

theorem no {a b : At} (h : ¬read x a≤read x b) (s : Runs sc u R x y k) :
    Runs sc u (lex a b L R) x y (k+6) := by
  change ¬(x.value (a.main.atReg x.index) ≤ x.value (b.main.atReg x.index) ∧
    (x.value (b.main.atReg x.index) ≤ x.value (a.main.atReg x.index) →
      x.value (a.aux.atReg x.index) ≤ x.value (b.aux.atReg x.index))) at h
  by_cases e : test x (.cost a.main b.main)
  · have rev : test x (.cost b.main a.main) := Classical.byContradiction (fun ne =>
      h ⟨e,fun ha => False.elim (ne ha)⟩)
    have bad : ¬test x (.cost a.aux b.aux) := fun f => h ⟨e,fun _ => f⟩
    exact ((Runs.yes rev (Runs.yes e (Runs.no bad s L) R) L)).mono (by omega)
  · have rev : test x (.cost b.main a.main) := by
      change x.value (a.main.atReg x.index) ≤ x.value (b.main.atReg x.index) → False at e
      exact (Std.le_total (a:=x.value (a.main.atReg x.index)) (b:=x.value (b.main.atReg x.index))).resolve_left e
    exact (Runs.yes rev (Runs.no e s _) L).mono (by omega)

end PortChart.PriceBank
