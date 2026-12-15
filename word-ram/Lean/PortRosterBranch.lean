import PortRosterAddress
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A bounded static case split on a resident slot word. No array
access is compiled into an oracle predicate or a literal input value. -/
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

def choose (f : Slot → Cmd) :=
  fork (.le 19 11) (f .off) (fork (.le 19 16) (f .row)
    (fork (.le 19 17) (f .col) (fork (.le 19 18) (f .chosenRow) (f .chosenCol))))

structure Word where
  slot : Nat
  left : Nat
  right : Nat

def seed (a b : Nat) : Slot := if a=0 then if b=0 then .off else .col else .row

inductive Mode where
  | seed
  | project (picked : Bool)
  | clear

def changeWord (m : Mode) (w : Word) : Word :=
  match m with
  | .seed => {w with slot := (seed w.left w.right).code}
  | .project picked =>
      let s := Slot.ofCode w.slot
      {w with left := (Slot.rows picked s).toNat, right := (Slot.cols picked s).toNat}
  | .clear => {w with slot := (Slot.ofCode w.slot).clear.code}

def out (s : Slot) := block [.lit 19 s.code]
def bits (picked : Bool) (s : Slot) :=
  block [.lit 20 (Slot.rows picked s).toNat,.lit 21 (Slot.cols picked s).toNat]

def compute : Mode → Cmd
  | .seed => fork (.le 20 11) (fork (.le 21 11) (out .off) (out .col)) (out .row)
  | .project picked => choose (bits picked)
  | .clear => choose (fun s=>out s.clear)

def word (x : Ctrl F P) : Word := ⟨x.index 19,x.index 20,x.index 21⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem chooseRun {f : Slot → Cmd} (k : Keys x)
    (run : Runs sc u (f (Slot.ofCode (x.index 19))) x y i) :
    Runs sc u (choose f) x y (i+8) := by
  generalize e : x.index 19=j at run
  have a := k.zero
  have b := k.one
  have c := k.two
  have d := k.three
  by_cases j0 : j=0
  · rw [j0] at run
    exact (Runs.yes (d:=.le 19 11) (by rw [test];omega) run _).mono (by omega)
  have h0 : ¬test x (.le 19 11) := by rw [test];omega
  by_cases j1 : j=1
  · rw [j1] at run
    exact (Runs.no h0 (Runs.yes (d:=.le 19 16) (by rw [test];omega) run _) _).mono (by omega)
  have h1 : ¬test x (.le 19 16) := by rw [test];omega
  by_cases j2 : j=2
  · rw [j2] at run
    exact (Runs.no h0 (Runs.no h1 (Runs.yes (d:=.le 19 17) (by rw [test];omega) run _) _) _).mono (by omega)
  have h2 : ¬test x (.le 19 17) := by rw [test];omega
  by_cases j3 : j=3
  · rw [j3] at run
    exact (Runs.no h0 (Runs.no h1 (Runs.no h2
      (Runs.yes (d:=.le 19 18) (by rw [test];omega) run _) _) _) _).mono (by omega)
  have h3 : ¬test x (.le 19 18) := by rw [test];omega
  have big : Slot.ofCode j = .chosenCol := by
    rw [show j=j-4+4 by omega];rfl
  rw [big] at run
  exact Runs.no h0 (Runs.no h1 (Runs.no h2 (Runs.no h3 run _) _) _) _

theorem seedRun (sc : Scalars P) (u : Input F P) (k : Keys x) :
    Runs sc u (compute .seed) x (setI x 19 (seed (x.index 20) (x.index 21)).code) 5 := by
  have a := k.zero
  by_cases h : x.index 20=0
  · have g : test x (.le 20 11) := by rw [test];omega
    by_cases b : x.index 21=0
    · rw [seed,if_pos h,if_pos b]
      exact (Runs.yes g (Runs.yes (d:=.le 21 11) (by rw [test];omega)
        (straight sc u x [.lit 19 Slot.off.code]) _) _).mono (by decide)
    rw [seed,if_pos h,if_neg b]
    exact (Runs.yes g (Runs.no (d:=.le 21 11) (by rw [test];omega)
      (straight sc u x [.lit 19 Slot.col.code]) _) _).mono (by decide)
  rw [seed,if_neg h]
  exact (Runs.no (d:=.le 20 11) (by rw [test];omega)
    (straight sc u x [.lit 19 Slot.row.code]) _).mono (by decide)

theorem calcRun (sc : Scalars P) (u : Input F P) (m : Mode) (k : Keys x) :
    ∃ y, Runs sc u (compute m) x y 10 ∧ Untouched x y 19 21 ∧ word y=changeWord m (word x) := by
  cases m with
  | seed =>
    refine ⟨_,(seedRun sc u k).mono (by decide),⟨?_,rfl,rfl,rfl⟩,rfl⟩
    intro i hi;exact set_ne _ _ (by omega)
  | project picked =>
    let s := Slot.ofCode (x.index 19)
    have r := straight sc u x [.lit 20 (Slot.rows picked s).toNat,.lit 21 (Slot.cols picked s).toNat]
    refine ⟨_,chooseRun (f:=bits picked) k r,⟨?_,rfl,rfl,rfl⟩,rfl⟩
    intro i hi
    simp only [after,act,key,if_neg (show i≠20 by omega),if_neg (show i≠21 by omega)]
  | clear =>
    have r := straight sc u x [.lit 19 (Slot.ofCode (x.index 19)).clear.code]
    refine ⟨_,(chooseRun (f:=fun s=>out s.clear) k r).mono (by change 1+8≤10;decide),⟨?_,rfl,rfl,rfl⟩,rfl⟩
    intro i hi;exact set_ne _ _ (by omega)

#print axioms chooseRun
#print axioms calcRun
end PortRoster
