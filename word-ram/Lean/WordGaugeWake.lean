import WordGaugeActive
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

open WordOrbit.Address (axes)
open WordOrbit.Packed (Dense)
def fill (r : Reg) (v : Nat) := Cmd.loop .inner (.reg r) (.store .gram (lit 8) (lit 3) (.reg .inner) (lit v))
def start : Cmd := .both (fill .width 0) (fill .terms 1)

theorem markAll (c : Const ρ) (l : atReg ρ R n) (room : Small b N) (v : Nat) (bit : v≤1) :
    ∃out, Exec h ρ (fill R v) out (4+n*(17+7+1+(1+2*v)+1+3)) ∧ Frame h out 8 3 ∧
     ∀i<N,get out .gram 8 3 i=if i<n then (v:Int) else get h .gram 8 3 i := by
  apply GaugeClass.loop l (fun j y=>Frame h y 8 3 ∧
    ∀i<N,get y .gram 8 3 i=if i<j then (v:Int) else get h .gram 8 3 i)
    ⟨.id, by simp⟩
  intro i mi y a
  have cc : Const (bind ρ .inner i):=⟨c.one,c.neg,c.space⟩
  have si:=l.small.down (Nat.le_of_lt mi)
  have sv : Fits b (v:Int):=c.fits (by omega)
  refine ⟨_,.store (cc.literal _ (by decide)) (cc.literal _ (by decide)) (var_read (one_bound si))
    (cc.literal _ (by omega)),a.1.put _ _,?_⟩
  intro j mj
  rw [read_put _ _ _ (c.space.down (by decide)) (c.space.down (by decide))
    (room.down (Nat.le_of_lt mj)) _ _ _ sv,a.2 _ mj]
  grind

theorem wake (a : Ready sc u x) (d : Dense (span u) x.book) (c : Copy ρ N x) :
    ∃out, Exec h ρ start out (4+N*30+(4+(axes x).length*32)) ∧
     Frame h out 8 3 ∧ Present out N (axes x) := by
  obtain ⟨q,e,f,zero⟩:=markAll (h:=h) c.toConst c.cap c.cap.small 0 (by decide)
  obtain ⟨z,r,g,one⟩:=markAll (h:=q) c.toConst c.used c.cap.small 1 (by decide)
  refine ⟨_,.both e r,f.trans g,?_⟩
  intro i mi
  simp only [one _ mi,zero _ mi,ite_eq_left mi,dense a d,Int.natCast_zero,Int.natCast_one]

#print axioms wake
end WordRAM.Native.Low32.Chrono
