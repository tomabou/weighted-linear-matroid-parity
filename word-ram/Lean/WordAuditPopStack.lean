import WordAuditCompact
namespace WordAudit.Nest
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen (tip)
open Reopen.Gauge (Docket)
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Ingest (dir bit)
open WordWide (lit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
variable {P:Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {w:Books P} {i j k l n b m d p q r N:Nat} {xs ys:List Nat}
    {ρ:Env b} {h a y s t:Mem b} {z:Int}


open Ordinary Flat.Freeze
open Probe (index Lines)
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {f pc src:Nat} {C:Codec F f}
    {I:InputROM b f} {S:File b} {σ:Ordinary.State b f} {prog:List Code}


def decSlot:=Expr.add keyAt (.reg .scale)
def popSlot:=Expr.load .gram (lit 8) (lit 23) decSlot
def eraseSlot:=Cmd.store .gram (lit 8) (lit 24) .zero decSlot

theorem decEval (u:Output h (xs++[j])) (c:Const ρ):Eval h ρ decSlot xs.length 70:=by
  have eq:((xs++[j]).length:Int)+(-1)=xs.length:=by simp
  rw [←eq]
  exact .add (keyRead u c) (var_read c.neg) (eq.symm ▸ nat_fits (u.sm.down (by simp)))

theorem popEval (u:Output h (xs++[j])) (c:Const ρ):Eval h ρ popSlot j 135:=by
  rw [←u.values xs.length j (by simp)]
  exact .load (c.literal 8 (by decide)) (c.literal 23 (by decide)) (decEval u c)

theorem eraseEval (u:Output h (xs++[j])) (c:Const ρ) :
    ∃y,Exec h ρ eraseSlot y 138 ∧ Kept h y ∧ Output y xs ∧ get y .gram 8 23 xs.length=j ∧
      ∀i,get y .gram 8 22 i=get h .gram 8 22 i:=by
  have v:=decEval u c
  refine ⟨_,.store (c.literal 8 (by decide)) (c.literal 24 (by decide)) zero_read v,
    save _ _ (by decide) (by decide), ⟨written (c.space.down (by decide)) (c.space.down (by decide))
      small_zero v.fits,?_⟩,?_,?_⟩
  · intro i t eq
    rw [outside 24 0 _ 8 (c.space.down (by decide)) 23 (c.space.down (by decide)) (by decide)]
    exact u.values i t (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).choose,eq])
  · rw [outside 24 0 _ 8 (c.space.down (by decide)) 23 (c.space.down (by decide)) (by decide)]
    exact u.values _ _ (by simp)
  exact outside _ _ _ 8 (c.space.down (by decide)) 22 (c.space.down (by decide)) (by decide)

#print axioms eraseEval
end WordAudit.Nest
