import WordAuditTabs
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


def keyAt:=Expr.load .gram (lit 8) (lit 24) .zero
def record:=Cmd.store .gram (lit 8) (lit 23) keyAt current
def inc:=Cmd.store .gram (lit 8) (lit 24) .zero (.add keyAt (.reg .labels))
def entry:=Cmd.both record inc

structure Output (h:Mem b) (ls:List Nat):Prop where
  count:get h .gram 8 24 0=ls.length
  values:∀i j:Nat,ls[i]?=some j→get h .gram 8 23 i=j

theorem Output.sm (u:Output h xs):Small b xs.length:=by
  have ok:Fits b xs.length:=by rw [←u.count];exact Subtype.property _
  exact ok

theorem Output.pass (u:Output h xs) (c:Const ρ) (keep:Through h a) :Output a xs:=
  ⟨(keep.frame 8 (c.space.down (by decide)) 24 (c.space.down (by decide)) (by decide) 0).trans u.count,
   fun i j hit=>(keep.frame 8 (c.space.down (by decide)) 23 (c.space.down (by decide))
      (by decide) _).trans (u.values _ _ hit)⟩

theorem keyRead (u:Output h xs) (c:Const ρ):Eval h ρ keyAt xs.length 68:=by
  rw [←u.count]
  exact .load (c.literal 8 (by decide)) (c.literal 24 (by decide)) zero_read

theorem recording (u:Output h xs) (c:Const ρ) (slot:Eval h ρ current j 36)
    (capacity:Small b (xs.length+1)) :
    ∃y,Exec h ρ entry y (169+138) ∧ Kept h y ∧ Output y (xs++[j]) ∧
      ∀i,get y .gram 8 22 i=get h .gram 8 22 i:=by
  let A:=put h .gram 8 23 xs.length j
  have run:Exec h ρ record A 169:=
    .store (c.literal 8 (by decide)) (c.literal 23 (by decide)) (keyRead u c) slot
  have hold (i:Nat)(s:Small b i)(ne:i≠23)(p:Nat):get A .gram 8 i p=get h .gram 8 i p:=
    outside _ _ _ 8 (c.space.down (by decide)) _ s (by omega) _
  have now:get A .gram 8 24 0=xs.length:=(hold _ (c.space.down (by decide)) (by decide) _).trans u.count
  have cap:Eval A ρ keyAt xs.length 68:=by
    rw [←now];exact .load (c.literal 8 (by decide)) (c.literal 24 (by decide)) zero_read
  have more:Eval A ρ (.add keyAt (.reg .labels)) (xs.length+1:Nat) 70:=by
    rw [Int.natCast_add,Int.natCast_one]
    exact .add cap (var_read c.one) (by simpa using nat_fits capacity)
  let B:=put A .gram 8 24 0 (xs.length+1:Nat)
  have next:Exec A ρ inc B 138:=
    .store (c.literal 8 (by decide)) (c.literal 24 (by decide)) zero_read more
  have rest (i:Nat)(s:Small b i)(ne:i≠24)(p:Nat):get B .gram 8 i p=get A .gram 8 i p:=
    outside _ _ _ 8 (c.space.down (by decide)) _ s (by omega) _
  refine ⟨_,.both run next,(save _ _ (by decide) (by decide)).trans (save _ _ (by decide) (by decide)),
    ⟨?_,?_⟩,fun i=>(rest _ (c.space.down (by decide)) (by decide) i).trans
      (hold _ (c.space.down (by decide)) (by decide) i)⟩
  · rw [List.length_append,List.length_singleton]
    exact written (c.space.down (by decide)) (c.space.down (by decide)) small_zero more.fits
  intro i v eq
  rw [rest _ (c.space.down (by decide)) (by decide)]
  by_cases lt:i<xs.length
  · rw [List.getElem?_append_left lt] at eq
    unfold A
    rw [read_put _ _ _ (c.space.down (by decide)) (c.space.down (by decide))
      (u.sm.down (Nat.le_of_lt lt)) _ _ _ slot.fits,ite_eq_right (by omega)]
    exact u.values _ _ eq
  rw [List.getElem?_append_right (by omega)] at eq
  have le:i-xs.length<1:=(List.getElem?_eq_some_iff.mp eq).choose
  have pos:i=xs.length:=by omega
  subst i
  simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at eq
  subst v
  exact written (c.space.down (by decide)) (c.space.down (by decide)) u.sm slot.fits

#print axioms recording
end WordAudit.Nest
