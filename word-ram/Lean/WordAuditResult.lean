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



variable {stop:Nat}

def backSlot:=Expr.load .gram (lit 8) (lit 23) keyAt
def payload (flag:Bool):Expr:=if flag then Expr.add (.reg .ti) (.reg .labels) else Expr.zero
def flush (flag:Bool):=Cmd.store .gram (lit 8) (lit 22) backSlot (payload flag)

def encode (r:Option Nat):Nat:=(r.map (·+1)).getD 0
structure Result (h a:Mem b) (j:Nat) (r:Option Nat) : Prop extends Kept h a where
  now:get a .gram 8 22 j=encode r
  prior:∀i,Small b i→i≠j→get a .gram 8 22 i=get h .gram 8 22 i

variable {r₀:Option Nat}
theorem flush_ok (out:Output h xs) (last:get h .gram 8 23 xs.length=j)
    (c:Const ρ) (amount:∀i,r₀=some i→atReg ρ .ti i) (small:Small b (encode r₀)) :
    ∃a q,Exec h ρ (flush r₀.isSome) a q ∧ q≤199 ∧ Result h a j r₀ ∧ Output a xs:=by
  have read:Eval h ρ backSlot j 133:=by
    rw [←last]
    exact .load (c.literal 8 (by decide)) (c.literal 23 (by decide)) (keyRead out c)
  obtain ⟨v,data,bound⟩:∃v,Eval h ρ (payload r₀.isSome) (encode r₀) v ∧ v≤3:=by
    cases r₀ with
    | none => exact ⟨_,zero_read,by decide⟩
    | some i =>
      change ∃v,Eval h ρ (.add (.reg .ti) (.reg .labels)) ((i+1:Nat):Int) v ∧ _
      rw [Int.natCast_add,Int.natCast_one]
      exact ⟨_,.add (var_read (amount i rfl)) (var_read c.one) (by
        simpa [encode] using nat_fits small),by decide⟩
  let a:=put h .gram 8 22 j (encode r₀)
  have m:Through h a:=⟨save _ _ (by decide) (by decide),outside _ _ _⟩
  refine ⟨a,_,.store (c.literal 8 (by decide)) (c.literal 22 (by decide)) read data,
    by omega,⟨m.toKept,written (c.space.down (by decide)) (c.space.down (by decide)) read.fits data.fits,
      ?_⟩,out.pass c m⟩
  intro i si ne
  unfold a
  rw [read_put _ _ _ (c.space.down (by decide)) (c.space.down (by decide)) si _ _ _ data.fits,
    ite_eq_right (by omega)]

#print axioms flush_ok
end WordAudit.Nest
