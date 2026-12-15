import WordGaugeBalanced
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

/-- The signed companion pass executes precisely the extant Low32 tape.
No auxiliary labels or Gram handles are generated. -/
def limb (e : Expr) : Expr := .load .gram (lit 24) e .zero
def merge : Cmd := .store .gram (lit 24) slot .zero
  (.add (limb first) (.mul sign (limb second)))
def batch : Cmd := .loop .old (.reg .ti) merge

structure Safe (ρ : Env b) (r a B : Nat) : Prop extends Const ρ where
  start : atReg ρ .outer r
  cap : Small b (a*B)

structure Val (sc:Scalars P) (h:Mem b) (i B a:Nat) (X:ParityPrice.Lex P) : Prop where
  index : Small b i
  value : (mainAxis sc).R X (get h .gram 24 i 0)
  cost : (get h .gram 24 i 0).natAbs≤a*B

def Keep (h y : Mem b) (r : Nat) :=
  ∀p,Small b p → ∀i,Small b i → ∀d, p≠24 ∨ i<r → get y .gram p i d=get h .gram p i d

theorem Keep.id : Keep h h r := fun _ _ _ _ _ _=>rfl
theorem Keep.lower (s : Keep h y r) (e : n≤r) : Keep h y n :=
  fun p hp i hi d a=>s p hp i hi d (by omega)
theorem Keep.trans (l : Keep h y r) (g : Keep y z r) : Keep h z r :=
  fun p hp i hi d a=>(g p hp i hi d a).trans (l p hp i hi d a)

theorem Val.keep (a : Val sc h i B A X) (p : Keep h y r) (i₀ : i<r) (sz : Small b 66) :
    Val sc y i B A X := by
  have e:=p 24 (sz.down (by decide)) i a.index 0 (.inr i₀)
  exact ⟨a.index,by rw [e];exact a.value,by rw [e];exact a.cost⟩

theorem Val.mono (a : Val sc h i B A X) (le : A≤n) : Val sc h i B n X :=
  ⟨a.index,a.value,Nat.le_trans a.cost (Nat.mul_le_mul_right B le)⟩

structure Fast (old h : Mem b) (ρ : Env b) (r t : Nat) : Prop where
  run : Steps old ρ .old merge t h (1+t*181)
  kept : Keep old h r

theorem Fast.zero : Fast old old ρ r 0 := ⟨.start,.id⟩

def result (X Y : ParityPrice.Lex P) (s : Int) := if s=1 then X+Y else X-Y

theorem advance (cfg : Safe ρ r K B) (f : Fast old h ρ r t) (op : Op old (r+t) i j s)
    (a : Val sc h i B A X) (d : Val sc h j B D Y) (lim : A+D≤K) :
    ∃ y,Fast old y ρ r (t+1) ∧ Keep h y (r+t) ∧ Val sc y (r+t) B (A+D) (result X Y s) := by
  let u:=get h .gram 24 i 0
  let v:=get h .gram 24 j 0
  let g:=bind ρ .old t
  have st:=op.base.down (show t≤r+t by omega)
  have co : Const g:=⟨one_saved cfg.one (by decide),one_saved cfg.neg (by decide),cfg.space⟩
  have inp : atReg g .outer r:=one_saved cfg.start (by decide)
  have idx : atReg g .old t:=one_bound st
  have row : Eval h g slot (r+t:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read inp) (var_read idx) (by simpa using nat_fits op.base)
  have e (l : Nat) := f.kept 1 (cfg.space.down (by decide)) (r+t) op.base l (.inl (by decide))
  have ai : Eval h g first i 6 := by rw [←op.left,←e];exact .load (var_read co.one) row zero_read
  have aj : Eval h g second j 6 := by rw [←op.right,←e];exact .load (var_read co.one) row (var_read co.one)
  have sg : Eval h g sign s 8 := by
    rw [←op.op,←e]
    exact .load (var_read co.one) row (.add (var_read co.one) (var_read co.one) (co.fits (by decide)))
  have ai' : Eval h g (limb first) u 57 := .load (co.literal 24 (by decide)) ai zero_read
  have aj' : Eval h g (limb second) v 57 := .load (co.literal 24 (by decide)) aj zero_read
  have up : u.natAbs ≤ A*B:=a.cost
  have vp : v.natAbs ≤ D*B:=d.cost
  have vs : (s*v).natAbs≤D*B:=by rcases op.pm with e|e <;> simpa [e] using vp
  have sz : (u+s*v).natAbs≤(A+D)*B:=by rw [Nat.add_mul];omega
  have fits : Fits b (u+s*v):=cfg.cap.down (Nat.le_trans sz (Nat.mul_le_mul_right B lim))
  have signed : Eval h g (.mul sign (limb second)) (s*v) 66 :=
    .mul sg aj' (cfg.cap.down (Nat.le_trans vs (Nat.mul_le_mul_right B (by omega))))
  let y:=put h .gram 24 (r+t) 0 (u+s*v)
  have run : Exec h g merge y 178 :=
    .store (co.literal 24 (by decide)) row zero_read (.add ai' signed fits)
  have fr : Keep h y (r+t) := by
    intro p hp i hi l ne
    have ine : ¬(p=24 ∧ i=r+t ∧ (WordRAM.idx b l).val=0):=by omega
    simp only [y,get,put,idx_eq hp,idx_eq hi,true_and,ite_eq_right ine]
  have val : (mainAxis sc).R (result X Y s) (u+s*v):=by
    rcases op.pm with e|e
    · rw [e,result,ite_eq_left rfl,Int.one_mul];exact (mainAxis sc).add a.value d.value
    · rw [e,result,ite_eq_right (by decide),Int.neg_mul,Int.one_mul,show X-Y=X+ -Y by grind only]
      exact (mainAxis sc).add a.value ((mainAxis sc).neg d.value)
  have out : get y .gram 24 (r+t) 0=u+s*v:=written (co.space.down (by decide)) op.base small_zero fits
  refine ⟨y,⟨?_,f.kept.trans (fr.lower (by omega))⟩,fr,op.base,by rw [out];exact val,by rw [out];exact sz⟩
  rw [show 1+(t+1)*181=1+t*181+178+3 by omega]
  exact .step f.run st run

#print axioms advance
end WordRAM.Native.Low32.Flat.Main
