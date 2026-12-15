import WordGaugeHigh
import WordGaugeClass
import WordLowFlat
/-! Fixed-cost loop kernels for the phase loader. Plane/column offsets are literals; no writes except declared destination slices. -/
namespace WordRAM.Native.Low32.Ingest
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open Reopen
open WordOrbit.Packed WordOrbit.Address WordRelative.Source
open Flat (key atAxis)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w : Books P}
  {R : Reg} {f : Nat→Nat→Int} {e : Expr} {xs : List Nat}

structure Same (old out : Mem b) (p d n : Nat) : Prop where
  gr : ∀ a,Small b a → ∀ j k,Small b k → a≠p ∨ k<d ∨ d+n≤k →
    get out .gram a j k=get old .gram a j k
  other : ∀ a,a≠.gram → out a=old a

theorem Same.id : Same h h p d n := ⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩
theorem Same.after (a : Same old h p d n) (b : Same h out p d n) : Same old out p d n :=
  ⟨fun _ z i j hj ne=>(b.gr _ z i j hj ne).trans (a.gr _ z i j hj ne),
   fun _ ne=>(b.other _ ne).trans (a.other _ ne)⟩

theorem Same.add (a : Same old h p d n) (lt : i<n) (v : Int) :
    Same old (put h .gram p j (d+i) v) p d n := by
  apply a.after
  constructor
  · intro s ss x y sy ne
    have e : ¬ (s=p ∧ (idx b x).val=j ∧ y=d+i) := by omega
    simp [get,put,idx_eq ss,idx_eq sy,e]
  intro z ne;funext s x y;simp [put,ne]

def Grid (h : Mem b) (p d m n : Nat) (f : Nat→Nat→Int) :=
  ∀j<m,∀i<n,get h .gram p j (d+i)=f j i

def cell (p d : Nat) (e : Expr) : Cmd :=
  .store .gram (lit p) (.reg .outer) (.add (lit d) (.reg .inner)) e

def plane (p d : Nat) (J I : Reg) (e : Expr) : Cmd :=
  .loop .outer (.reg J) (.loop .inner (.reg I) (cell p d e))

def cost (p d m n t : Nat) := 4+m*(4+n*(1+2*p+1+(1+2*d+1+1)+t+1+3)+3)

theorem load {J I : Reg} (a : Const ρ) (hp : p≤33) (hd : d≤33)
    (rows : atReg ρ J m) (cols : atReg ρ I n) (ne : I≠.outer) (room : Small b (d+n))
    (value : ∀j<m,∀i<n,∀h,Same old h p d n →
      Eval h (bind (bind ρ .outer j) .inner i) e (f j i) t ∧ Fits b (f j i)) :
    ∃ out,Exec old ρ (plane p d J I e) out (cost p d m n t) ∧
      Same old out p d n ∧ Grid out p d m n f := by
  unfold plane cost
  apply GaugeClass.loop rows (fun j h=>Same old h p d n ∧ Grid h p d j n f)
    ⟨.id,fun _ l=>by omega⟩
  intro j mj h hs
  have sj := rows.small.down (Nat.le_of_lt mj)
  have ec : atReg (bind ρ .outer j) I n := by simpa only [atReg,bind,ite_eq_right ne] using cols
  have inner := GaugeClass.loop (i:=.inner) (body:=cell p d e)
    (c:=1+2*p+1+(1+2*d+1+1)+t+1) ec
    (fun i g=>Same old g p d n ∧ Grid g p d j n f ∧ ∀k<i,get g .gram p j (d+k)=f j k)
    (h:=h) ⟨hs.1,hs.2,fun _ l=>by omega⟩
  have step : ∀i<n,∀g,Same old g p d n ∧ Grid g p d j n f ∧ (∀k<i,get g .gram p j (d+k)=f j k) →
      ∃ out,Exec g (bind (bind ρ .outer j) .inner i) (cell p d e) out
        (1+2*p+1+(1+2*d+1+1)+t+1) ∧
        Same old out p d n ∧ Grid out p d j n f ∧ ∀k<i+1,get out .gram p j (d+k)=f j k := by
    intro i mi g gs
    let σ := bind (bind ρ .outer j) .inner i
    have si := cols.small.down (Nat.le_of_lt mi)
    have ci : Const σ := ⟨a.one,a.neg,a.space⟩
    have xj : atReg σ .outer j := decode (nat_fits sj)
    have xi : atReg σ .inner i := decode (nat_fits si)
    have ck : Eval g σ (.add (lit d) (.reg .inner)) (d+i:Nat) (1+2*d+1+1) := by
      rw [Int.natCast_add]
      exact .add (ci.literal _ (by omega)) (var_read xi) (by
        rw [←Int.natCast_add];exact nat_fits (room.down (by omega)))
    obtain ⟨v,sv⟩:=value j mj i mi g gs.1
    have sp : Small b p := a.space.down (by omega)
    refine ⟨_,.store (ci.literal _ (by omega)) (var_read xj) ck v,gs.1.add mi _,?_,?_⟩
    · intro l ml k mk
      have sl : Small b l := sj.down (by omega)
      have sk : Small b (d+k) := room.down (by omega)
      rw [read_put _ _ _ sp sl sk _ _ _ sv,ite_eq_right (by simp [show l≠j by omega])]
      exact gs.2.1 l ml k mk
    intro k mk
    have sk : Small b (d+k) := room.down (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mk) with lt|rfl
    · rw [read_put _ _ _ sp sj sk _ _ _ sv,ite_eq_right (by simp [show k≠i by omega])]
      exact gs.2.2 k lt
    exact written sp sj sk sv
  obtain ⟨out,run,same,gr,row⟩:=inner step
  refine ⟨out,run,same,?_⟩
  intro l ml
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ml) with lt|rfl
  · exact gr l lt
  exact row

#print axioms load
end WordRAM.Native.Low32.Ingest
