import WordGaugeXor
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

namespace Double
open ParityUnits WordOrbit.Stamp.Arm
variable {U : Units g.desk.s.g Nat} {c z e l : Nat}

structure Pins (ρ : Env b) (N k : Nat) (g : Birth F P) : Prop extends Const ρ where
  wide : atReg ρ .terms N
  cut : atReg ρ .ti k
  first : atReg ρ .dig (dir g.link.1)
  last : atReg ρ .seen (dir g.link.2)
  tip : atReg ρ .tj (dir g.tip)


def paint : Cmd := .store .gram (lit 7) (.reg .ti) (inc .inner) test
def arrange : Cmd := .loop .inner (.reg .terms) paint

theorem paintRun (s : Pins ρ N k g) (tr : Forest h N g) :
    ∃out,Exec h ρ arrange out (4+N*(15+1+3+126+1+3)) ∧ Frame h out 7 k ∧
    ∀i<N,get out .gram 7 k (dir i)=bit (touched g i) := by
  apply GaugeClass.loop s.wide (fun j y=>Frame h y 7 k ∧ ∀i<j,get y .gram 7 k (dir i)=bit (touched g i))
    ⟨.id,fun _ l=>by omega⟩
  intro i mi y a
  let σ:=bind ρ .inner i
  have c : Const σ:=⟨s.one,s.neg,s.space⟩
  have si : atReg σ .inner i:=one_bound (s.wide.small.down (by omega))
  have l : tracks y 0 N (block g):=fun t m=>
    (a.1.gr 8 (s.space.down (by decide)) 0 small_zero (.inl (by decide)) _).trans (tr.rows t m)
  have fq : Forest y N g := by
    refine ⟨l,?_⟩
    intro r mr sr
    rw [a.1.gr _ (s.space.down (by decide)) _ (s.space.down (by decide)) (.inl (by decide)),
        a.1.gr _ (s.space.down (by decide)) _ (s.space.down (by decide)) (.inl (by decide))]
    exact tr.read r mr sr
  have val:=compare c fq mi si
  have vf : Fits b (bit (touched g i)):=by unfold bit;split <;> exact c.fits (by omega)
  have pos:=Ingest.Const.incAt (h:=y) c _ si (s.wide.small.down mi)
  refine ⟨_,.store (c.literal _ (by decide)) (var_read (show atReg σ .ti k from s.cut)) pos val,
    a.1.put _ _,?_⟩
  intro j mj
  have sj : Small b (dir j):=s.wide.small.down (by unfold dir;omega)
  rw [read_put _ _ _ (s.space.down (by decide)) s.cut.small sj _ _ _ vf]
  by_cases eq : j=i
  · subst j;simp [dir]
  rw [ite_eq_right (by unfold dir;omega)]
  exact a.2 _ (by omega)

theorem pin (s : Pins ρ N k g) (l : ∀i<N,get h .gram 7 k (dir i)=bit (touched g i)) :
    ∃out,Exec h ρ apex out 19 ∧ Frame h out 7 k ∧
      ∀i<N,get out .gram 7 k (dir i)=bit (g.mask i) := by
  refine ⟨_,.store (s.literal _ (by decide)) (var_read s.cut) (var_read s.tip) (var_read s.one),
    Frame.id.put _ _,?_⟩
  intro i mi
  rw [read_put _ _ _ (s.space.down (by decide)) s.cut.small (s.wide.small.down (show dir i≤N from mi))
    _ _ _ s.one.fit,l _ mi]
  by_cases e : i=g.tip
  · subst i;simp [Birth.mask,atTip,bit]
  have eq : g.mask i=touched g i := by
    unfold Birth.mask area touched keys
    exact Bool.eq_iff_iff.mpr (by simp [e])
  rw [eq,ite_eq_right (by unfold dir;omega)]

theorem links (s : Pins ρ N k g) (h : Mem b) :
    ∃out,Exec h ρ pair out (9+9) ∧ Frame h out 2 k ∧
      get out .gram 2 k 0=dir g.link.1 ∧ get out .gram 2 k 1=dir g.link.2 := by
  have two : Small b 2:=s.space.down (by decide)
  have one : Small b 1:=s.space.down (by decide)
  refine ⟨_,.both (.store (s.literal _ (by decide)) (var_read s.cut) zero_read (var_read s.first))
    (.store (s.literal _ (by decide)) (var_read s.cut) (var_read s.one) (var_read s.last)),
    (Frame.id.put _ _).put _ _,?_,written two s.cut.small one s.last.fit⟩
  rw [read_put _ _ _ two s.cut.small small_zero _ _ _ s.last.fit,ite_eq_right (by simp)]
  exact written two s.cut.small small_zero s.first.fit


#print axioms paintRun
end Double
end WordRAM.Native.Low32.Chrono
