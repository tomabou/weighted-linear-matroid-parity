import WordWidePrice
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)

variable {X Y Z V : Lex P} {p q r a₀ b₀ : Int} {W : Nat}
open WordRelative.Source

variable {table : TensorBlocks.Table} {b m : Nat} {file : WordRAM.Mem b}

/-- A represented label may come from any version in the run. -/
def FitsPrice (sc : Scalars P) (u : Input F P) (W : Nat) (X : Lex P) :=
  (mainAxis sc).Small (32*maxPrice u W) X ∧ (aux sc).Small (32*boundAux u) X

theorem represented (legal : u.Legal) (h : FitsPrice sc u W X) :
    ∃ z, Digit sc (width u W) (auxWidth u) X z :=
  by
    obtain ⟨⟨i,r,p⟩,⟨j,s,q⟩⟩ := h
    exact ⟨_,⟨i,j,r,s,Nat.lt_of_le_of_lt p (room u W legal),Nat.lt_of_le_of_lt q (auxRoom u),rfl⟩⟩

theorem current (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (input : Axis.Integers sc u W) (re : Reach table sc u x) (mem : i∈x.line.desk.shelf.axes) :
    let v := x.line.desk.s.g.h i
    FitsPrice sc u W v ∧ FitsPrice sc u W (v-now x) ∧ FitsPrice sc u W (x.book.p i) := by
  have p := guarded big even legal input re
  have q := auxSafe big even legal re
  have g := p.values.history _ mem
  have f := q.values.history _ mem
  exact ⟨⟨g.mono (by omega),f.mono (by omega)⟩,
    ⟨(g.sub p.origin).mono (by omega),(f.sub q.origin).mono (by omega)⟩,
    ⟨(p.values.raw _ mem).mono (by omega),(q.values.raw _ mem).mono (by omega)⟩⟩

def wide (u : Input F P) (W : Nat) := width u W+auxWidth u+2

def Rows (sc : Scalars P) (m t n : Nat) (v : Nat→Lex P) (file : WordRAM.Mem b) :=
  ∀ i<m, ∃ p f, Digit sc t n (v i) p ∧ WordWide.Column file (t+n+2+1) i f ∧ WordWide.File (t+n+2) p f

theorem rowsExist {v : Nat→Lex P} (legal : u.Legal) (size : WordRAM.Small b m)
    (counter : WordRAM.Small b (wide u W+1)) (space : WordRAM.Small b 16)
    (good : ∀ i<m, FitsPrice sc u W (v i)) :
    ∃ file : WordRAM.Mem b,Rows sc m (width u W) (auxWidth u) v file := by
  classical
  let z := fun i => if h : i<m then (represented legal (good i h)).choose else 0
  have check (i : Nat) (le : i<m) : Digit sc (width u W) (auxWidth u) (v i) (z i) := by
    unfold z
    rw [dite_eq_left le]
    exact (represented legal (good i le)).choose_spec
  obtain ⟨h,a⟩ := WordWide.available (u:=z) size counter space (fun i le => (check i le).fit)
  refine ⟨h,?_⟩
  intro i le
  obtain ⟨f,c,d⟩ := a i le
  exact ⟨_,f,check i le,c,d⟩

theorem Rows.eval {v : Nat→Lex P} {ρ : WordRAM.Env b} {l : Nat}
    (h : Rows sc m t n v file)
    (q : WordWide.Query ρ (t+n+2) i j k l)
    (hi : i<m) (hj : j<m) (hk : k<m) (hl : l<m) :
    ∃ z c, WordRAM.Eval file ρ WordWide.scan z c ∧ (z≤0 ↔ v i+v j≤v k+v l) ∧
      c ≤ 4+940*(t+n+2+1) := by
  obtain ⟨_,_,r₀,a₀,f₀⟩ := h i hi
  obtain ⟨_,_,r₁,a₁,f₁⟩ := h j hj
  obtain ⟨_,_,r₂,a₂,f₂⟩ := h k hk
  obtain ⟨_,_,r₃,a₃,f₃⟩ := h l hl
  obtain ⟨z,c,e,le,_,_,_,fee⟩ := WordWide.Batch.exact
    ⟨q.toConstants,q.count,⟨_,q.first,a₀⟩,⟨_,q.second,a₁⟩,
      ⟨_,q.third,a₂⟩,⟨_,q.fourth,a₃⟩⟩ f₀ f₁ f₂ f₃
  exact ⟨z,c,e,le.trans (r₀.ordered r₁ r₂ r₃).symm,fee⟩

#print axioms current
#print axioms rowsExist
#print axioms Rows.eval
end WordSize
