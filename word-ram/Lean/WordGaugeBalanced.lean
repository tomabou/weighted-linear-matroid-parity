import WordGaugeDepthOpen
import WordGaugeNorm
namespace WordRAM.Native.Low32.Flat.Balanced
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open PortController (grand)
open Reopen.Gauge.Word (Shadow Low Fine WordOf center target Bank)
variable {x : Sheet F P} {old h y : Mem b} {p q : Lex P} {α β : Nat→Int}
  {ρ : Env b} {k l m : Nat} {s : Int}

def Range (h : Mem b) (n i : Nat) :=
  ∀d<n,-16≤get h .gram 0 i d ∧ get h .gram 0 i d≤15

structure Source (h : Mem b) (x : Sheet F P) (n r : Nat) : Prop where
  axis : ∀i∈axes x,∃p:Nat, p<r+steps x.book (axes x) ∧ get h .gram 1 (dir i) 0=p ∧
    ∀d<n,-16≤get h .gram 0 p d ∧ get h .gram 0 p d≤15
  cut : ∀j<x.book.cs.length,∀d<n,
    -16≤get h .gram 0 (r+steps x.book (axes x)+2*j+1) d ∧
    get h .gram 0 (r+steps x.book (axes x)+2*j+1) d≤15

def goal (w : Books P) (j : Nat) :=
  H w (tip w j) - (w.p (tip w j) + w.p (tip w j))

structure Exact (sc : Scalars P) (h : Mem b) (x : Sheet F P) (n r : Nat) : Prop
    extends Source h x n r where
  row : ∀i∈axes x, Shadow sc n (H x.book i) (get h .gram 0 (get h .gram 1 (dir i) 0).toNat)
  aim : ∀j<x.book.cs.length, Shadow sc n (goal x.book (key x.book j))
    (get h .gram 0 (r+steps x.book (axes x)+2*j+1))

theorem visible (a : Shadow sc n p α) (d : Shadow sc n q β)
    (left : ∀i<n,-16≤α i ∧ α i≤15) (right : ∀i<n,-16≤β i ∧ β i≤15)
    (f : Fine sc n (p-q) 12) :
    p=q ↔ p.main=q.main ∧ ∀i<n,α i=β i := by
  constructor
  · rintro rfl
    obtain ⟨z,e,t,h₁,b₁⟩ := a
    obtain ⟨z',e',t',h₂,b₂⟩ := d
    have eq:=ParityPriceDigits.inject sc _ _ (Eq.trans (Eq.symm e) e')
    have aux (i : Nat) (l : i<n) : α i=β i ∧ t (i+1)=t' (i+1) := by
      have j:=b₁ i (Nat.le_of_lt l)
      have j':=b₂ i (Nat.le_of_lt l)
      have :=left _ l;have :=right _ l
      suffices t i=t' i by omega
      induction i with
      | zero=>omega
      | succ i ih=>
        have q₀:=left i (by omega)
        have q₁:=right i (by omega)
        have g:=b₁ i (by omega)
        have v:=b₂ i (by omega)
        have same:=ih (by omega) g v q₀ q₁
        omega
    exact ⟨rfl,fun i h=>(aux _ h).1⟩
  rintro ⟨main,eq⟩
  obtain ⟨f,s,e⟩:=f
  have dec : WordOf sc n (p-q) f 12:=⟨s,e⟩
  obtain ⟨c,hc,carry⟩:=(a.minus d).steps dec
  have zero (i : Nat) (hi : i<n) : f i=0 ∧ c (i+1)=0 := by
    induction i with
    | zero=>
      have z:=carry 0 (by omega)
      dsimp only at z
      rw [eq 0 hi,Word.pad,ite_eq_left hi] at z
      have :=s 0;omega
    | succ i ih=>
      have :=(ih (by omega)).2
      have z:=carry (i+1) (by omega)
      dsimp only at z
      rw [eq _ hi,Word.pad,ite_eq_left hi] at z
      have :=s (i+1);omega
  have z (xs : List Nat) (le : xs⊆List.range n) : ParityRoute.code f xs=0 := by
    induction xs with
    | nil=>rfl
    | cons i xs ih=>
      rw [ParityRoute.code,(zero i (List.mem_range.mp (le List.mem_cons_self))).1,
        ih (fun _ m=>le (List.mem_cons_of_mem _ m))]
      rfl
  rw [z _ (fun _ m=>m)] at e
  have au : (p.aux-q.aux)+(p.aux-q.aux)=0 := e.trans (by grind)
  apply ParityPrice.ext main
  grind

#print axioms visible
end WordRAM.Native.Low32.Flat.Balanced

