import WordGaugeArchiveStart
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

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Locate
open Reopen
open ParityDefect (single)
open ParityBud (ends)

variable {g₁ : ForestLine.Executable.Shelf F} {routes : Nat→List Nat} {origin : Lex P}

open Archive (count)
variable {c : Cursor sc u}

def first (w : Books P) (i n : Nat) := (List.range n).find? (fun j=>w.sets j i)

def ident (u : Input F P) (w : Books P) (i n : Nat) :=
  ((first w i n).map (fun j=>grand u+j+1)).getD 0

theorem succ (u : Input F P) (w : Books P) (i n : Nat) :
    ident u w i (n+1)=if ident u w i n=0 then (if w.sets n i then grand u+n+1 else 0)
      else ident u w i n := by
  unfold ident first
  rw [List.range_succ,List.find?_append]
  cases (List.range n).find? (fun j=>w.sets j i) <;> simp
  cases w.sets n i <;>rfl

theorem bound (u : Input F P) (w : Books P) (i n : Nat) :
    ident u w i n≤grand u+n := by
  induction n with
  | zero=>exact Nat.zero_le _
  | succ n ih=> rw [succ];split <;>first | split <;> omega | omega

theorem firstPick (v : Vault sc u g₁ w)
    (id : w.cs=List.range w.cs.length)
    (eq : headKey w i=some k) (on : w.sets k i=true) :
    first w i w.cs.length=some k := by
  obtain ⟨_,xs,ys,e,off⟩:=List.find?_eq_some_iff_append.mp eq
  have _:Top w k:=topAt v eq
  rw [first,←id]
  refine List.find?_eq_some_iff_append.mpr ⟨on,xs,ys,e,?_⟩
  intro j mj
  have h:=off j mj
  unfold cabin at h
  cases h₁:w.sets j i <;>simp [h₁] at h ⊢

theorem actual (v : Vault sc u g₁ w) (d : WordOrbit.Packed.Dense (span u) w) (even : u.m%2=0)
    (i : Nat) :
    let j:=ident u w i w.cs.length
    (if j=0 then i/2+1 else j)=Reopen.block u w i+1 := by
  dsimp only
  rw [Reopen.block]
  cases eq:headKey w i with
  | none=>
    have f:first w i w.cs.length=none:=by
      rw [first,←d.1]
      exact List.find?_eq_none.mpr (fun j mj hit=>List.find?_eq_none.mp eq _ mj (cabin_iff.mpr (.inl hit)))
    simp [ident,f]
  | some k=>
    obtain ⟨top,inn⟩:=(headKey_iff v).mp eq
    rcases cabin_iff.mp inn with on|rfl
    · simp [ident,firstPick v d.1 eq on]
    have f:first w (bud w k) w.cs.length=none:=by
      rw [first,←d.1]
      exact List.find?_eq_none.mpr (fun j mj hit=>Bool.false_ne_true ((outside v top mj).symm.trans hit))
    simp only [ident,f,Option.map_none,Option.getD_none,ite_true]
    simp only [bud,d.2 k top.1]
    have p:=PortController.totalColumns u even
    split <;>omega

def oddE := Expr.add (.reg .seen) (.mul (.reg .scale) (.add (.reg .hit) (.reg .hit)))
def halfBody := Expr.test oddE (.reg .hit) (inc .hit)
def halfE := Expr.fold .seen .hit (.reg .inner) halfBody
def freeE := Expr.add halfE (.reg .labels)

theorem half (a : Const ρ) (si : Small b i) :
    ∃q,Iter h ρ .seen .hit halfBody i (i/2:Nat) q ∧ q≤1+16*i := by
  induction i with
  | zero=>exact ⟨_,.start,by decide⟩
  | succ i ih=>
    have sm:=si.down (Nat.le_succ _)
    obtain ⟨_,pre,fee⟩:=ih sm
    let e:=bind2 ρ .seen .hit i (i/2:Nat)
    have c:Const e:=⟨saved a.one (by decide) (by decide),saved a.neg (by decide) (by decide),a.space⟩
    have left:atReg e .seen i:=counter sm (by decide)
    have dv:Small b (i/2):=sm.down (by omega)
    have right:atReg e .hit (i/2:Nat):=accumulator (nat_fits dv)
    have v:=Reads.reg (h:=h) right
    have span:Small b (i/2+i/2):=sm.down (by omega)
    have d:=v.added v (by rw [←Int.natCast_add];exact nat_fits span)
    rw [←Int.natCast_add] at d
    have z:=Reads.diff c (.reg left) d sm span
    have e₀ : Reads h e halfBody ((i+1)/2:Nat):=by
      by_cases yes:i=i/2+i/2
      · rw [show (i:Int)-↑(i/2+i/2:Nat)=0 by omega] at z
        rw [show (i+1)/2=i/2 by omega]
        exact z.yes v
      rw [show (i+1)/2=i/2+1 by omega]
      exact z.no (by omega) (.raw (Ingest.Const.incAt c _ right (si.down (by omega))) (by decide))
    obtain ⟨_,e,l⟩:=e₀
    have : load halfBody≤13:=by decide
    exact ⟨_,.step pre sm (nat_fits dv) e,by omega⟩

#print axioms actual
#print axioms half
end Locate

end Tint
end WordRAM.Native.Low32.Chrono
