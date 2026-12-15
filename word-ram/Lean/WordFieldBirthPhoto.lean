import WordFieldBirthChoice
import WordGaugeMarkerPass
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Photo
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

/-- Direct roles are per-axis. Indirect old marks and parent selectors are
mirrored once per axis, so no bound on logical block IDs in terms of N is used. -/
def lens (group:Bool) (j:Nat):Expr:=
  if group then .load .gram (lit 8) (lit j) (readAt 0) else readAt j

def value (h:Mem b) (group:Bool) (j i:Nat):Int:=
  get h .gram 8 j (if group then (get h .gram 8 0 i).natAbs else i)

def save (group:Bool) (j:Nat):Cmd:=
  .store .gram (lit 28) (lit j) (.reg .inner) (lens group j)

def pass (group:Bool) (j:Nat):Cmd:=
  .loop .inner (.reg .terms) (save group j)

def Stored (old h:Mem b) (N:Nat) (group:Bool) (j:Nat):Prop:=
  ∀i<N,get h .gram 28 j i=value old group j i

theorem shot (a:Const ρ) (reg:atReg ρ .inner i) (lim:j≤33) (known:get old .gram 8 0 i=t) (fr:Frame old h 28 j):
    ∃r,Exec h ρ (save group j) (put h .gram 28 j i (value old group j i)) r ∧ r+3≤240:=by
  have val : value old group j i=value h group j i:=by
    unfold value
    rw [fr.gr 8 (a.space.down (by decide)) 0 (a.space.down (by decide)) (Or.inl (by decide)),
      fr.gr 8 (a.space.down (by decide)) j (a.space.down (by omega)) (Or.inl (by decide))]
  rw [val]
  have idx : Eval h ρ (.reg .inner) i 1:=var_read reg
  have v : ∃n,Eval h ρ (lens group j) (value h group j i) n ∧ n≤106:=by
    cases group with
    | false =>
      refine ⟨_,.load (a.literal _ (by decide)) (a.literal _ (by omega)) idx,?_⟩
      simp only [Int.natAbs_natCast];omega
    | true =>
      have f:Eval h ρ (readAt 0) (get h .gram 8 0 i) 20:=
        .load (a.literal _ (by decide)) (a.literal _ (by decide)) idx
      rw [fr.gr 8 (a.space.down (by decide)) 0 (a.space.down (by decide)) (Or.inl (by decide)),known] at f
      simp only [value,ite_true,fr.gr 8 (a.space.down (by decide)) 0 (a.space.down (by decide)) (Or.inl (by decide)),known,Int.natAbs_natCast]
      refine ⟨_,.load (a.literal _ (by decide)) (a.literal _ (by omega)) f,?_⟩
      simp only [Int.natAbs_natCast];omega
  obtain ⟨n,d,l⟩:=v
  refine ⟨_,.store (a.literal _ (by decide)) (a.literal _ (by omega)) idx d,?_⟩
  simp only [Int.natAbs_natCast];omega

theorem shoot (a:Const ρ) (len:atReg ρ .terms N) (lim:j≤33) (group:Bool) (known:tracks h 0 N f):
    ∃u d,Exec h ρ (pass group j) u d ∧ d≤4+N*240 ∧ Frame h u 28 j ∧ Stored h u N group j:=by
  have aux (k:Nat) (le:k≤N):∃u d,Steps h ρ .inner (save group j) k u d ∧ d≤1+k*240 ∧
      Frame h u 28 j ∧ Stored h u k group j:=by
    induction k with
    | zero => exact ⟨_,_,.start,by omega,Frame.id,fun i l=>by omega⟩
    | succ k ih =>
      obtain ⟨w,q,s,t,f,p⟩:=ih (by omega)
      have sk:=len.small.down (show k≤N by omega)
      have c:Const (bind ρ .inner k):=⟨a.one,a.neg,a.space⟩
      obtain ⟨r,z,l⟩:=shot (group:=group) c (one_bound sk) lim (known k le) f
      refine ⟨_,_,.step s sk z,by omega,f.put _ _,?_⟩
      intro i li
      have ft:Fits b (value h group j k):=Subtype.property _
      rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by omega))
        (len.small.down (show i≤N by omega)) _ _ _ ft]
      by_cases e:i=k
      · subst i;simp
      simp [e,p _ (show i<k by omega)]
  obtain ⟨u,q,r,l,f,p⟩:=aux N (le_refl _)
  exact ⟨u,_,.loop (var_read len) r,by omega,f,p⟩
#print axioms shoot
end Tint.Photo
end WordRAM.Native.Low32.Chrono
