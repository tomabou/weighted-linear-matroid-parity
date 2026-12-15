import WordRosterSide
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}


structure Panel (h g : Mem b) (l : Nat) : Prop where
  data : ∀a,Small b a→∀j,Small b j→a≠14 ∨ j≠l→∀k,get g .gram a j k=get h .gram a j k
  other : ∀a,a≠.gram→g a=h a

theorem Panel.refl : Panel h h l := ⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩

theorem Panel.putAt (s : Panel h g l) (i : Nat) (v : Int) : Panel h (put g .gram 14 l i v) l := by
  constructor
  · intro a ha j hj ne k
    rw [←s.data _ ha _ hj ne]
    simp [get,put,idx_eq ha,idx_eq hj,show ¬(a=14 ∧ j=l ∧ (idx b k).val=i) by omega]
  intro a ha
  rw [←s.other a ha]
  funext x y z;simp [put,ha]

theorem Panel.keep (s : Panel h g l) (a : Const ρ) (sm : d≤2) (ne : d≠l)
    (f : From h d xs) : From g d xs := by
  intro i m
  exact (s.data 14 (a.space.down (by decide)) d (a.space.down (by omega)) (.inr ne) i).trans (f i m)

def item (l : Nat) (val : Expr) := Cmd.store .gram (lit 14) (lit l) (.reg .outer) val

def copy (l : Nat) (len val : Expr) := Cmd.loop .outer len (item l val)

theorem bank (a : Const ρ) (sm : l≤2)
    (sz : Small b xs.length) (num : Eval h ρ e₀ xs.length k)
    (spec : ∀j<xs.length,∀g,Panel h g l→
      Eval g (bind ρ .outer j) e₁ (atAxis xs j) p ∧ Small b (atAxis xs j)) :
    ∃g,Exec h ρ (copy l e₀ e₁) g (k+(1+xs.length*(29+(1+2*l)+1+p+1+3))+2) ∧
      Panel h g l ∧ From g l xs := by
  have walk (i : Nat) (li : i≤xs.length) :
      ∃y,Steps h ρ .outer (item l e₁) i y (1+i*(29+(1+2*l)+1+p+1+3)) ∧
        Panel h y l ∧ ∀j<i,get y .gram 14 l j=atAxis xs j := by
    induction i with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact ⟨_,.start,Panel.refl,by simp⟩
    | succ i ih =>
      obtain ⟨y,s,m,w⟩:=ih (by omega)
      obtain ⟨r,v⟩:=spec i li y m
      have now:=sz.down (show i≤xs.length by omega)
      have z : Const (bind ρ .outer i):=⟨a.one,a.neg,a.space⟩
      have first : Eval y (bind ρ .outer i) (lit 14) (14:Nat) 29:=z.literal _ (by decide)
      have dest : Eval y (bind ρ .outer i) (lit l) l (1+2*l):=z.literal _ (by omega)
      rw [Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc]
      refine ⟨_,.step s now (.store first dest (var_read (one_bound now)) r),m.putAt _ _,?_⟩
      intro j mj
      rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by omega)) (sz.down (by omega))
        _ _ _ (nat_fits v)]
      by_cases e : j=i
      · simp [e]
      rw [ite_eq_right (by omega),w _ (by omega)]
  obtain ⟨g,e,m,w⟩:=walk _ (Nat.le_refl _)
  exact ⟨_,.loop num e,m,w⟩

#print axioms bank
end Roster.Journal
end Salary
end WordRAM.Native.Low32
