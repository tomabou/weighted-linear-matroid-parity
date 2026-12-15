import WordGaugeRelay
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


structure Span (h out : Mem b) (p : Nat) : Prop where
  gr : ∀x,Small b x→∀y,Small b y→(x≠8 ∨ y≠2 ∧ y≠p)→∀z,get out .gram x y z=get h .gram x y z
  other : ∀a,a≠.gram→out a=h a

theorem Span.first (f : Frame h out 8 j) (ok : j=2 ∨ j=p) : Span h out p :=
  ⟨fun _ sx _ sy ne=>f.gr _ sx _ sy (by omega),f.other⟩
theorem Span.trans (f : Span old h p) (t : Span h out p) : Span old out p:=
  ⟨fun _ sx _ sy e z=>(t.gr _ sx _ sy e z).trans (f.gr _ sx _ sy e z),
    fun _ e=>(t.other _ e).trans (f.other _ e)⟩
theorem Span.links (f : Span h out p) (s : Small b 8) (ok : 5≤p) (m : Links h N g) : Links out N g:=
  ⟨fun j e=>(f.gr _ s _ small_zero (by omega) _).trans (m.rows _ e),
   fun j e=>(f.gr _ s _ (s.down (by decide)) (by omega) _).trans (m.jump _ e)⟩

structure At (N : Nat) (U : Units g.desk.s.g Nat) (i p l : Nat) (old h : Mem b) (c : Nat) : Prop where
  near : here (g:=g) N U c l
  frame : Span old h p
  cursor : getPos h c
  saved : ∀k, Seen (block g) N (k+1)→Small b (k+1)→
    (wanted (g:=g) N U c k=0 ∧ get h .gram 8 p (k+1)=hit U k i) ∨
    (wanted (g:=g) N U c k=hit U k i ∧ get h .gram 8 p (k+1)=0)

def launch (p : Nat) (r : Reg) := Cmd.both (putPos (.reg r)) (.loop .inner (.reg .terms) (step p))
def price (p N : Nat) := 25+(4+N*(fee p+3))

theorem march (a : Const ρ) (sz : Small b (N+1)) (v : Valid N g U) (lp : 5≤p ∧ p≤6)
    (m : Links h N g) (start : atReg ρ R i) (s : g.desk.s.g.role i=.plus) (len : atReg ρ .terms N)
    (clear : ∀k, Seen (block g) N (k+1)→Small b (k+1)→get h .gram 8 p (k+1)=0) :
    ∃z,Exec h ρ (launch p R) z (price p N) ∧ Span h z p ∧
      ∀k, Seen (block g) N (k+1)→Small b (k+1)→get z .gram 8 p (k+1)=hit U k i := by
  let first:=put h .gram 8 2 0 i
  have fr : Frame h first 8 2:=Frame.id.put _ _
  have ss : Small b 8:=a.space.down (by decide)
  have init : At (g:=g) N U i p (N-0) h first i := by
    refine ⟨initial s,.first fr (.inl rfl),written ss (ss.down (by decide)) small_zero start.fit,?_⟩
    intro k vis sk
    exact .inr ⟨ite_eq_right (Nat.ne_of_lt (v.scope _ (v.live _ s))),
      (fr.gr _ ss _ (ss.down (by omega)) (.inr (by omega)) _).trans (clear k vis sk)⟩
  have advance : ∀j<N,∀y,(∃c,At (g:=g) N U i p (N-j) h y c) →
      ∃z,Exec y (bind ρ .inner j) (step p) z (fee p) ∧ ∃d,At (g:=g) N U i p (N-(j+1)) h z d := by
    rintro j mj y ⟨c,q⟩
    have cc : Const (bind ρ .inner j):=⟨a.one,a.neg,a.space⟩
    have hn:=q.near
    rw [show N-j=N-(j+1)+1 by omega] at hn
    obtain ⟨w,z,run,r,t,ptr,wrote⟩:=relay cc sz v hn lp (q.frame.links ss lp.1 m) q.cursor
    refine ⟨z,run,_,decrease v hn,q.frame.trans ((Span.first r (.inr rfl)).trans (.first t (.inl rfl))),ptr,?_⟩
    intro k vis sk
    have prev:=q.saved k vis sk
    have f:=formula v hn k
    rw [wrote _ sk]
    by_cases eq : block g c=k+1
    · rw [ite_eq_left eq.symm]
      have l:=(f.1 eq).1
      rw [l] at prev
      exact .inl ⟨(f.1 eq).2,congrArg Nat.cast ((prev.resolve_left (by omega)).1)⟩
    rw [ite_eq_right (Ne.symm eq),←f.2 eq];exact prev
  obtain ⟨z,r,c,done⟩:=GaugeClass.loop (i:=.inner) len
    (fun j y=>∃c,At (g:=g) N U i p (N-j) h y c) ⟨i,init⟩ advance
  refine ⟨_,.both (.store (a.literal _ (by decide)) (a.literal _ (by decide)) zero_read (var_read start)) r,
    done.frame,?_⟩
  intro k vis sk
  have eq:=done.near;rw [Nat.sub_self] at eq
  have res:=done.saved k vis sk
  have stop:=ended v eq
  simp only [wanted,ite_eq_left stop] at res
  grind

#print axioms march
end Double
end WordRAM.Native.Low32.Chrono
