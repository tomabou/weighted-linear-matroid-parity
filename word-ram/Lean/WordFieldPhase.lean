import WordFieldStep
import WordSourceDriver
/-! One physical buffer execution through the exact invoiced phase.
The relation keeps the complete intermediate sequence of views, with
an injection and valid live table for each pre-state and the contact. -/
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
open WordOrbit
open PortChart.Exit.Chronicle (reward dust tileRequest)
open PortChart.Exit.RoundState.Rotor
open PortLedger (Record)
open WordAudit (Issued Tick)
variable {x y₀ z₀ : Sheet F P} {a : Ready sc u x} {bill : Bill} {D E G : Record}
  {ticket : Tick F P} {ts : List (Tick F P)} {ls : List (Invoice F P)} {bs : List Bill}
open PortChart.Exit.Chronicle (removals)
open PortController (grand)
variable {gs : List (Op F)} {final : Nat→Nat} {high : Nat}

inductive Flight (sc : Scalars P) (u : Input F P) (b : Nat) :
    Sheet F P → (Nat→Nat) → Nat → Store F → List (Invoice F P) →
    Sheet F P → (Nat→Nat) → Nat → Store F → List (Op F) → Prop where
  | halt {x : Sheet F P} {name : Nat→Nat} {top : Nat} {S : Store F}
      (m : Model x.line name top S) (room : top≤18*grand u) (small : width S<b) :
      Flight sc u b x name top S [] x name top S []
  | step {x y z : Sheet F P} {name final : Nat→Nat} {top high : Nat} {S T U : Store F}
      {e : Invoice F P} {ls : List (Invoice F P)} {es fs : List (Op F)}
      {a : Ready sc u x} {bill : Bill} {D E : Record}
      (m : Model x.line name top S) (room : top≤18*grand u) (small : width S<b)
      (sel : a.step=some y) (p : Debit a D y E bill) (issued : Issued u x bill D E e.tick)
      (part : Counted b S T es (fee D E e.tick) (2*x.line.width))
      (rest : Flight sc u b y (advance x y name top) (top+(fresh x y).length) T ls
        z final high U fs) :
      Flight sc u b x name top S (e::ls) z final high U (es++fs)

theorem compile (ch : Chain a D y₀ E bs ts ls) (track : Tracked u x D)
    (h : Model x.line name top S) (sp : Room u D top) (small : width S<b) :
    ∃ es T final high cost,
      Flight sc u b x name top S ls y₀ final high T es ∧
      Counted b S T es cost (ls.length*(12*grand u)) ∧
      cost+reward D+3*removals D ≤ ls.length+2*exposed ls+reward E+3*removals E := by
  induction ch generalizing name top S with
  | stop =>
    exact ⟨[],_,_,_,0,.halt h (sp.bound track) small,by rw [List.length_nil,Nat.zero_mul];exact Counted.nil _ _,by
      simp [exposed]⟩
  | @cons x a D y z E G bill bs ticket ts patch ls δ sel p issued _ _ _ _ ih =>
    obtain ⟨es,T,paid,next⟩:=exec p issued h b
    obtain ⟨fs,U,fin,hi,r,rest,steps,cost⟩:=ih p.next next (sp.next p) (paid.width small).1
    refine ⟨_,U,fin,hi,fee D E ticket+r,
      .step h (sp.bound track) small sel p issued paid rest,?_,?_⟩
    · apply (paid.plus steps).le (Nat.le_refl _)
      obtain ⟨_,act⟩:=track
      have bound:=(a.state.bounded act).2
      rw [List.length_cons,Nat.succ_mul ls.length];omega
    have monotone:=charge p
    have rem:=p.retires
    unfold exposed at *
    simp only [List.length_cons,List.map_cons,List.flatMap_cons,List.length_append,fee]
    omega

abbrev beginStore (x : Sheet F P) := FiveStore.initial (base x.line)

def Certified (sc : Scalars P) (u : Input F P) (b : Nat)
    (x : Sheet F P) (ls : List (Invoice F P)) (y : Sheet F P) :=
  ∃ es T final high j,
    Flight sc u b x (WordOrbit.Address.initial x) (axes x).length (beginStore x) ls y final high T es ∧
    Counted b (beginStore x) T es (56*grand u) (384*(grand u*grand u)) ∧
    FiveStoreBudget.run b (beginStore x) es=some (T,j) ∧ j*b+width T≤56*grand u ∧
    Model y.line final high T ∧ high≤18*grand u ∧ width T<b

theorem Flight.last (h : Flight sc u b x name top S ls y₀ final high T es) :
    Model y₀.line final high T ∧ high≤18*grand u ∧ width T<b := by
  induction h with
  | halt p q r => exact ⟨p,q,r⟩
  | step _ _ _ _ _ _ _ _ ih => exact ih

theorem phase {cur : Cursor sc u} (h : WordRelative.Source.Phase cur ls) (pos : 0<b) :
    Certified sc u b cur.x ls (WordRelative.Source.contactAt cur).x := by
  obtain ⟨D,E,bs,ts,track,ch⟩:=h.trace
  obtain ⟨es,T,fin,hi,cost,flight,steps,price⟩:=
    compile ch track (init cur.x) (Room.init cur.ok track) (b:=b) pos
  obtain ⟨len,_,_,units,_⟩:=ch.bounds track cur.busy
  obtain ⟨_,⟨_,final⟩,_⟩:=ch.accounts.1.driven.path.last track
  have a:=final.rewardBound
  have r:=final.removalCeiling
  have tot:=steps.le (c:=56*grand u) (k:=384*(grand u*grand u)) (by omega) (by
    apply Nat.le_trans (Nat.mul_le_mul_right _ len)
    rw [Nat.mul_mul_mul_comm 32 _ 12 _,show 32*12=384 by decide];exact Nat.le_refl _)
  obtain ⟨_,j,run,bound⟩:=tot.width pos
  change j*b+width T ≤ 0+56*grand u at bound
  rw [Nat.zero_add] at bound
  exact ⟨es,T,fin,hi,j,flight,tot,run,bound,flight.last⟩

#print axioms phase
end WordField
