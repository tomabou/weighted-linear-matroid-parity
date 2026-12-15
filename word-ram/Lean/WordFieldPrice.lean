import WordFieldPhase
import WordCPUSource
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
open PortChart.Exit.Chronicle (reward dust tileRequest removals Priced)
open PortChart.Exit.RoundState.Rotor
open PortLedger (Record)
open WordAudit (Issued Tick)
variable {x y₀ z₀ : Sheet F P} {a : Ready sc u x} {bill : Bill} {D E G : Record}
  {ticket : Tick F P} {ts : List (Tick F P)} {ls : List (Invoice F P)} {bs : List Bill}


open WordRAM.Native (eventSlots)
variable {sl : Slip} {δ : Lex P}

theorem blotCost {s : Frontline F P} {v w : Books P}
    (paid : Priced s w v D E) (blot : Blot s w v sl.hide) :
    reward E≤reward D+2*sl.hide.length+2 := by
  unfold Priced at paid
  unfold Blot at blot
  split at paid
  · omega
  next diff =>
    rw [ite_eq_right diff] at blot
    obtain ⟨i,j,m,e⟩:=blot
    rw [paid _ _ m,e];exact Nat.le_refl _

def Local (x y : Sheet F P) (name : Nat→Nat) (top : Nat) (S : Store F)
    (inv : Invoice F P) (b : Nat) :=
  ∃ es T,Counted b S T es (4*eventSlots inv) (2*x.line.width) ∧
    Model y.line (advance x y name top) (top+(fresh x y).length) T

theorem ordinary (act : Single x.line y₀.line D E)
    (v : x.line.desk.shelf.Sparse) (h : Model x.line name top S)
    (price : reward E≤reward D+2*sl.hide.length+2) :
    Local x y₀ name top S ⟨sl,ticket,δ⟩ b := by
  obtain ⟨p,ds,c,cost⟩:=act
  obtain ⟨T,yes,endAt⟩ := c.execute h v (link (toFits h)) b
  exact ⟨_,T,yes.le (by simp only [eventSlots];omega) (Nat.zero_le _),endAt⟩

theorem localExec (p : Debit a D y₀ E bill) (issue : Issued u x bill D E ticket)
    (log : Actual sc u x y₀ bill sl)
    (h : Model x.line name top S) (b : Nat) (δ : Lex P) :
    Local x y₀ name top S ⟨sl,ticket,δ⟩ b := by
  have st:=a.state.mounted.st
  have v:=st.armed.ready.live.sparse
  have fits:=toFits h
  have memo:=log.2.2
  cases p.event with
  | edit selected paid =>
    simp only [Bill.edit,ite_true] at memo
    exact ordinary (edit st selected paid) v h (blotCost paid memo.2)
  | join hit same fr paid =>
    simp only [Bill.edit,ite_true] at memo
    exact ordinary (join st hit same fr paid) v h (blotCost paid memo.2)
  | rise no hit => exact ordinary (D:=D) (E:=D) ⟨_,_,rise _ _ _,by simp⟩ v h (by omega)
  | @pulse δ closed trail clean pay =>
    obtain ⟨T,done,et⟩:=pass trail h b
    let y:=x.pre.shift δ
    have ax : y.line.desk.shelf.axes=x.pre.line.desk.shelf.axes := rfl
    have same : y.line.desk.shelf.axes=x.line.desk.shelf.axes := trail.structural.2.2.2.1
    have eq (i : Nat) (m : live y.line i) : advance x y name top i=name i :=
      atOld _ _ _ (by change i∈axes x;unfold axes;rw [←same];exact m)
    refine ⟨_,T,done.le (Nat.zero_le _) (Nat.le_refl _),?_⟩
    change Model y.line (advance x y name top) _ _
    refine ⟨(link (y:=y) fits).toIndexed,?_,fun i j q=>et.blank _ _ (by omega),?_⟩
    · intro i m j n
      rw [eq _ m,eq _ n];exact et.eq _ m _ n
    apply et.own.mono
    rintro i d ⟨j,k,m,n,rfl,rfl,c⟩
    exact ⟨j,k,m,n,eq _ m,eq _ n,c⟩
  | @release δ l q t d k E closed trail clean same names evt cap old paid =>
    obtain ⟨T,done,et⟩:=pass trail h b
    have opening:=old.fieldPanel evt same names
    have units : ticket.units=(tileRequest u x.pre.line x.pre.book x.pre.routes x.pre.pages k).units := by
      rcases issue.origin with ⟨_,off⟩|⟨j,δ',eq,_,win,_⟩
      · contradiction
      have jk : j=k := Option.some.inj (win.symm.trans old.selected)
      subst j;rw [eq];rfl
    let y:=a.spent closed l δ t q
    have sameAxes : axes x.pre=axes x := trail.structural.2.2.2.1
    have agree:=link (y:=y) fits
    have shift : Agree x.pre.line y.line name (advance x y name top) top
        (top+(fresh x y).length) := by
      refine ⟨agree.toIndexed,agree.ge,?_,?_⟩
      · intro i m;apply agree.keep;change i∈axes x;rw [←sameAxes];exact m
      intro i n;apply agree.new;change i∉axes x;rw [←sameAxes];exact n
    obtain ⟨ops,U,applyOp,post⟩:=opening.execute et
      (a.before closed).state.mounted.st.armed.ready.live.sparse shift b
    exact ⟨_,U,(done.plus applyOp).le (by simp only [eventSlots,units];omega)
      (Nat.le_refl _),post⟩


#print axioms localExec
end WordField
