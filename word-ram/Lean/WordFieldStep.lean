import WordFieldRelease
import WordFieldSweep
/-! Single-debit simulation with real width-triggered resets and no
assumption identifying the semantic and physical dummy names. -/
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
open PortChart.Exit.Chronicle (reward dust tileRequest removals)
open PortChart.Exit.RoundState.Rotor
open PortLedger (Record)
open WordAudit (Issued Tick)
variable {x y₀ z₀ : Sheet F P} {a : Ready sc u x} {bill : Bill} {D E G : Record}
  {ticket : Tick F P} {ts : List (Tick F P)} {ls : List (Invoice F P)} {bs : List Bill}

theorem Opening.execute {next : Nat→Nat} {high : Nat}
    (opn : Opening s z i j d k) (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (a : Agree s z name next top high) (b : Nat) :
    ∃ es T,Counted b S T es (4+2*k) 0 ∧ Model z next high T := by
  obtain ⟨y,p,lost,sp,subset,both,del,post,bound⟩:=opn
  have hold : Agree s y name name top top :=
    ⟨⟨fun i m=>h.lt _ (subset i m),fun i j m n=>h.inj _ _ (subset i m) (subset j n)⟩,
      Nat.le_refl _,fun _ _ _=>rfl,fun i no m=>False.elim (no (subset i m))⟩
  have switch : Agree y z name next top high :=
    ⟨a.toIndexed,a.ge,fun i m n=>a.keep _ (subset i m) n,
      fun i no n=>a.new _ (fun e=>no (both i n e)) n⟩
  obtain ⟨U,bare,mid⟩:=del.execute h v hold b
  obtain ⟨T,hot,final⟩:=post.execute mid sp switch b
  exact ⟨_,T,(bare.plus hot).le (by rw [List.length_cons,List.length_nil];omega) (Nat.le_refl _),final⟩

def fee (D E : Record) (ticket : Tick F P) := 1+3*(removals E-removals D)+2*ticket.units.length+(reward E-reward D)

def Segment (x y : Sheet F P) (name : Nat→Nat) (top : Nat) (S : Store F)
    (D E : Record) (ticket : Tick F P) (b : Nat) :=
  ∃ es T,Counted b S T es (fee D E ticket) (2*x.line.width) ∧
    Model y.line (advance x y name top) (top+(fresh x y).length) T

theorem toFits (h : Model x.line name top S) : Fits x name top :=
  ⟨h.lt,fun i m j n=>h.inj i j m n⟩

theorem easy (act : Single x.line y₀.line D E)
    (v : x.line.desk.shelf.Sparse) (h : Model x.line name top S) :
    Segment x y₀ name top S D E ticket b := by
  obtain ⟨p,ds,c,cost⟩:=act
  obtain ⟨T,yes,endAt⟩ := c.execute h v (link (toFits h)) b
  exact ⟨_,T,yes.le (by unfold fee;omega) (Nat.zero_le _),endAt⟩

theorem exec (p : Debit a D y₀ E bill) (issue : Issued u x bill D E ticket)
    (h : Model x.line name top S) (b : Nat) :
    Segment x y₀ name top S D E ticket b := by
  have st:=a.state.mounted.st
  have v:=st.armed.ready.live.sparse
  have fits:=toFits h
  have rem:=p.retires
  cases p.event with
  | edit selected paid => exact easy (edit st selected paid) v h
  | join hit same fr paid => exact easy (join st hit same fr paid) v h
  | rise no hit => exact easy ⟨_,_,rise _ _ _,by simp⟩ v h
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
    exact ⟨_,U,(done.plus applyOp).le (by unfold fee;rw [units];simp only [Bill.expire] at rem;omega)
      (Nat.le_refl _),post⟩

#print axioms exec
end WordField
