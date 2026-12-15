import WordOrbit
/-! The physical splice lengths are the real indexed fork keys and
the real re-exposed direct constituents, not all descendants. -/
namespace WordOrbit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open BoardWalk BoardCalendar
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed

structure Slip where
  hide : List Nat
  showKeys : List Nat
  tick : Nat

def Blot (s : Frontline F P) (w v : Books P) (L : List Nat) :=
  if v.cs=w.cs then L=[] else
    ∃ i j, s.desk.meet=some (i,j) ∧ L=(s.desk.indexedFork i j).keys s.desk.s.g.block

theorem serve {s : Frontline F P} {w v : Books P}
    (p : Priced s w v D E) (known : v.cs≠w.cs → ∃ i j, s.desk.meet=some (i,j)) :
    ∃ L, Blot s w v L ∧ reward D+2*L.length≤reward E := by
  unfold Priced at p
  unfold Blot
  split
  next e => rw [ite_eq_left e] at p; exact ⟨[],rfl,by simp [p]⟩
  next e =>
    obtain ⟨i,j,h⟩ := known e
    rw [ite_eq_right e] at p
    exact ⟨_,⟨i,j,h,rfl⟩,by rw [p i j h];omega⟩

def Latch (sc : Scalars P) (u : Input F P) (q : Pocket F P) (L : List Nat) :=
  if q.result.spent then
    ∃ (pre : Frontline F P) (v : Books P) (r y t d : Nat) (xs : Legs) (app : Turnstile sc u pre v),
      Fork app.corner.family r y (conduit r xs) ∧
      pre.desk.s.before (conduit r xs)=some r ∧
      pre.desk.shelf.Fresh (pre.desk.tag (conduit r xs) t d) ∧
      q.result.book=v.folder pre.desk (conduit r xs) t d ∧
      L=(conduit r xs).keys pre.desk.s.g.block
  else L=[]

def Actual (sc : Scalars P) (u : Input F P) (x y : Sheet F P) (b : Bill) (m : Slip) :=
  m.tick=b.ticks ∧ m.showKeys.length=b.kids ∧
  if b.releases=0 then
    m.showKeys=[] ∧ Blot x.line x.book y.book m.hide
  else
    ∃ q : Pocket F P, y.line=q.result.front ∧ y.book=q.result.book ∧
      m.showKeys=q.result.kids ∧ Latch sc u q m.hide

theorem slip (p : Debit a D y E b) :
    ∃ m, Actual sc u x y b m ∧ reward D+2*m.hide.length≤reward E := by
  cases p.event with
  | edit selected paid =>
    obtain ⟨L,act,cost⟩ := serve paid (by
      intro ne
      cases h : x.line.desk.meet with
      | none => simp [Books.next,h] at ne
      | some pair => exact ⟨pair.1,pair.2,rfl⟩)
    exact ⟨⟨L,[],0⟩,⟨rfl,rfl,by simp only [Bill.edit,ite_true];exact ⟨True.intro,act⟩⟩,cost⟩
  | join hit _ _ paid =>
    obtain ⟨L,act,cost⟩ := serve paid (fun _ => ⟨_,_,hit⟩)
    exact ⟨⟨L,[],0⟩,⟨rfl,rfl,by simp only [Bill.edit,ite_true];exact ⟨True.intro,act⟩⟩,cost⟩
  | rise _ _ =>
    exact ⟨⟨[],[],0⟩,⟨rfl,rfl,by simp only [Bill.edit,ite_true];exact ⟨True.intro,by change Blot x.line x.book x.book [];simp [Blot]⟩⟩,
      Nat.le_refl _⟩
  | pulse _ _ _ _ =>
    exact ⟨⟨[],[],1⟩,⟨rfl,rfl,by simp only [Bill.pulse,ite_true];exact ⟨True.intro,by change Blot x.line x.book x.book [];simp [Blot]⟩⟩,
      Nat.le_refl _⟩
  | @release δ l q t d k E closed trail clean same names evt cap old paid =>
    have hot : ∃ L, Latch sc u q L ∧ reward D+2*L.length≤reward E := by
      unfold Latch
      unfold Finished at paid
      split
      next on =>
        rw [ite_eq_left on] at paid
        obtain ⟨pre,r,y,xs,app,tree,st,fr,bk,eq⟩ := paid
        exact ⟨_,⟨pre,_,r,y,t,d,xs,app,tree,st,fr,bk,rfl⟩,by rw [eq];omega⟩
      next off =>
        rw [ite_eq_right off] at paid
        exact ⟨[],rfl,by simp [paid]⟩
    obtain ⟨L,good,cost⟩ := hot
    refine ⟨⟨L,q.result.kids,1⟩,⟨rfl,rfl,?_⟩,cost⟩
    simp only [Bill.expire,Nat.one_ne_zero,ite_false]
    exact ⟨q,rfl,rfl,rfl,good⟩
#print axioms slip
end WordOrbit
