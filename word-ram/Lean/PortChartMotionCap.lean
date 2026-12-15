import PortChartMotionStep

/-! An executable event cap computed only from the present owner array. A hit gives an actual backward owner that is exactly zero after movement; with no backward units the cap is identically absent. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ParityGuard (Closed)
variable {s : Frontline F P}

def Forward (a : Desk F P) (mark : Nat → Option Nat) : Prop :=
  ∀ k d,mark k=some d→a.s.g.role d=.minus

structure Station (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) : Prop where
  armed : s.Armed sc (normalized u) u.rows (ends (graph u))
  escrow : Escrow sc u s.desk s.mark w
  shield : Shield s.desk s.pool
  ports : Ports s.desk s.mark w
  plain : Plain u s.desk s.mark

omit [DecidableEq F] [LE P] [DecidableLE P] in
theorem Plain.ticked (h : Plain u a mark) (δ : Lex P) : Plain u (a.bump δ) mark :=
  ⟨h.root,h.tiny,h.align⟩

namespace Books

/-- Single linear extremum on stored owner identifiers. -/
def winner (w : Books P) (a : Desk F P) (mark : Nat → Option Nat) :=
  ParityEnumerate.best (w.falling a mark) w.q w.cs

def cap (w : Books P) (a : Desk F P) (mark : Nat → Option Nat) :=
  (w.winner a mark).map (fun k=>w.q k+w.q k)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem notFalling (f : Forward a mark) (k : Nat) : w.falling a mark k=false := by
  unfold falling
  cases h : mark (a.s.g.block (w.link k).1) with
  | none => rfl
  | some d => simp [f _ _ h]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem fallRead (h : w.falling a mark k=true) :
    ∃ d,mark (a.s.g.block (w.link k).1)=some d ∧ (d=(w.link k).1 ∨ d=(w.link k).2) ∧
      a.s.g.role d=.plus := by
  unfold falling at h
  cases e : mark (a.s.g.block (w.link k).1) with
  | none => rw [e] at h;contradiction
  | some d =>
    rw [e] at h
    exact ⟨d,rfl,of_decide_eq_true h⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]
omit [Field F] [DecidableEq F] [DecidableLE P] in
theorem zeroAt (h : Network u a mark w) (m : k∈w.cs) (fall : w.falling a mark k=true)
    (atCap : w.q k+w.q k=δ+δ) : (w.tick a mark δ).q k=0 := by
  obtain ⟨d,key,edge,plus⟩ := fallRead fall
  have ne : (w.link k).1≠(w.link k).2 :=
    fun e=>(h.own k m k m).mpr rfl (congrArg _ e)
  simp only [tick,velocity,←h.inner k m,key,plus,move]
  split <;> split <;> grind

omit [Field F] [DecidableEq F] [IntModule P] [OrderedAdd P] in
theorem won (h : w.winner a mark=some k) : k∈w.cs ∧ w.falling a mark k=true ∧
    ∀ l∈w.cs,w.falling a mark l=true→w.q k≤w.q l := by
  have s := ParityEnumerate.best_spec (w.falling a mark) w.q w.cs
  unfold winner at h
  rw [h] at s
  exact s

omit [Field F] [DecidableEq F] [OrderedAdd P] in
theorem capFree (f : Forward a mark) : w.cap a mark=none := by
  unfold cap
  cases h : w.winner a mark with
  | none => rfl
  | some k => exact False.elim (Bool.false_ne_true ((notFalling f _).symm.trans (won h).2.1))

omit [Field F] [DecidableEq F] in
theorem capBelow (m : k∈w.cs) (f : w.falling a mark k=true) :
    ∃ t,w.cap a mark=some t ∧ t≤w.q k+w.q k := by
  unfold cap
  cases h : w.winner a mark with
  | none =>
    have s := ParityEnumerate.best_spec (w.falling a mark) w.q w.cs
    unfold winner at h
    rw [h] at s
    exact False.elim (s _ m f)
  | some l =>
    have := (won h).2.2 k m f
    exact ⟨_,rfl,by grind⟩

omit [Field F] [DecidableEq F] [OrderedAdd P] in
theorem capRead {v : Lex P} (e : w.cap a mark=some v) :
    ∃ k,w.winner a mark=some k ∧ k∈w.cs ∧ w.falling a mark k=true ∧ w.q k+w.q k=v := by
  obtain ⟨k,m,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨k,m,(won m).1,(won m).2.1,rfl⟩

omit [DecidableEq F] in
theorem capExact (first : ParityGuard.First a.s.g (fun z=>w.cap a mark=some z)
    a.shelf.M (δ+δ)) : w.limit a mark δ := by
  intro k m fall
  obtain ⟨v,e,le⟩ := capBelow m fall
  exact Std.le_trans (first.2 _ (.inl e)) le

#print axioms zeroAt
#print axioms capExact
end Books

namespace Station
variable [Std.IsLinearOrder P] [OrderedAdd P] (c : Station sc u s w)
include c

theorem tick (live : (s.desk.bump δ).LiveState sc) (pos : 0≤δ)
    (hold : w.limit s.desk s.mark δ) :
    Station sc u (s.shift δ) (w.tick s.desk s.mark δ) := by
  have b := c.armed.ready
  exact ⟨c.armed.ticked δ live,c.ports.tick c.escrow c.plain b.table b.live b.side
    c.shield.openEdges live pos hold,c.shield.tick δ,c.ports.ticked,c.plain.ticked δ⟩

theorem ordered {R C : List Nat}
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (rows : R.Perm s.desk.shelf.rows) (cols : C.Perm s.desk.shelf.cols)
    (pos : ∀ k∈w.cs,w.falling s.desk s.mark k=true→0<w.q k)
    (step : s.desk.orderedTime (w.cap s.desk s.mark) R C sc=some δ) :
    0<δ ∧ Station sc u (s.shift δ) (w.tick s.desk s.mark δ) ∧
      ((∃ k, w.winner s.desk s.mark=some k ∧ k∈w.cs ∧ w.falling s.desk s.mark k=true ∧
        (w.tick s.desk s.mark δ).q k=0) ∨
      ¬Closed (s.shift δ).desk.s.g (s.shift δ).desk.shelf.M) := by
  have ok : ∀ t,w.cap s.desk s.mark=some t→0<t := by
    intro t m
    obtain ⟨k,_,q,fall,rfl⟩ := Books.capRead m
    have := pos k q fall
    grind
  obtain ⟨_,hp,live,goal⟩ := c.armed.ordered closed rows cols ok step
  have sparse := c.armed.ready.live.sparse
  rw [Desk.order_eq sparse rows cols] at step
  have bound := Books.capExact ((Desk.exactly sparse).mp step)
  refine ⟨hp,c.tick live.ready.live (by grind) bound,goal.imp_left ?_⟩
  intro m
  obtain ⟨k,won,q,fall,e⟩ := Books.capRead m
  exact ⟨k,won,q,fall,Books.zeroAt c.escrow.toNetwork q fall e⟩

theorem orderedForward {R C : List Nat}
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (rows : R.Perm s.desk.shelf.rows) (cols : C.Perm s.desk.shelf.cols)
    (f : Forward s.desk s.mark)
    (step : s.desk.orderedTime none R C sc=some δ) :
    0<δ ∧ Station sc u (s.shift δ) (w.tick s.desk s.mark δ) ∧
      ¬Closed (s.shift δ).desk.s.g (s.shift δ).desk.shelf.M := by
  have hn : ∀ k,w.falling s.desk s.mark k≠true :=
    fun k e=>Bool.false_ne_true ((Books.notFalling f k).symm.trans e)
  rw [←Books.capFree (w:=w) f] at step
  obtain ⟨hp,st,end'⟩ := c.ordered closed rows cols (fun _ _ x=>False.elim (hn _ x)) step
  exact ⟨hp,st,end'.resolve_left (fun ⟨k,_,_,q,_⟩=>hn k q)⟩

#print axioms ordered
#print axioms orderedForward
end Station
end Exit
end PortChart
