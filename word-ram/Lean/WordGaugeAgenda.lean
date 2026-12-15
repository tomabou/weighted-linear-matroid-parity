import WordGaugeParent
namespace WordOrbit.Parent
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open Reopen WordRelative.Source WordOrbit.Packed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T : TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
  {s v : Frontline F P} {w W : Books P} {i j k d t n r : Nat} {c : Cutout}

open BoardCalendar BoardWalk
variable {N p e : Nat} {g h : Book P} {prev : Nat→Nat} {A : Desk F P}
  {pool : Nat→Roster} {q : Tiles} {xs : Legs} {l : Log F P}

structure Agenda where
  old : Nat
  new : Nat
  write : Legs

def small (xs : Legs) : Agenda := ⟨0,0,xs⟩
def Used (N : Nat) (g : Book P) (d e : Nat) (prev : Nat→Nat) :=
  ∀i,g.g.role i=.plus → prev (g.g.block i)=Book.reroute d e ((g.prev (g.g.block i)).getD N)

def Valid (N : Nat) (g h : Book P) (r : Agenda) :=
  ∀prev,Used N g r.old r.new prev → Matches N h (update prev r.write)

theorem Used.none (m : Used N g 0 0 prev) : Matches N g prev := by
  intro i z;rw [m _ z];unfold Book.reroute;grind

theorem stop (N : Nat) (g : Book P) : Valid N g g (small []) :=
  fun _ a=>Used.none a

theorem fuse : Valid N g (g.fold c t d) (small [line N g c]) :=
  fun _ a=>folded (Used.none a)

theorem rise (a : Roster) : Valid N g (g.wake a r i) (small [(g.g.block i,r)]) :=
  fun _ v=>wake (Used.none v) a

theorem turn (sd : g.g.role d=.plus) (dN : d<N) :
    Valid N g (g.reorient d) ⟨d,g.entry d,[]⟩ := by
  intro f m i si
  change f (g.g.block i)=((g.prev (g.g.block i)).map (Book.reroute d (g.entry d))).getD N
  obtain ⟨j,s,k⟩:∃j,g.g.role j=.plus ∧ g.g.block i=g.g.block j:=by
    by_cases h:g.g.block i=g.g.block d
    · exact ⟨d,sd,h⟩
    exact ⟨i,by simp only [Book.reorient,ite_eq_right h] at si;exact si,rfl⟩
  rw [k,m _ s,redirect dN]

theorem unfoldArm {z : RebuildLive.State F (Lex P)} {mk : k∈z.w.keys} {δ : Lex P}
    (bound : RebuildMove.bud z.w k<N)
    (m : Used N l.desk.s (RebuildMove.bud z.w k) p prev) :
    Matches N (l.openArm z k mk δ q pool r p xs).desk.s
      (update prev (script (l.spread z k mk δ q p xs.length).desk.s.g.block r xs)) := by
  apply cascade
  intro i si
  have active:=si
  rw [Log.splitRole] at active
  split at active
  · contradiction
  next ne=>
    rw [Log.splitKey,ite_eq_right ne,m _ active,redirect bound]
    rfl

def finish (N : Nat) (l : Log F P) (r p : Nat) (xs : Legs) :=
  if Log.mustFold l.desk p r then [line N l.desk.s (conduit r xs)] else []

theorem paid {cells : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
    (h : Matches N l.desk.s prev) :
    Matches N (Settlement.done l mark cells w kids xs r p t d).front.desk.s
      (update prev (finish N l r p xs)) := by
  unfold Settlement.done finish
  split
  · exact folded h
  exact h

theorem dim (m : Matches N l.desk.s prev) : Matches N (l.shade pool).desk.s prev :=
   fun i h=>m i (Desk.dimPlus.mp h)

theorem join {resp : Desk.Response} (valid : A.Admissible sc c resp)
    (bound : ∀i,A.s.g.role i=.plus→i<N) :
    ∃u:Agenda,Valid N A.s (resp.apply A c t d).s u ∧ u.write.length≤1 := by
  cases valid with
  | fuse => exact ⟨_,fuse,Nat.le_refl _⟩
  | swing turn _ _=>exact ⟨_,WordOrbit.Parent.turn turn.sends (bound _ turn.sends),Nat.zero_le _⟩
  | scrub=>exact ⟨_,stop _ _,Nat.zero_le _⟩

#print axioms unfoldArm
#print axioms join
end WordOrbit.Parent
