import BoardCasing
/-!
A deterministic exit case is decided by the actual support and price.
Both exits return their real owner directory, all dormant records,
the calendar and a fresh normalized station. No work is delegated
to a future event search.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {s : Frontline F P} {sc : Scalars P} {w : Books P}

open BoardWalk ParitySenderTrack ParityGrowthFork ParityUnits
open ForestLine.Executable.Desk (Response)
variable {l z : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}

structure Settlement (F P : Type) where
  log : Log F P
  tags : Nat→Option Nat
  pool : Nat→Roster
  book : Books P
  kids : List Nat
  spent : Bool

namespace Settlement
variable {ans : Settlement F P}

def front (a : Settlement F P) : Frontline F P := ⟨a.log.desk,a.tags,a.pool⟩
variable [DecidableEq P]
structure Sound (a : Settlement F P) (sc : Scalars P) (u : Input F P)
    (l : Log F P) (δ : Lex P) : Prop where
  mounted : Mounted sc u a.front a.book
  fees : SoftRestored l a.log sc δ a.kids

def done (z : Log F P) (mark : Nat→Option Nat) (pool : Nat→Roster)
    (w : Books P) (kids : List Nat) (xs : Legs) (r p t d : Nat) : Settlement F P :=
  let c := conduit r xs
  if Log.mustFold z.desk p r then
    ⟨z.fold c t d,Response.fuse.next z.desk c d mark,pool,w.folder z.desk c t d,kids,true⟩
  else ⟨z,mark,pool,w,kids,false⟩

omit [DecidableLE P] in
theorem spentDone :
    (done z mark pool w kids xs r p t d).spent=Log.mustFold z.desk p r := by
  unfold done
  split
  · exact (show _ from ‹Log.mustFold z.desk p r=true›.symm)
  exact (Bool.eq_false_iff.mpr ‹_›).symm

omit [DecidableLE P] in
theorem kidsDone : (done z mark pool w kids xs r p t d).kids=kids := by
  unfold done;split <;> rfl

variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem sound (h : Turnstile sc u ⟨z.desk,mark,pool⟩ w)
    (tree : Fork h.corner.family r p (conduit r xs))
    (diff : ParityGuard.Outside z.desk.s.g r p)
    (cold : ¬Signal z.desk r p → z.desk.LiveState sc)
    (path : Adjust sc (l.tick δ) z)
    (queue : z.desk.waiting ⊆ l.desk.waiting ++ kids)
    (nd : (l.desk.waiting ++ kids).Nodup)
    (names : Log.mustFold z.desk p r=true → z.FreePair t d) :
    (done z mark pool w kids xs r p t d).Sound sc u l δ := by
  have test : Log.mustFold z.desk p r=true ↔ Signal z.desk r p := by
    rw [Log.mustFold,decide_eq_true_eq]
    exact Iff.rfl
  unfold done
  split
  next hot =>
    obtain ⟨ot,od,sep,ut,ud⟩ := names hot
    have fresh : z.desk.shelf.Fresh (z.desk.tag (conduit r xs) t d) := ⟨ot,od,sep⟩
    have ready := (h.fold tree Log.closedStem fresh diff (test.mp hot).1).1
    have plan := h.corner.book.plan (b:=h.corner.family) rfl rfl tree (h.corner.free fresh)
    have wait : (z.fold (conduit r xs) t d).desk.waiting ⊆ l.desk.waiting ++ kids :=
      fun _ h=>queue (Desk.waitingLocal (e:=.fuse) fresh h)
    refine ⟨ready,⟨.thenDo path (.edits (.contract h.corner.book plan fresh ut ud)),
      ready.st.armed.ready.live,wait,?_,nd⟩⟩
    exact Desk.released (fun _ m=>List.mem_append.mp (wait m))
  next nope =>
    have live := cold (mt test.mpr nope)
    exact ⟨h.close live,⟨path,live,queue,Desk.released (fun _ m=>List.mem_append.mp (queue m)),nd⟩⟩

#print axioms spentDone
#print axioms kidsDone
#print axioms sound
end Settlement
end PortChart.Exit

