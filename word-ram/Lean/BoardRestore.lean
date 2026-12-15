import BoardConduit
/-!
# General negative retirement

No post-opening reachability, matching, orientation, price decomposition,
branch choice, receiver transfer, source path, or fresh-name facts are
inputs. All geometry, matching and catalogue obligations are on the
pre-retirement chart and pre-existing constituent labels. The intermediate
split frame in Resting only reindexes those labels, not their prices.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs} [DecidableEq F] [DecidableEq P]

def Log.finishArm (z : Log F P) (r p : Nat) (xs : Legs) (t d : Nat) :=
  if mustFold z.desk p r then z.fold (conduit r xs) t d else z

def Log.restore (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (δ : Lex P) (q : Tiles) (pool : Nat → Roster)
    (g r t d : Nat) :=
  let pair := orient b k r g (q.mate q.t) m
  let legs := itinerary q b k g r m
  (s.openArm b k m δ q pool r pair.2 legs).finishArm r pair.2 legs t d

structure Restored (s z : Log F P) (sc : Scalars P) (δ : Lex P) (kids : List Nat) : Prop where
  history : History sc (s.tick δ) z
  live : z.desk.LiveState sc
  idle : z.desk.waiting ⊆ s.desk.waiting ++ kids
  debit : z.desk.stock ≤ s.desk.stock + (2*kids.length+1)
  distinct : (s.desk.waiting ++ kids).Nodup

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
include h a lay

theorem finish (seq : Along q G pool g e p xs)
    (ready : Partial (Z).desk sc) (rig : Rigid q G b)
    (guards : RebuildGateGeometry.GateRule b.w b.M k) (names : s.FreePair t d) :
    Restored s ((Z).finishArm r p xs t d) sc δ (s.remaining b k m q xs) := by
  have sub : (Z).desk.waiting ⊆ s.desk.waiting ++ s.remaining b k m q xs :=
    fun _ hi => (h.counts a lay).mem_iff.mp hi
  have nd := Log.separate (s:=s) (b:=b) (m:=m) (q:=q) (xs:=xs)
  have test : Log.mustFold (Z).desk p r = true ↔ Signal (Z).desk r p := by
    unfold Log.mustFold
    rw [decide_eq_true_eq]
    exact Iff.rfl
  unfold Log.finishArm
  split
  next yes =>
    have v := h.unsealed a lay seq ready rig guards
    have tree := h.fork a lay v
    obtain ⟨ot,od,diff,ut,ud⟩ := free (q:=q) (pool:=pool) (p:=p) (xs:=xs) a names
    have fresh : (Z).desk.shelf.Fresh ((Z).desk.tag (conduit r xs) t d) := ⟨ot,od,diff⟩
    have plan := v.book.plan rfl rfl tree (v.free fresh)
    have live := v.clipped rfl rfl tree (h.outside a lay) (test.mp yes).1 fresh
    have idle : ((Z).fold (conduit r xs) t d).desk.waiting ⊆
        s.desk.waiting ++ s.remaining b k m q xs :=
      fun _ hi => sub (Desk.waitingLocal (e:=.fuse) fresh hi)
    exact ⟨.thenDo h.history (.contract v.book plan fresh ut ud),live.1,idle,
      Desk.released (fun _ mi => List.mem_append.mp (idle mi)),nd⟩
  next no =>
    exact ⟨h.history,h.clear a lay seq ready rig guards (mt test.mpr no),sub,h.debit a lay,nd⟩

#print axioms finish
end Thread

theorem Break.restore (a : Break s b k r g m sc δ) (good : Healthy b)
    (lay : Inside q G b k g) (rig : Rigid q G b) (geo : Intact s b k q)
    (f : Faces q b.M pool)
    (roster : ∀ l ∈ q.units,
      (s.spread b k m δ q (orient b k r g (q.mate q.t) m).2 (itinerary q b k g r m).length).desk.Resting
        sc (pool l) (s.offset+l))
    (names : s.FreePair t d) :
    Restored s (s.restore b k m δ q pool g r t d) sc δ
      (s.remaining b k m q (itinerary q b k g r m)) := by
  have good := ParentReady.ofHealthy good m
  have h := a.thread good lay f
  exact h.finish a lay (lay.sequence f) (h.partialState a lay good geo f roster) rig good.guards names

#print axioms Break.restore
end BoardCalendar
