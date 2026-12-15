import PortRosterClip
import PortFreshSession
import PortWalkStart
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Physical pop followed by deterministic orientation and membership
writes. This is the intermediate state *before* the matrix edit. Only a
source fold may return Prepared immediately; a normal fold still needs
a border update of the old store. -/
namespace PortRosterFuse
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode mark)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Valid Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

def code (t : Table) := PortFreshBank.pop t ;;ₚ PortRoster.Stem.cmd t
def fee (N : Nat) := 42*N+31+PortRoster.Stem.amount N

structure Staged (t : Table) (u : Input F P) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (q : Log F P) (ys : List Nat) (e : Record)
    (sc : Scalars P) (A : L→Nat→F) (rs : List L) (E : List Nat) (f : Frontline F P) : Prop where
  resident : Resident t u d S q.desk.shelf.rows q.desk.shelf.cols v s x r
  session : Session t u e sc A rs E q f x ys

abbrev clip (q : Log F P) (c : Cutout) (k : Nat) := q.desk.tag c (2*k) (2*k+1)
def paid (n : Nat) := 400*(physical n*FiveBound.width n)

theorem price (hn : 0<n) : fee (physical n)≤paid n := by
  have := Nat.le_mul_of_pos_right (64*n) (FiveBound.width_pos hn)
  unfold paid fee PortRoster.Stem.amount PortRoster.Stem.rank PortRoster.fee physical
  omega

theorem stage
    (h : Prepared t u d S v s x r q xs z₀) (hs : Session t u z₀ sc A rs E q f x xs)
    (m : f.desk.meet=some (i,j)) (p : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (dir : f.desk.route f.mark (f.desk.indexedFork i j)=.fuse)
    (val : Valid (lines u.m u.n) z₁) (actual : demand z₁=demand z₀+1)
    (old : z₁.start=z₀.start)
    (arg : x.index 24=encode (clip q (f.desk.indexedFork i j) 0).stem) :
    ∃ y k ys, Runs sc u (code t) x y (fee (physical u.n)) ∧
      (∃ w, PortFreshBank.Frame t u x w ∧ PortRoster.Merge.Safe t u w y) ∧
      xs=k::ys ∧ y.index 22=2*k ∧ y.index 23=2*k+1 ∧ 2*k+1<physical u.n ∧
      y.index 24=x.index 24 ∧
      History sc q (q.fold (f.desk.indexedFork i j) (2*k) (2*k+1)) ∧
      (f.fuseAt i j (2*k) (2*k+1)).desk.stock<f.desk.stock ∧
      Staged t u d S v s y (mark r q.desk.shelf (clip q (f.desk.indexedFork i j) k))
        (q.fold (f.desk.indexedFork i j) (2*k) (2*k+1)) ys z₁ sc A rs E
        (f.fuseAt i j (2*k) (2*k+1)) := by
  obtain ⟨w,k,ys,a,g,rfl,l,b,small,path,progress,session⟩ := hs.fuse m p dir val actual old
  have lay := h.loaded.space
  have fresh := (h.loaded.stock.toReady.fresh (f.desk.indexedFork i j)).1
  have bounds := PortFreshBank.before t u
  have keep24 : w.index 24=x.index 24 := g.low _ (by decide) (by omega)
  have idx : w.index 24=encode (clip q (f.desk.indexedFork i j) k).stem := keep24.trans arg
  have range : ∀ i∈q.desk.shelf.rows,i<64*u.n :=
    fun i a => h.loaded.stock.high _ (List.mem_append.mpr (.inl a))
  have mem := g.space lay
  obtain ⟨y,H,Fm,data,all⟩ := PortRoster.Stem.run sc mem.toLayout
    (g.encoded h.resident.data) h.resident.all range idx l b
    (Nat.lt_trans (Nat.lt_succ_self _) small) small fresh
  have e := Fm.frame
  have q' := e.layout mem.toLayout
  have h' := h.resident.banks
  refine ⟨y,k,ys,a.seq H,⟨_,g,Fm⟩,rfl,(e.arg (by decide) (by decide)).trans l,
    (e.arg (by decide) (by decide)).trans b,small,(e.arg (by decide) (by decide)).trans keep24,
    path,progress,⟨⟨e.tracks (g.tracks h'.tracked),e.manifest (g.manifest h'.manifest),
      Nat.le_trans (Nat.le_add_right _ _) q'.room⟩,
      e.buffer mem.toLayout (g.buffer lay h.resident.buffer),h.resident.old,
      e.res.trans (g.res.trans h.resident.empty),q',data,all⟩,
    session.desk,session.armed,session.ready.roster e,session.meter,session.cover,session.reverse⟩

omit [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Staged.restore (h : Staged t u d S v s x r q xs z₀ sc A rs E f)
    (M : ∀ i∈q.desk.shelf.rows,∀ j∈q.desk.shelf.cols,q.desk.shelf.M i j=eval s i j) :
    Prepared t u d S v s x r q xs z₀ :=
  ⟨h.resident,h.session.ready,h.session.meter,M⟩

theorem source {c : Cutout} {r' : Roster}
    (h : Prepared t u d S v s x r q xs z₀)
    (after : Staged t u d S v s y r' (q.fold c (2*k) (2*k+1)) ys z₁ sc A rs E g)
    (empty : (clip q c k).stem=none) :
    Prepared t u d S v s y r' (q.fold c (2*k) (2*k+1)) ys z₁ := by
  have eq : (q.fold c (2*k) (2*k+1)).desk.shelf=q.desk.shelf := by
    change q.desk.shelf.applyClip (clip q c k)=_
    rw [Shelf.applyClip,empty]
  apply after.restore
  rw [eq]
  exact h.matrix

omit [Field F] [DecidableEq F] [IntModule P] [LE P] in
theorem stable (st : ∃ w, PortFreshBank.Frame t u x w ∧ PortRoster.Merge.Safe t u w y)
    (j : Nat) (hi : PortFreshBank.top t u≤j) : y.index j=x.index j := by
  obtain ⟨w,f,g⟩ := st
  have := PortRoster.bounds t u
  have l : extent t u+64*u.n≤j := by
    unfold PortFreshBank.top PortFreshBank.base physical at hi
    omega
  exact (g.keep _ (by omega) (.inr l)).trans (f.same _ (by omega) (.inr hi))

#print axioms stable
#print axioms stage
#print axioms source
end PortRosterFuse
