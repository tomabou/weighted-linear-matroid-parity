import PortRosterFuse
import PortClipVacant
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The stem and gate contact is a consequence of the actual fork
certificate. Its orientation is determined by the old sparse chart;
thus a non-source fold cannot reach the zero guard. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode mark)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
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

structure Key where
  rev : Bool
  donor : Nat
  gate : Nat
  row : Nat
  col : Nat

def key (a : Shelf F) (c : Clip) (p : Nat) : Key :=
  if p∈a.rows then ⟨false,p,c.gate,c.tip,c.bud⟩ else ⟨true,c.gate,p,c.bud,c.tip⟩

def edit (A : Nat→Nat→F) (c : Clip) (k : Key) :=
  StencilClipSpec.update A c.inside k.rev k.donor k.gate k.row k.col

variable {v₀ : PortPrefix.Book F P} {a : Shelf F} {c : Clip} {w : Key} {p : Nat}

omit [DecidableLE P] in
theorem contact (hs : Session t u z₀ sc A rs E q f x xs)
    (m : f.desk.meet=some (i,j)) (pr : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (stem : (clip q (f.desk.indexedFork i j) k).stem=some p) :
    Touch q.desk.shelf.M p (clip q (f.desk.indexedFork i j) k).gate := by
  unfold clip at stem ⊢
  rw [hs.desk] at stem ⊢
  have h := hs.armed.ready.live
  have fork := h.forkRead m pr
  exact h.links _ _ fork.root.1 (fork.root.2.2.trans stem)

structure Contact (a : Shelf F) (c : Clip) (p : Nat) : Prop where
  donor : (key a c p).donor∈a.rows
  gate : (key a c p).gate∈a.cols
  nz : a.M (key a c p).donor (key a c p).gate≠0

omit [DecidableEq F] in
theorem side (v : a.Sparse) (z : Touch a.M p c.gate) : Contact a c p := by
  rcases z with l|r
  · obtain ⟨b,d⟩ := v.2 _ _ l
    constructor <;> simp only [key,if_pos b] <;> assumption
  obtain ⟨b,d⟩ := v.2 _ _ r
  have neg : p∉a.rows := fun h=>Shelf.noCross v h d
  constructor <;> simp only [key,if_neg neg] <;> assumption

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Contact.position (v : Contact q.desk.shelf c p)
    (h : Prepared t u d S v₀ s x r q xs z₀) :
    let w := key q.desk.shelf c p
    w.donor<physical u.n ∧ w.gate<physical u.n ∧ eval s w.donor w.gate≠0 := by
  intro w
  have b := h.loaded.stock.high
  refine ⟨b _ (List.mem_append.mpr (.inl v.donor)),b _ (List.mem_append.mpr (.inr v.gate)),?_⟩
  rw [←h.matrix _ v.donor _ v.gate]
  exact v.nz

theorem initial {D : Job F P} (o : PortFreshBank.Opened t D x) :
    Zero (eval (FiveStore.initial (PortPivot.phase2 D.u D.d).M))
      (PortFreshPairs.queue D.N (lines D.u.m D.u.n)
        (PortLaunch.desk D.u D.sc t x).shelf.axes) := by
  have box := o.sorted.valid.sparse.2
  rw [FiveStore.initial_exact]
  intro k mem i hi
  have a : i∉(PortLaunch.desk D.u D.sc t x).shelf.axes := by
    obtain ⟨l,r,_⟩ := o.loaded.stock.unused _ mem
    rcases hi with rfl|rfl <;> assumption
  rw [o.sorted.panel] at box a
  constructor
  · intro j
    exact Classical.byContradiction (fun h=>a (List.mem_append.mpr (.inl (box i j h).1)))
  intro j
  exact Classical.byContradiction (fun h=>a (List.mem_append.mpr (.inr (box j i h).2)))

#print axioms contact
#print axioms Contact.position
#print axioms initial
end PortClip
