import PortPriceTies
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact positive shift and zero-tie laws. The first-event inequality
bounds every falling cut. The zero-cap equivalence includes every
minimizer, without any implicit uniqueness hypothesis. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}

variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
set_option linter.unusedSectionVars false


namespace Listed
variable (q : Listed s w) (h : Station sc u s w)
include q h

theorem clear (free : w.cap s.desk s.mark≠some 0) : LivePrice s w := by
  intro k m
  rcases q _ m with yes|rise|fall
  · exact .inl yes
  · exact .inr rise
  left
  have n : w.q k≠0 := fun e=>free (h.atZero.mpr ⟨k,m,fall,e⟩)
  have := h.escrow.ledger.nonneg _ m
  grind

theorem unexpired (m : k∈w.cs) (pos : 0<δ) (off : w.falling s.desk s.mark k≠true) :
    0<(w.tick s.desk s.mark δ).q k := by
  rcases q k m with old|up|f
  · have := h.offRate m off pos.1
    grind
  · have := h.escrow.ledger.nonneg _ m
    rw [h.positiveRate m up δ]
    grind
  contradiction

theorem classify (m : k∈w.cs) (pos : 0<δ) (limit : w.limit s.desk s.mark δ) :
    0<(w.tick s.desk s.mark δ).q k ∨ Mature s w δ k := by
  by_cases fall : w.falling s.desk s.mark k=true
  · have bound := limit k m fall
    rw [h.negativeRate m fall δ]
    exact (show 0<w.q k-δ ∨ w.q k+w.q k=δ+δ by grind).imp_right
      (fun e=>⟨m,fall,e⟩)
  exact .inl (q.unexpired h m pos fall)

theorem zero (m : k∈w.cs) (pos : 0<δ) :
    (w.tick s.desk s.mark δ).q k=0 ↔ Mature s w δ k := by
  refine ⟨fun z=>?_,fun d=>Books.zeroAt h.escrow.toNetwork m d.2.1 d.2.2⟩
  by_cases fall : w.falling s.desk s.mark k=true
  · rw [h.negativeRate m fall δ] at z
    exact ⟨m,fall,by grind⟩
  have := q.unexpired h m pos fall
  grind

theorem due (pos : 0<δ) :
    DueNow (s.shift δ) (w.tick s.desk s.mark δ) k ↔ Mature s w δ k :=
  ⟨fun d=>(q.zero h d.1 pos).mp d.2.2,
    fun d=>⟨d.1,d.2.1,(q.zero h d.1 pos).mpr d⟩⟩

variable (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
include timed pos

theorem clock : Listed (s.shift δ) (w.tick s.desk s.mark δ) := by
  intro k mk
  have bound := Books.capExact ((Desk.exactly h.armed.ready.live.sparse).mp timed)
  exact (q.classify h mk pos bound).imp_right (fun d=>.inr d.2.1)

theorem all : (w.tick s.desk s.mark δ).paidAll ↔ w.cap s.desk s.mark≠some (δ+δ) := by
  have first := (Desk.exactly h.armed.ready.live.sparse).mp timed
  constructor
  · intro paid eq
    obtain ⟨k,_,m,f,key⟩ := Books.capRead eq
    have zero := Books.zeroAt h.escrow.toNetwork m f key
    have a := paid k m
    rw [zero] at a
    exact a.2 a.1
  intro ne k m
  refine (q.classify h m pos (Books.capExact first)).resolve_right ?_
  rintro ⟨_,f,key⟩
  obtain ⟨v,e,le⟩ := Books.capBelow (w:=w) (a:=s.desk) (mark:=s.mark) m f
  have lt := first.2 _ (.inl e)
  exact ne ((show v=δ+δ by grind) ▸ e)

theorem arrears :
    (w.tick s.desk s.mark δ).cap (s.shift δ).desk (s.shift δ).mark=some 0 ↔
    w.cap s.desk s.mark=some (δ+δ) := by
  have first := (Desk.exactly h.armed.ready.live.sparse).mp timed
  have bound := Books.capExact first
  let z := w.tick s.desk s.mark δ
  constructor
  · intro e
    obtain ⟨k,_,m,f,v⟩ := Books.capRead e
    have nonneg := h.ports.tickSafe h.escrow pos.1 bound m
    have key : z.q k=0 := by unfold z;grind
    have d := (q.zero h m pos).mp key
    obtain ⟨v,e,le⟩ := Books.capBelow (w:=w) (a:=s.desk) (mark:=s.mark) d.1 d.2.1
    have lt := first.2 _ (.inl e)
    have atTop := d.2.2
    exact (show v=δ+δ by grind) ▸ e
  intro eq
  obtain ⟨k,_,m,f,key⟩ := Books.capRead eq
  have due : DueNow (s.shift δ) z k := (q.due h pos).mpr ⟨m,f,key⟩
  obtain ⟨v,e,le⟩ := Books.capBelow (w:=z) (a:=(s.shift δ).desk) (mark:=(s.shift δ).mark) due.1 due.2.1
  obtain ⟨j,_,mj,_,win⟩ := Books.capRead e
  have nonneg : 0≤z.q j := h.ports.tickSafe h.escrow pos.1 bound mj
  have zero := due.2.2
  exact (show v=0 by grind) ▸ e

#print axioms clear
#print axioms classify
#print axioms due
#print axioms clock
#print axioms all
#print axioms arrears
end Listed
end PortChart.Exit
