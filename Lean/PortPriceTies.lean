import PortLibraryRun
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Accounting for *all* simultaneous deadlines. A zero cut either
belongs to the current minus bud and will rise on a strict tick, or
is already a due plus bud. The latter are the entire pending list,
not just the one identifier returned by the minimum scan. -/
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


def Rising (s : Frontline F P) (w : Books P) (k : Nat) : Prop :=
  ∃ d,s.mark (s.desk.s.g.block (w.link k).1)=some d ∧
    (d=(w.link k).1 ∨ d=(w.link k).2) ∧ s.desk.s.g.role d=.minus

def LivePrice (s : Frontline F P) (w : Books P) : Prop :=
  ∀ k∈w.cs,0<w.q k ∨ Rising s w k

def Listed (s : Frontline F P) (w : Books P) : Prop :=
  ∀ k∈w.cs,0<w.q k ∨ Rising s w k ∨ w.falling s.desk s.mark k=true

def DueNow (s : Frontline F P) (w : Books P) (k : Nat) : Prop :=
  k∈w.cs ∧ w.falling s.desk s.mark k=true ∧ w.q k=0

def Mature (s : Frontline F P) (w : Books P) (δ : Lex P) (k : Nat) : Prop :=
  k∈w.cs ∧ w.falling s.desk s.mark k=true ∧ w.q k+w.q k=δ+δ

theorem Rising.notFalling (m : Rising s w k) : w.falling s.desk s.mark k≠true := by
  obtain ⟨d,md,_,role⟩ := m
  simp [Books.falling,md,role]

theorem LivePrice.fromPaid (q : w.paidAll) : LivePrice s w := fun _ m=>.inl (q _ m)

theorem LivePrice.listed (q : LivePrice s w) : Listed s w :=
  fun k m=>(q k m).imp_right Or.inl

theorem LivePrice.reverse (q : LivePrice s w) (net : Network u s.desk s.mark w)
    (ports : Ports s.desk s.mark w) : ChargedReverse s w := by
  intro i si md
  obtain ⟨k,m,which,mask⟩ := ports.top _ _ md
  refine ⟨k,m,(q _ m).resolve_right ?_,mask⟩
  intro bad
  apply bad.notFalling
  have eq : s.desk.s.g.block (w.link k).1=s.desk.s.g.block i := by
    rcases which with h|h
    · rw [h]
    rw [h];exact net.inner k m
  simp only [Books.falling,eq,md,decide_eq_true_eq]
  exact ⟨which,si⟩

theorem LivePrice.noDue (q : LivePrice s w) (k : Nat) : ¬DueNow s w k := by
  rintro ⟨m,f,z⟩
  have pos := (q _ m).resolve_right (fun m=>m.notFalling f)
  rw [z] at pos
  exact pos.2 pos.1

namespace Station
variable (h : Station sc u s w)
include h

theorem atZero : w.cap s.desk s.mark=some 0 ↔ ∃ k,DueNow s w k := by
  constructor
  · intro zero
    obtain ⟨k,_,m,f,e⟩ := Books.capRead zero
    have q := h.escrow.ledger.nonneg k m
    exact ⟨k,m,f,by grind⟩
  rintro ⟨k,m,f,z⟩
  obtain ⟨v,e,le⟩ := Books.capBelow m f
  obtain ⟨j,_,mj,_,win⟩ := Books.capRead e
  have q := h.escrow.ledger.nonneg j mj
  have : v=0 := by grind
  exact this ▸ e

theorem tickFormula (m : k∈w.cs) (d : Nat)
    (key : s.mark (s.desk.s.g.block (w.link k).1)=some d) (δ : Lex P) :
    (w.tick s.desk s.mark δ).q k = w.q k +
      (if d=(w.link k).1 ∨ d=(w.link k).2 then move (s.desk.s.g.role d) 0 δ else 0) := by
  have ne : (w.link k).1 ≠ (w.link k).2 :=
    fun e=>(h.escrow.own k m k m).mpr rfl (congrArg _ e)
  simp only [Books.tick,velocity,←h.escrow.inner _ m,key]
  split <;> split <;> split <;> grind

theorem negativeRate (m : k∈w.cs) (f : w.falling s.desk s.mark k=true) (δ : Lex P) :
    (w.tick s.desk s.mark δ).q k=w.q k-δ := by
  obtain ⟨d,md,here,role⟩ := Books.fallRead f
  rw [h.tickFormula m d md δ,if_pos here,role,move]
  grind

theorem positiveRate (m : k∈w.cs) (f : Rising s w k) (δ : Lex P) :
    (w.tick s.desk s.mark δ).q k=w.q k+δ := by
  obtain ⟨d,md,here,role⟩ := f
  rw [h.tickFormula m d md δ,if_pos here,role,move]
  grind

theorem offRate (m : k∈w.cs) (f : w.falling s.desk s.mark k≠true)
    (pos : 0≤δ) : w.q k≤(w.tick s.desk s.mark δ).q k := by
  obtain ⟨d,md⟩ := h.ports.cover _ m
  rw [h.tickFormula m d md δ]
  simp only [Books.falling,md] at f
  cases role : s.desk.s.g.role d <;> simp only [move] <;> split <;> grind

end Station
#print axioms LivePrice.reverse
#print axioms Station.atZero
#print axioms Station.tickFormula
#print axioms Station.negativeRate
#print axioms Station.positiveRate
#print axioms Station.offRate
end PortChart.Exit
