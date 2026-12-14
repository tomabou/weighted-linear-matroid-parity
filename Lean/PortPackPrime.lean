import PortPackCoat
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


def exempt (i : Nat) := i<11 ∨ 35<i

structure Head (x : Ctrl F P) (N n U T X Y V : Nat) : Prop where
  size : x.index 1=N
  origin : x.index 32=U
  second : x.index 33=U+N
  direct : x.index 24=T
  inverse : x.index 25=T+N
  left : x.index 14=X
  split : x.index 15=Y
  endAt : x.index 16=V
  real : x.index 31=n

theorem Head.move (h : Head x N n U T X Y V)
    (f : ∀i,i<49→i≠26→i≠27→y.index i=x.index i) :
    Head y N n U T X Y V :=
  ⟨(f _ (by decide) (by decide) (by decide)).trans h.size,
   (f _ (by decide) (by decide) (by decide)).trans h.origin,
   (f _ (by decide) (by decide) (by decide)).trans h.second,
   (f _ (by decide) (by decide) (by decide)).trans h.direct,
   (f _ (by decide) (by decide) (by decide)).trans h.inverse,
   (f _ (by decide) (by decide) (by decide)).trans h.left,
   (f _ (by decide) (by decide) (by decide)).trans h.split,
   (f _ (by decide) (by decide) (by decide)).trans h.endAt,
   (f _ (by decide) (by decide) (by decide)).trans h.real⟩

structure Primer (x y : Ctrl F P) (U T N : Nat) : Prop extends Quiet x y, Filled y N U T where
  same : ∀i,exempt i→(i<U ∨ U+2*N≤i)→(i<T ∨ T+2*N≤i)→y.index i=x.index i

def prime := coat 32 ;;ₚ coat 33 ;;ₚ coat 24 ;;ₚ coat 25
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem primeRun (sc : Scalars P) (u : Input F P) (h : Head x N n U T X Y V)
    (lo : 49≤U) (band : U+2*N≤T) :
    ∃y,Runs sc u prime x y (20*N+12) ∧ Primer x y U T N ∧ Head y N n U T X Y V := by
  obtain ⟨x₁,r₁,p₁⟩:=coatRun sc u lo h.size h.origin
  have h₁:=h.move (p₁.low lo)
  obtain ⟨x₂,r₂,p₂⟩:=coatRun sc u (by omega) h₁.size h₁.second
  have h₂:=h₁.move (p₂.low (by omega))
  obtain ⟨x₃,r₃,p₃⟩:=coatRun sc u (by omega) h₂.size h₂.direct
  have h₃:=h₂.move (p₃.low (by omega))
  obtain ⟨x₄,r₄,p₄⟩:=coatRun sc u (by omega) h₃.size h₃.inverse
  have h₄:=h₃.move (p₄.low (by omega))
  refine ⟨x₄,(r₁.seq (r₂.seq (r₃.seq r₄))).mono (by omega),
    ⟨p₁.toQuiet.link (p₂.toQuiet.link (p₃.toQuiet.link p₄.toQuiet)),
    ⟨?_,?_,?_,p₄.paint⟩,?_⟩,h₄⟩
  · intro i hi
    rw [p₄.keep _ (by omega) (by omega) (by omega),p₃.keep _ (by omega) (by omega) (by omega),
      p₂.keep _ (by omega) (by omega) (by omega),p₁.paint i hi]
  · intro i hi
    rw [p₄.keep _ (by omega) (by omega) (by omega),p₃.keep _ (by omega) (by omega) (by omega),
      p₂.paint i hi]
  · intro i hi
    rw [p₄.keep _ (by omega) (by omega) (by omega),p₃.paint i hi]
  intro i hi a b
  unfold exempt at hi
  rw [p₄.keep _ (by omega) (by omega) (by omega),p₃.keep _ (by omega) (by omega) (by omega),
    p₂.keep _ (by omega) (by omega) (by omega),p₁.keep _ (by omega) (by omega) (by omega)]

#print axioms primeRun
end PortGauge.Trim.Pack
