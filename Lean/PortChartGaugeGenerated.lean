import PortChartGaugeNearest

/-! One linear pass per key produces exactly the direct-child words for a touched key, retaining all untouched words. -/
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
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}
variable {a₀ : Log F} {f : Pick F} {xs ys ks : List Nat}

variable [DecidableEq P] {base : Tray F}

omit [LE P] [DecidableLE P] in
theorem recorded (top : Topology w) (routes : MapBook)
    (reach : Reached w f base g (k::ks)) (choice : f g k=some r) (i : Nat) :
    i∈(archive w f base routes).table k ↔ Eligible g w (archive w f base routes).table k r i := by
  obtain ⟨xs,eq,rfl⟩ := reach
  let a := write w f (initialLog base routes) xs
  have eg : a.tray=traverse w f base xs := trayRead _ _ _ _
  have sel : f a.tray k=some r := by rw [eg,choice]
  have ord := top.order
  rw [eq] at ord
  have sub : xs⊆w.cs := by
    intro l m
    exact List.mem_reverse.mp (eq.symm ▸ (List.mem_append_left (k::ks) m))
  have now : Current w xs a :=
    current top.lam sub (List.pairwise_append.mp ord).1 f base routes
  have no : k∉ks := fun m=>
    (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ m (fun _ y=>y)
  have arch : archive w f base routes=write w f a (k::ks) := by
    rw [archive,eq,appended]
  have here : (write w f a (k::ks)).table k=listAt w f a k :=
    (retained w f (record w f a k) no).trans (ite_eq_left rfl)
  rw [arch,here,listAt,sel,←eg]
  simp only [List.mem_filter,port,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨axis,⟨⟨active,nd⟩,nr⟩,bit⟩
    exact ⟨axis,active,nd,nr,(visible top eq now f active).mp bit⟩
  rintro ⟨axis,active,nd,nr,h⟩
  exact ⟨axis,⟨⟨active,nd⟩,nr⟩,(visible top eq now f active).mpr h⟩

def nextRoutes (h : Harvest F P) (routes : MapBook) : MapBook :=
  (archive (reserve h.board) (selector h) (rack h.board) routes).table

variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Sound sc u s w)

include ok

theorem generated (routes : MapBook)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks))
    (choice : selector h g k=some r) (i : Nat) :
    i∈nextRoutes h routes k ↔ Eligible g (reserve h.board) (nextRoutes h routes) k r i :=
  recorded ok.vault.top routes reach choice i

theorem oldRoutes (routes : MapBook) (mk : k∈h.board.old) :
    nextRoutes h routes k=routes k := by
  have off : ∀g,selector h g k=none := fun _=>ite_eq_right (notNew ok mk)
  exact allOld (xs:=(reserve h.board).cs.reverse) _ _ (initialLog (rack h.board) routes) off

#print axioms recorded
#print axioms generated
#print axioms oldRoutes
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

