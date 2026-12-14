import BoardChronicleIssue
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family Fork below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}

theorem fixed (cs : v.cs=w.cs) (eq : ∀i∈v.cs,v.sets i=w.sets i) : Chart u w v id := by
  refine ⟨fun i=>by simp [cs],fun _ _ _ _ h=>h,fun i m=>?_,?_⟩
  · unfold Ground; simp only [eq _ m,id_eq]
  intro j mj i mi
  have go (a b:Nat) (ma:a∈v.cs) (mb:b∈v.cs) : Below v.sets a b ↔ Below w.sets a b:=by
    unfold Below
    simp only [eq a ma,eq b mb]
  constructor
  · intro d
    refine ⟨cs ▸ mj,d.ne,(go _ _ mj mi).mp d.below,?_⟩
    intro l m jl li
    have mk:l∈v.cs:=cs.symm ▸ m
    exact d.direct _ mk ((go _ _ mj mk).mpr jl) ((go _ _ mk mi).mpr li)
  intro d
  refine ⟨mj,d.ne,(go _ _ mj mi).mpr d.below,?_⟩
  intro l m jl li
  exact d.direct _ (cs ▸ m) ((go _ _ mj m).mp jl) ((go _ _ m mi).mp li)

theorem carried.fix (p:carried u w) (cs:v.cs=w.cs) (eq : ∀i∈v.cs,v.sets i=w.sets i) :
    carried u v := by
  obtain ⟨f,label,d,a⟩:=p
  exact ⟨_,_,d.rebind (fixed cs eq),a⟩

theorem carried.restart {h : Harvest F P}
    [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
    [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    (p:carried u h.ledger) (r:h.Restart sc u routes) :
    carried u (Compact.accounts (PortController.span u) (reserve h.board)) := by
  obtain ⟨f,label,d,a⟩:=p
  exact ⟨_,_,d.restart r,a⟩


#print axioms carried.restart
end PortChart.Exit.Chronicle
