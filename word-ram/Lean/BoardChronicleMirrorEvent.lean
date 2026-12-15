import BoardChronicleMirrorRelease
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open Reopen.Gauge.Stack (birth extend retained)
open Sweeper (Pass order sweep)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {s z : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {i j k d t b x y r : Nat}
  {δ:Lex P} {xs : List Nat} {c : Cutout}

theorem Mirror.risen (v:Mirror s w routes) (h:Station sc u s w)
    (hit:s.desk.discover=some (i,j)) : Mirror (s.rising i j) w routes := by
  have live := h.armed.ready.live
  obtain ⟨_,_,idle,_,edge⟩ := live.discovered hit
  exact v.awake h (Shelf.places live.sparse edge).2 idle i

theorem Mirror.chosen (v:Mirror s w routes) (h:Station sc u s w) (e:s.next=some z) :
    Mirror z (w.next s) (Reopen.Gauge.Stack.update s w routes) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [Reopen.Gauge.Stack.update,m]
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some pair =>
      obtain ⟨i,j⟩ := pair
      simp only [q,Option.some.injEq] at e
      subst z
      exact v.risen h q
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact v.fuseAt h m same (s.desk.fresh _)
    simp [same] at e

open RoundState.Rotor in
theorem Mirror.event {X Y:Sheet F P} {a:Ready sc u X} {D E:PortLedger.Record} {b:Bill}
    (v:Mirror X.line X.book X.routes) (e:Event a D Y E b) :
    Mirror Y.line Y.book Y.routes := by
  have h:=a.state.mounted.st
  cases e with
  | edit sel _ => exact v.chosen h sel
  | join hit same fr _ =>exact v.fuseAt h hit same fr
  | rise _ hit =>exact v.risen h hit
  | pulse _ trail _ _ =>exact (v.scanned trail).clock _
  | release _ trail _ same names evt _ old _ =>
    exact (v.scanned trail).release old evt same names

#print axioms Mirror.event
end PortChart.Exit
