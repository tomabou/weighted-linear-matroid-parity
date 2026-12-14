import BoardChronicleMirror
import PortAliasStart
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

namespace Mirror
open PortController (grand span)
open Reopen ( markerAt blockAt budUnique normalIdle bank roster block role)
variable {g:ForestLine.Executable.Shelf F} {origin:Lex P} {h:Harvest F P}

theorem start (v:Vault sc u g w) (even:u.m%2=0) :
    Mirror (Reopen.stage u g w origin routes) w routes := by
  intro i b mi tag _ k mk eq inn
  change i∈g.axes at mi
  change Reopen.marker u w (Reopen.block u w i)=some b at tag
  obtain ⟨l,top,name,who⟩:=markerAt v tag
  have same:=budUnique v top.1 mk (who.symm.trans eq)
  subst l
  have head:=(blockAt v even mi).mp name
  refine .inr ⟨(normalIdle head).mpr (.inr inn),?_⟩
  intro x mx _ e
  have nx:Reopen.block u w x=grand u+k:=e.trans name
  have hx:=(blockAt v even (i:=x) mx).mp nx
  change (bank w routes x).site i
  rw [bank,hx]
  exact .inr inn

theorem next (q:Compact.Ready sc u (Compact.next u h routes)
    (Compact.accounts (span u) (reserve h.board)) (Compact.routed (span u) h routes)) :
    Mirror (Compact.next u h routes) (Compact.accounts (span u) (reserve h.board))
      (Compact.routed (span u) h routes) :=
  start (origin:=h.front.desk.s.origin) q.force q.present.even

end Mirror

#print axioms Mirror.start
#print axioms Mirror.next
end PortChart.Exit
