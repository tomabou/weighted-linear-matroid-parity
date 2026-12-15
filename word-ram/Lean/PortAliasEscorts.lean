import PortAliasArchive
import BoardEscorts
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortChart.Exit.Compact
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
variable {P : Type} {w : Books P} {routes : Nat→List Nat}

theorem escortAt (a b : Alias) {k i : Nat} (mk : i∈w.cs) :
    (ledger a b w).stalk (b.put i) ∈ paths a b routes (b.put k) ↔ w.stalk i∈routes k := by
  have z : (ledger a b w).stalk (b.put i)=a.put (w.stalk i) := bud_eq _ _ mk
  rw [z,paths,b.decode,a.mem]

set_option linter.unusedSectionVars false
variable [Lean.Grind.IntModule P] [LE P] [DecidableLE P]
theorem escorts (a b : Alias) :
    Escorts (ledger a b w) (paths a b routes) ↔ Escorts w routes := by
  constructor
  · intro q k mk i j x y ne
    rw [←escortAt a b x.key,←escortAt a b y.key]
    exact q _ (b.mem.mpr mk) _ _ ((child a b w i k).mpr x) ((child a b w j k).mpr y)
      (fun eq=>ne (b.put_eq.mp eq))
  intro q k mk i j x y ne
  obtain ⟨k,old,rfl⟩:=List.mem_map.mp mk
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp x.key
  obtain ⟨j,mj,rfl⟩:=List.mem_map.mp y.key
  rw [escortAt a b mi,escortAt a b mj]
  exact q _ old _ _ ((child a b w i k).mp x) ((child a b w j k).mp y)
    (fun eq=>ne (congrArg _ eq))

theorem compactEscorts (n : Nat) (h : Escorts w routes) :
    Escorts (accounts n w) (paths (axis n w) (cut w) routes) := (escorts _ _).mpr h

#print axioms escortAt
#print axioms escorts
#print axioms compactEscorts
end PortChart.Exit.Compact
