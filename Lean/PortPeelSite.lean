import PortRoute
import PeelLeadCode

/-! Combine absolute entry points without an input-specific relocation.
Control jumps over the commit routine when entering the peel; direct
point lookups still use their original immediate return address. -/
namespace PortPeelSite
open Lean.Grind ParityCode
open RollKernel (Recipe)
open PortStencilNext (addr)
open PortChart (commit)
open PortRelease (before)
open PortPeelLead (front code)

variable {k : Nat}

def pre (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (main gap onset : Program) :=
  commit a.tab (before a ret main gap) onset

theorem together (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (main gap onset : Program)
    (reject done : Nat) (more : Program) :
    ∃ tail, PortDispatchLedger.body a ret main (PortRelease.back a ret main gap tail)=
      PortPivotLoop.body a reject done
        (front a.tab (pre a ret main gap onset)) more := by
  let s := code a.tab (addr (pre a ret main gap onset))
  have eq : front a.tab (pre a ret main gap onset)=
      commit a.tab (before a ret main gap) (onset ++ s) := by
    simp only [front,s,pre,commit,List.append_assoc]
  rw [eq]
  exact PortRoute.colocate a ret main gap (onset++s) reject done more

#print axioms together
end PortPeelSite
