import PortFreshAddress
import PortFreshPut

/-! Seed the physical phase queue. No caller-supplied pool pointer or limit. -/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


def seed := block [.mov 16 10,.inc 10,.save 16 10,.lit 11 0,.lit 13 0,.lit 14 0]

theorem seedRun (sc : Scalars P) (a10 : x.index 10=base t u) (a12 : x.index 12=extent t u)
    (a15 : x.index 15=cap u) (dim : x.index (header t)=physical u.n) :
    ∃ y, Runs sc u seed x y 6 ∧ Frame t u x y ∧ Place t u y 0 [] := by
  have b := before t u
  let a := setI (setI x 16 (base t u)) 10 (base t u+1)
  let w := setI a (base t u) (base t u+1)
  let y := setI (setI (setI w 11 0) 13 0) 14 0
  have e : Runs sc u seed x y 6 := by
    have g := straight sc u x [.mov 16 10,.inc 10,.save 16 10,.lit 11 0,.lit 13 0,.lit 14 0]
    have eq : after sc x [.mov 16 10,.inc 10,.save 16 10,.lit 11 0,.lit 13 0,.lit 14 0]=y := by
      simp only [after,act,a10,set_ne _ _ (show 10≠16 by decide),
        set_ne _ _ (show 16≠10 by decide),set_eq]
      rfl
    rw [eq] at g
    exact g
  have fix (j : Nat) (ne : j≠base t u) (a1 : j≠10) (a2 : j≠11) (a3 : j≠13)
      (a4 : j≠14) (a5 : j≠16) : y.index j=x.index j := by
    unfold y w a
    simp only [set_ne _ _ ne,set_ne _ _ a1,set_ne _ _ a2,set_ne _ _ a3,
      set_ne _ _ a4,set_ne _ _ a5]
  refine ⟨y,e,⟨fun _ h k=>fix _ (by unfold top at k;omega) (by omega) (by omega)
    (by omega) (by omega) (by omega),rfl,rfl,rfl⟩,?_,rfl,?_,rfl,rfl,?_,?_,?_,?_⟩
  · unfold y w a
    rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_ne _ _ (by decide),
      set_ne _ _ (by omega),set_eq]
    rfl
  · exact (fix _ (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a12
  · exact (fix _ (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a15
  · exact (fix _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans dim
  · unfold y w
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  intro j k hj
  simp at hj

def prep (t : Table) := address t ;;ₚ setCap ;;ₚ seed

theorem prepRun (sc : Scalars P) (h : Space t u x) :
    ∃ y, Runs sc u (prep t) x y (60*physical u.n+36) ∧ Frame t u x y ∧ Place t u y 0 [] := by
  obtain ⟨a,p,f,h10,h12,h13,h14⟩ := addressRun sc h
  obtain ⟨b,q,g,k10,k12,k15⟩ := setCapRun sc h.even h.legal.2 h13 h14
  have bd := before t u
  obtain ⟨y,r,j,v⟩ := seedRun sc (k10.trans h10) (k12.trans h12) k15
    ((g.same _ (by omega)).trans ((f.same _ (by omega)).trans h.dim))
  exact ⟨y,(p.seq (q.seq r)).mono (by omega),
    ((Frame.scratch _ _ (by decide) (by decide) f).trans
      (Frame.scratch _ _ (by decide) (by decide) g)).trans j,v⟩

#print axioms seedRun
#print axioms prepRun
end PortFreshBank
