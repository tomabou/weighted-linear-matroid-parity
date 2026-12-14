import PortShadowClock
import PortRefreshRelocate
/-! A preloaded cap delta moves the durable Escrow.p vector in lockstep
with the owner schedule without changing any endpoint-height payload. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortRefresh (Plan Prices)
open PortRoster (Roster)
variable {r₀ : Roster}

def update (t : Table) := PortScrub.seed t ;;ₚ applyClock
def fee (n : Nat) := 515*physical n+105

theorem loc (n R : Nat) : shadow (mark n R) (physical n)=base n R := by
  unfold shadow mark base;omega

theorem SignedAt.copy (p : SignedAt x D a w) (same : y.value=x.value) :
    SignedAt y D a w := by
  intro i h
  unfold key;rw [same];exact p _ h

theorem Frame.low (m : Frame x y (base u.n R) (physical u.n)) (h : Plan t u R x r₀ a)
    (wide : 128≤header t) : Plan t u R y r₀ a := by
  have := PortRole.space h.arena wide
  have := PortScanArena.order t u
  have := PortScanArena.below t u
  refine h.relocated (fun i e=>m.ix i (by omega)) ?_
  intro i k
  have b := h.bound _ k
  rw [←h.prices _ k]
  unfold key
  rw [m.val _ (by unfold ptr;omega) (by unfold ptr base;omega),
      m.val _ (by unfold ptr;omega) (by unfold ptr base;omega)]

theorem Frame.delta (m : Frame x y D N) (lo : 12≤D) : key y 10=key x 10 := by
  unfold key
  rw [m.val _ (by omega) (by omega),m.val _ (by omega) (by omega)]

theorem updateRun (sc : Scalars P) (h : Plan t u R x r₀ a)
    (wide : 128≤header t) (marks : Tagged (mark u.n R) (physical u.n) x tag)
    (prev : Signed u.n R x a w) (pay : key x 10=δ) :
    ∃y,Runs sc u (update t) x y (fee u.n) ∧ Frame x y (base u.n R) (physical u.n) ∧
      Plan t u R y r₀ a ∧ key y 10=δ ∧ Signed u.n R y (a.bump δ) (w.tick a tag δ) := by
  obtain ⟨z,p,s₀,st⟩ := PortScrub.seedRun sc h.space h.arena h.size
  have high := (PortRole.space h.arena wide).2.2
  have lo : 49≤mark u.n R := by unfold mark;omega
  have a₀ := h.dir.copy (y:=z) (fun i l _=>s₀.same i (by omega))
  have tags₀ : Tagged (mark u.n R) (physical u.n) z tag :=
    fun k e=>(s₀.same _ (by unfold PortArm.Donor.bank;omega)).trans (marks _ e)
  have roles₀ : ∀i∈a.shelf.axes,z.index (roles (mark u.n R) (physical u.n)+i)=code (a.s.g.role i) := by
    intro i m
    rw [s₀.same _ (by unfold roles;omega),
      show roles (mark u.n R) (physical u.n)=PortRole.bank u.n R by unfold roles mark PortRole.bank;omega]
    exact h.words i m
  have v : key z 10=δ := by unfold key;rw [s₀.val];exact pay
  obtain ⟨y,r,f,post⟩ := applyRun sc u st lo a₀ tags₀ roles₀ h.bound
    (by rw [loc];exact prev.copy s₀.val) v
  rw [loc] at f post
  have frame : Frame x y (base u.n R) (physical u.n) :=
    ⟨fun j e=>(f.ix j e).trans (s₀.same _ e),fun i a b=>(f.val i a b).trans (congrFun s₀.val _),
      f.field.trans s₀.field,f.res.trans s₀.res⟩
  exact ⟨y,(p.seq r).mono (by unfold fee;omega),frame,frame.low h wide,
    (frame.delta (by unfold base;omega)).trans pay,post⟩

#print axioms loc
#print axioms SignedAt.copy
#print axioms Frame.low
#print axioms Frame.delta
#print axioms updateRun

end PortShadow
