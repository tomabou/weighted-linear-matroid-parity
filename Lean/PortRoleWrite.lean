import PortRoleMate

/-! One ordinary activation writes the gate and its mate. These are
the only high indices changed, and the measured charge includes both
the address decoder and the search. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched hop jumped hopRun)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortClockShift (code)
open PortScanArena (Arena Protected)
open PortFreshBank (Space)
open StencilPort (header)
open ParityGuard (Role)
open ForestLine.Executable (Book Desk Frontline)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {N T n R i j k b l p q : Nat} {s : Book P} {a : Desk F P} {f : Frontline F P}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

def write (l r : Nat) := block [.save 36 l,.save 37 r]
def choose := equal 15 107 (write 12 11) (write 11 12)
def activate (t : Table) := address t ;;ₚ seek ;;ₚ choose

structure Changed (x y : Ctrl F P) (b j : Nat) : Prop where
  gate : y.index (b+j)=0
  out : y.index (b+ForestLine.mate j)=1
  keep : ∀ i,i<10 ∨ 37<i → i≠b+j → i≠b+ForestLine.mate j → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem writeRun (sc : Scalars P) (u : Input F P) (l r : Nat)
    (_hl : l<38) (hr : r<38) (ha : 128≤x.index 36) (hb : x.index 37=x.index 36+1) :
    ∃ y,Runs sc u (write l r) x y 2 ∧ y.index (x.index 36)=x.index l ∧
      y.index (x.index 37)=x.index r ∧
      (∀ j,j≠x.index 36 → j≠x.index 37 → y.index j=x.index j) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let y := setI (setI x (x.index 36) (x.index l)) (x.index 37) (x.index r)
  have e : after sc x [.save 36 l,.save 37 r]=y := by
    simp only [after,act]
    rw [set_ne _ _ (show 37≠x.index 36 by omega),set_ne _ _ (show r≠x.index 36 by omega)]
  refine ⟨y,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · rw [←e];exact straight sc u x [.save 36 l,.save 37 r]
  · unfold y;rw [set_ne _ _ (by omega),set_eq]
  · unfold y;rw [set_eq]
  intro j a c
  unfold y;rw [set_ne _ _ c,set_ne _ _ a]

theorem chooseRun (sc : Scalars P) (u : Input F P) (low : 128≤b)
    (h : AtPair x y b j (j/2)) :
    ∃ z,Runs sc u choose y z 5 ∧ Changed x z b j := by
  have a : 128≤y.index 36 := by rw [h.left];omega
  have w : y.index 37=y.index 36+1 := by rw [h.left,h.right]
  by_cases odd : y.index 15=y.index 107
  · obtain ⟨z,p,l,r,c,q,f,d⟩ := writeRun sc u 12 11 (by decide) (by decide) a w
    have gate : b+j=y.index 37 := by rw [h.right];rw [h.point,h.odd] at odd;omega
    have out : b+ForestLine.mate j=y.index 36 := by
      rw [h.left];rw [h.point,h.odd] at odd;unfold ForestLine.mate;omega
    refine ⟨z,(Runs.eq odd p _).mono (by decide),by rw [gate,r,h.zero],by rw [out,l,h.one],
      fun i hi u v=> (c i (by omega) (by omega)).trans (h.keep i hi),
      q.trans h.val,f.trans h.field,d.trans h.res⟩
  obtain ⟨z,p,l,r,c,q,f,d⟩ := writeRun sc u 11 12 (by decide) (by decide) a w
  have gate : b+j=y.index 36 := by rw [h.left];rw [h.point,h.odd] at odd;omega
  have out : b+ForestLine.mate j=y.index 37 := by
    rw [h.right];rw [h.point,h.odd] at odd;unfold ForestLine.mate;omega
  refine ⟨z,(Runs.ne odd p _).mono (by decide),by rw [gate,l,h.zero],by rw [out,r,h.one],
    fun i hi u v=> (c i (by omega) (by omega)).trans (h.keep i hi),
    q.trans h.val,f.trans h.field,d.trans h.res⟩

theorem activateRun (sc : Scalars P) (wide : 128≤header t) (sp : Space t u x) (arena : Arena t u R x)
    (dim : x.index 1=physical u.n) (gate : x.index 107=j) (small : j<physical u.n) :
    ∃ y, Runs sc u (activate t) x y (452*physical u.n+78) ∧ Safe u.n R x y ∧
      y.index (bank u.n R+j)=0 ∧ y.index (bank u.n R+ForestLine.mate j)=1 ∧
      (∀ i,i≠j → i≠ForestLine.mate j → y.index (bank u.n R+i)=x.index (bank u.n R+i)) := by
  obtain ⟨v,p,r⟩ := addressRun sc wide sp arena dim
  obtain ⟨w,g,q⟩ := seekRun sc u r.dest ((r.keep 107 (by decide)).trans gate)
  have lo : 128≤bank u.n R := by
    have := PortScanArena.below t u
    have := arena.above
    unfold bank
    omega
  obtain ⟨y,k,m⟩ := chooseRun sc u lo q
  have mate : ForestLine.mate j<physical u.n := by unfold physical at small ⊢; unfold ForestLine.mate; omega
  refine ⟨y,(p.seq (g.seq k)).mono (by omega),
    ⟨fun i e d=>(m.keep i (by omega) (by omega) (by omega)).trans (r.keep i e),
      m.val.trans r.val,m.field.trans r.field,m.res.trans r.res⟩,m.gate,m.out,?_⟩
  intro i e d
  exact (m.keep _ (by omega) (by omega) (by omega)).trans (r.keep _ (by omega))

#print axioms writeRun
#print axioms chooseRun
#print axioms activateRun

end PortRole
