import WordBootBack
import WordClockFixed
import WordFieldGiftRun

/-! A common binary for the cold loader, reusable field/release library,
clock selection, and real terminal test. Routing the semantic step through
this binary still requires the reentrant physical invariant. -/
namespace WordBootStitch
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Repair.Reseat (image bundle)
open RollKernel (Recipe)

set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

def clockStart {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (resume stop : Nat) (init : List Code) :=
  WordBootArranged.program a out resume stop init

def clockRun {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (resume stop done : Nat) (init : List Code) :=
  let head := clockStart a out resume stop init
  head++image a head.length done

def contactStart {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (resume stop done hit : Nat) (init toContact : List Code) :=
  clockRun a out resume stop done init++[.ordinary (.jump hit)]++toContact

def code {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (resume stop done hit more : Nat) (init toContact back : List Code) :=
  Gift.program a.tab (contactStart a out resume stop done hit init toContact) more back

theorem contact_prefix (T : TensorBlocks.Table) (head back : List Code) (more : Nat) :
    head <+: Gift.program T head more back := by
  obtain ⟨tail,s⟩ := Gift.prep T head more back
  rw [s,Gift.lead,List.append_assoc,List.append_assoc]
  exact List.prefix_append _ _

theorem clock_layout {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (resume stop done hit more : Nat) (init toContact back : List Code) :
    ∃ tail, code a out resume stop done hit more init toContact back =
      bundle a (clockStart a out resume stop init) done tail := by
  let pre := clockStart a out resume stop init
  let whole := contactStart a out resume stop done hit init toContact
  obtain ⟨post,e⟩ := contact_prefix a.tab whole back more
  have eq : Gift.program a.tab whole more back=whole++post := e.symm
  refine ⟨[.ordinary (.jump hit)]++toContact++post,?_⟩
  unfold code
  change Gift.program a.tab whole more back=bundle a pre done _
  rw [eq]
  unfold whole contactStart clockRun bundle pre
  simp only [List.append_assoc]

theorem shared_cold {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (resume stop done hit more : Nat) (init toContact back : List Code) :
    let q := code a out resume stop done hit more init toContact back
    q = WordBootArranged.program a out resume stop
      (init++q.drop (clockStart a out resume stop init).length) := by
  intro q
  obtain ⟨tail,e⟩:=clock_layout a out resume stop done hit more init toContact back
  apply WordBootBack.replace a out resume stop init
  change clockStart a out resume stop init <+: q
  change q = _ at e
  rw [e,bundle]
  exact List.prefix_append _ _

#print axioms clock_layout
#print axioms shared_cold
end WordBootStitch
