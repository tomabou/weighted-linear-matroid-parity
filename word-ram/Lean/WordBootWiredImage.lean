import WordBootComputed
import WordBootQueueCode

/-! Fixed instruction-image assembler for the price-aware release library.
The continuation compiler handles the terminal and reentry routes. Its
prefix law is checked independently and allows the exact same numeric
clock image and cold-run theorem to be reused. -/
namespace WordBootWiredImage
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Portal.Loop
open WordRAM.FieldCPU.Repair.Reseat (image bundle)
open RollKernel (Recipe)

set_option maxRecDepth 9100
set_option maxHeartbeats 1300000

structure Tail where
  build : TensorBlocks.Table→List Code→List Code→List Code
  keeps : ∀ T (front back : List Code), front <+: build T front back

theorem computed_append {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back rest : List Code) :
    WordBootComputed.program a o resume stop (back++rest) =
      WordBootComputed.program a o resume stop back++rest := by
  unfold WordBootComputed.program computed fullProgram stationed WordRAM.FieldCPU.Portal.Loop.program
    executable library
  simp only [List.append_assoc]

def clockStart {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (init : List Code) :=
  WordBootComputed.program a o resume stop init

def hitStart {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop done : Nat) (init : List Code) :=
  let front := clockStart a o resume stop init
  front++image a front.length done

def contactStart {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop done hit : Nat) (init beforeContact : List Code) :=
  hitStart a o resume stop done init++[.ordinary (.jump hit)]++beforeContact

def code {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop done hit : Nat) (tail : Tail) (init beforeContact back : List Code) :=
  tail.build a.tab (contactStart a o resume stop done hit init beforeContact) back

theorem clock_layout {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop done hit : Nat) (tail : Tail) (init beforeContact back : List Code) :
    ∃ rest, code a o resume stop done hit tail init beforeContact back =
      bundle a (clockStart a o resume stop init) done rest := by
  let c := contactStart a o resume stop done hit init beforeContact
  obtain ⟨back0,h⟩ := tail.keeps a.tab c back
  refine ⟨[.ordinary (.jump hit)]++beforeContact++back0,?_⟩
  unfold code
  change tail.build a.tab c back=bundle a (clockStart a o resume stop init) done _
  rw [←h]
  unfold c contactStart hitStart bundle
  simp only [List.append_assoc]

theorem cold_layout {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop done hit : Nat) (tail : Tail) (init beforeContact back : List Code) :
    let q := code a o resume stop done hit tail init beforeContact back
    q=WordBootComputed.program a o resume stop (init++q.drop (clockStart a o resume stop init).length) := by
  intro q
  obtain ⟨rest,eq⟩ := clock_layout a o resume stop done hit tail init beforeContact back
  change q=_ at eq
  rw [eq]
  unfold bundle
  rw [List.drop_left,computed_append]
  rfl

def queued : Tail :=
  ⟨Gift.queued,fun T f r=>by
    obtain ⟨rest,e⟩ := Gift.prefixQueued T f r
    exact ⟨rest,e.symm⟩⟩

#print axioms clock_layout
#print axioms cold_layout
end WordBootWiredImage
