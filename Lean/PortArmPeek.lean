import PortArmFold
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Look ahead at the allocator's actual index, without advancing
it. Thus the physical fold and subsequent destructive pop target the
same two labels, even when the pre-fold role contents are arbitrary. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open PortFreshBank (Space Stored base)
open ForestLine.Executable (Book Cutout)
variable {s : Book P} {c : Cutout} {xs : List Nat}

def look : List Atom := [.get 11 10,.get 22 11,.mov 23 22,.inc 23]
def peek (tab : Table) := PortFreshBank.address tab ;;ₚ block look
def apply (tab : Table) := peek tab ;;ₚ fold tab
def cost (N : Nat) := 485*N+101

theorem Marked.move (h : Marked T N x s c)
    (p : Untouched x y 10 23) (lo : 37≤T) : Marked T N y s c := by
  refine ⟨h.directory.copy (fun _ l _=>p.same _ (by omega)),?_,h.root,
    (p.same _ (by decide)).trans h.leader,(p.same _ (by decide)).trans h.previous⟩
  intro j m
  exact (p.same _ (by unfold owner;omega)).trans (h.painted j m)

theorem stay (h : Untouched x y 10 23) (t : Table) (u : Input F P) (R : Nat) :
    Window t u R x y :=
  ⟨fun _ r _ _=>h.same _ (by omega),h.field,h.val,h.res⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem peekRun (sc : Scalars P) (h : Space tab u x) (raw : Stored tab u x (k::xs)) :
    ∃ y,Runs sc u (peek tab) x y (42*physical u.n+29) ∧
      Untouched x y 10 23 ∧ y.index 22=2*k ∧ y.index 23=2*k+1 := by
  obtain ⟨w,e,d,a,_⟩ := PortFreshBank.addressRun sc h
  let y := after sc w look
  have m := PortFreshBank.before tab u
  have l := raw.low
  have direct : w.index (w.index 10)=x.index (base tab u) := by
    rw [a,d.same _ (by omega)]
  have elem : w.index (x.index (base tab u))=2*k := by
    rw [d.same _ (by omega)]
    exact raw.entries 0 k rfl
  have read : (setI w 11 (w.index (w.index 10))).index (w.index (w.index 10))=2*k := by
    rw [direct,set_ne _ _ (by omega),elem]
  have g : Runs sc u (block look) w y 4 := straight sc u w _
  refine ⟨y,(e.seq g).mono (by omega),⟨?_,d.field,d.val,d.res⟩,read,?_⟩
  · intro i r
    simp [y,look,after,act,setI,put,show i≠23 by omega,show i≠22 by omega,
      show i≠11 by omega,d.same i (by omega)]
  exact congrArg Nat.succ read

theorem applyRun (sc : Scalars P) (h : Space tab u x) (raw : Stored tab u x (k::xs))
    (a : Arena tab u R x) (dim : x.index 1=physical u.n)
    (m : Marked (mark u.n R) (physical u.n) x s c) :
    ∃ z, Runs sc u (apply tab) x z (cost (physical u.n)) ∧ Window tab u R x z ∧
      PortClip.mask tab u (fun i=>decide (i≠2*k ∧ i≠2*k+1 ∧ s.g.block i∈c.keys s.g.block)) z ∧
      Directory (mark u.n R) (physical u.n) z (s.fold c (2*k) (2*k+1)) := by
  obtain ⟨y,e,kp,t,b⟩ := peekRun sc h raw
  have f := stay kp tab u R
  have nice := f.protected
  have d := nice.mask a
  have lay := d.space h ((nice.strong a.above).2.1.trans h.dim)
  have hi := (room a).2.1
  obtain ⟨z,g,safe,bits,dir⟩ := foldRun sc lay (nice.arena a)
    ((kp.same _ (by decide)).trans dim) (m.move kp (by unfold mark;omega)) t b
  exact ⟨z,(e.seq g).mono (by unfold cost fee;omega),f.trans safe,bits,dir⟩

#print axioms peekRun
#print axioms applyRun
end PortArm
