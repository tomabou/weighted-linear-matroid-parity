import PortRosterSweep
import PortBitmapSite
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A real prefix for the existing linked bitmap/solver/pivot/replay
site. The projection occupies a statically sized interval followed by a
single jump over the replay continuation. The replay entry is unchanged
during execution; there is no size-dependent assembly. -/
namespace PortRosterLead
open Lean.Grind ParityCode ParityRectRun
open PortChart (tape addr queueBase)
open PortController (step)
open PortBill (physical)
open PortTransaction (entry)
open PortDispatchLedger (body)
open PortReplayAt (place Installed)
open PortRoster (Encoded Layout Shows Frame Roster sweep fee projectRun)
open RollKernel (Recipe)
open FiveBound (width)
open PortBitmap (Marked)

variable {k ret resume reject : Nat} {a : Recipe .rect (2*k) (4*k+1)}
    {front back pre more : Program}

def target (a : Recipe .rect (2*k) (4*k+1)) (pre : Program) (resume : Nat) :=
  addr (entry a (place (sweep a.tab (.project true)) pre 0) resume)

def anchor (a : Recipe .rect (2*k) (4*k+1)) (pre : Program) (resume : Nat) :=
  place (sweep a.tab (.project true)) pre (target a pre resume)

theorem targetPC (a : Recipe .rect (2*k) (4*k+1)) (pre : Program) (resume : Nat) :
    target a pre resume=addr (entry a (anchor a pre resume) resume) := by
  simp only [target,anchor,entry,place,addr,List.length_append,List.length_cons,List.length_nil,
    PortChart.Cmd.length]

structure Linked (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (reject resume : Nat) (pre more : Program) : Prop where
  bitmap : PortBitmapSite.Linked a ret front back reject resume (anchor a pre resume) more
  installed : Installed (body a ret front back) (sweep a.tab (.project true)) pre
    (addr (entry a (anchor a pre resume) resume))

theorem link (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, Linked a ret front (PortRelease.back a ret front gap tail) reject resume
      (PortPeelSite.pre a ret front gap onset) more := by
  let pre := PortPeelSite.pre a ret front gap onset
  let code := (sweep a.tab (.project true)).emit (addr pre) ++ [Inst.jump (target a pre resume)]
  have eq : PortPeelSite.pre a ret front gap (onset++code) = anchor a pre resume := by
    simp only [PortPeelSite.pre,PortChart.commit,anchor,place,pre,code,List.append_assoc]
  obtain ⟨tail,g⟩ := PortBitmapSite.link a ret front gap (onset++code) reject resume more
  rw [eq] at g
  refine ⟨tail,g,?_⟩
  change Installed _ _ pre (addr (entry a (anchor a pre resume) resume))
  rw [←targetPC]
  obtain ⟨after,h⟩ := g.replay
  exact ⟨_,by rw [h];simp only [place,anchor,List.append_assoc];rfl⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {u : Input F P} {x : Ctrl F P} {r : Roster} {R C : List Nat}

theorem run (legal : u.Legal) (sc : Scalars P)
    (site : Linked a ret front back reject resume pre more) (pc : x.pc=addr pre)
    (lay : Layout a.tab u x) (data : Encoded a.tab u r x)
    (sel : Shows (64*u.n) r true R C) :
    ∃ y j, Segment (step (body a ret front back) sc u) x y j ∧
      j≤192*(physical u.n*width u.n) ∧ y.pc=addr (entry a (anchor a pre resume) resume) ∧
      Frame a.tab u x y ∧ Encoded a.tab u r y ∧
      Marked (64*u.n) (queueBase a.tab u) R C (tape y) := by
  obtain ⟨y,p,f,g,m⟩ := projectRun sc lay data sel
  obtain ⟨j,q,e⟩ := PortReplayAt.invoke site.installed pc p
  refine ⟨_,j,q,?_,rfl,⟨f.same,f.field,f.val,f.res⟩,g,m⟩
  have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
  have high := Nat.le_mul_of_pos_right (64*u.n) (FiveBound.width_pos hn)
  unfold physical
  unfold fee at e
  omega

#print axioms targetPC
#print axioms link
#print axioms run
end PortRosterLead
