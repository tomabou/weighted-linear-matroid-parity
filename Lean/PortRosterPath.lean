import PortRosterLead
import PortRosterSelect
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Prepend the list reader to the actual combined projection, peel,
pivot and replay site. The projected support is recovered from the
persistent roles and from a single ordered array of raw labels. -/
namespace PortRosterPath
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


open PortRoster.Picks (selected)
open PeelArray (Block bound)

def start (a : Recipe .rect (2*k) (4*k+1)) (pre : Program) :=
  pre ++ (PortRoster.Picks.load a.tab).emit (addr pre)

theorem startPC (a : Recipe .rect (2*k) (4*k+1)) (pre : Program) :
    addr (start a pre) = addr pre + (PortRoster.Picks.load a.tab).size := by
  unfold start addr
  rw [List.length_append,PortChart.Cmd.length,Nat.add_assoc]

structure Linked (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (reject resume : Nat) (pre more : Program) : Prop where
  site : PortRosterLead.Linked a ret front back reject resume (start a pre) more

theorem link (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, Linked a ret front (PortRelease.back a ret front gap tail) reject resume
      (PortPeelSite.pre a ret front gap onset) more := by
  let pre := PortPeelSite.pre a ret front gap onset
  let code := (PortRoster.Picks.load a.tab).emit (addr pre)
  have eq : PortPeelSite.pre a ret front gap (onset++code) = start a pre := by
    simp only [PortPeelSite.pre,PortChart.commit,start,pre,code,List.append_assoc]
  obtain ⟨tail,g⟩ := PortRosterLead.link a ret front gap (onset++code) reject resume more
  rw [eq] at g
  exact ⟨tail,⟨g⟩⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {x : Ctrl F P} {r : Roster} {R C S T L : List Nat}

theorem run (legal : u.Legal) (sc : Scalars P)
    (link : Linked a ret front back reject resume pre more) (pc : x.pc=addr pre)
    (lay : Layout a.tab u x) (data : Encoded a.tab u r x)
    (all : Shows (64*u.n) r false R C) (left : S⊆R) (right : T⊆C)
    (walk : L.Perm (S++T)) (distinct : L.Nodup)
    (slots : Block x.index (queueBase a.tab u) L) (length : x.index 22=L.length)
    (lim : bound (64*u.n) L) :
    ∃ y j, Segment (step (body a ret front back) sc u) x y j ∧
      j≤(L.length+2)*(129*(physical u.n*width u.n)) ∧ y.pc=addr (start a pre) ∧
      Frame a.tab u x y ∧ Encoded a.tab u (selected r L) y ∧
      Shows (64*u.n) (selected r L) false R C ∧ Shows (64*u.n) (selected r L) true S T := by
  obtain ⟨y,p,f,g,l,m⟩ := PortRoster.Picks.path sc lay data all left right walk distinct slots length lim
  obtain ⟨after,w⟩ := link.site.installed
  have full : ∃ rest, body a ret front back=start a pre ++ rest := by
    rw [w]
    simp only [place,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨rest,pos⟩ := full
  have len : (PortController.program pre).length=addr pre := by rw [PortChart.progEq,List.length_append];rfl
  obtain ⟨j,h,q⟩ := p (PortController.program pre) rest
  rw [len,show jump x (addr pre)=x from by rw [←pc];rfl,←startPC a] at q
  have cap := PortRoster.Picks.paid (u:=u) (Nat.lt_of_lt_of_le legal.1 legal.2.1) L.length
  have v := f.frame
  refine ⟨jump y (addr (start a pre)),j,?_,Nat.le_trans h cap,rfl,⟨v.same,v.field,v.val,v.res⟩,g,l,m⟩
  rw [step,pos,PortChart.progEq]
  rw [PortChart.progEq pre] at q
  simp only [start,List.append_assoc] at q ⊢
  exact q

#print axioms startPC
#print axioms link
#print axioms run
end PortRosterPath
