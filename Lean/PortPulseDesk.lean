import PortPulseNames
import PortChartSweepHook

/-! The sweep receipt is a deterministic observer. It consumes each real
cut's exact compacted key list and each real discovery's key, before
the corresponding change to the desk. No prediction of a future path. -/
namespace PortPulse
open Lean.Grind ParityMachine ParityCode ParityPrice
open PortChart PortChart.Exit PortChart.Exit.Sweeper
open PortChart.Exit.Potential (keys white key fresh keyIn narrow)
open ForestLine.Executable (Desk Fork Cutout Frontline)
open ForestLine.Executable.Desk (Response)
open PortLedger (Outside Valid)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {g : Nat} {s z y : Frontline F P} {i j k r t d : Nat}
    {a : Desk F P} {c : Cutout} {mark : Nat → Option Nat}

structure Archive where
  calls : Calls
  tag : Label

def nil : Archive := ⟨[],id⟩

def Names (g : Nat) (s : Frontline F P) (b : Archive) : Prop :=
  Stock g b.calls b.tag (keys s.desk) (white s.desk s.mark) s.desk.waiting

variable {b : Archive}
theorem zero (sub : keys s.desk ⊆ List.range g) : Names g s nil :=
  start sub (fun _ m=>(fresh.mp m).1) _

theorem Names.ready (h : Names g s b) : Valid g (waiting g b.calls) := h.toJournal.pending
theorem Names.done (h : Names g s b) : Valid g (book g b.calls) := h.toJournal.valid

def renameAt (g : Nat) (b : Archive) (a : Desk F P) (c : Cutout) : Archive :=
  ⟨b.calls ++ [fold g b.calls b.tag (c.keys a.s.g.block)],
   rename g b.calls b.tag (a.s.tipKey c)⟩

def wakeAt (b : Archive) (a : Desk F P) (j : Nat) : Archive :=
  ⟨b.calls ++ [discover (b.tag (a.s.g.block j))],b.tag⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {w : Books P} {δ : Lex P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def receipt (g : Nat) (s : Frontline F P) (_ : Books P) (b : Archive) : Archive :=
  match s.desk.meet with
  | some (i,j) => renameAt g b s.desk (s.desk.indexedFork i j)
  | none =>
    match s.desk.discover with
    | some (_,j) => wakeAt b s.desk j
    | none => b

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Names.rise (h : Names g s b) (atRest : s.desk.s.g.block j ∈s.desk.waiting)
    (i : Nat) : Names g (s.rising i j) (wakeAt b s.desk j) := by
  have scope : s.desk.waiting ⊆ keys s.desk := by
    intro k m
    obtain ⟨u,old,_,eq⟩ := Desk.waitingEq.mp m
    exact key.mpr ⟨u,old,eq⟩
  have short := s.desk.reduced (s.pool j) i j
  exact h.wake scope atRest short.1 short.2

omit [DecidableEq F] [DecidableEq P] [DecidableLE P] in
theorem batch (v : a.LiveState sc) (f : Fork v.family i j c)
    (plan : a.s.Plan c t d)
    (legal : 2≤(c.keys a.s.g.block).length ∨ mark (a.s.tipKey c)=none) :
    Merge (a.s.tipKey c) (c.keys a.s.g.block) (keys a) (white a mark) :=
  ⟨f.keys,fun _ m=>keyIn v f m,plan.tip,legal.imp_right (fun p=>fresh.mpr ⟨keyIn v f plan.tip,p⟩)⟩

omit [DecidableEq F] [DecidableEq P] [DecidableLE P] in
theorem Names.collapse (h : Names g s b) (v : s.desk.LiveState sc)
    (f : Fork v.family i j c) (fr : s.desk.shelf.Fresh (s.desk.tag c t d))
    (plan : s.desk.s.Plan c t d) (stem : s.desk.s.before c=some r)
    (legal : 2≤(c.keys s.desk.s.g.block).length ∨ s.mark (s.desk.s.tipKey c)=none) :
    Names g ⟨s.desk.clip c t d,Response.fuse.next s.desk c d s.mark,s.pool⟩
      (renameAt g b s.desk c) := by
  refine h.merge (batch v f plan legal) (fun _ m e=>narrow fr plan m e) ?_
    (Desk.waitingLocal (e:=.fuse) fr)
  intro k m
  obtain ⟨mem,off⟩ := fresh.mp m
  have out : k≠s.desk.s.tipKey c := by
    rintro rfl
    simp [Response.next,stem] at off
  have other := narrow fr plan mem out
  simp only [Response.next,out,other.2,↓reduceIte] at off
  exact ⟨fresh.mpr ⟨other.1,off⟩,out⟩

theorem Names.join (h : Names g s b) (a : OpenPhase sc u s w) (q : Clear s)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j) :
    Names g (s.joining i j) (renameAt g b s.desk (s.desk.indexedFork i j)) := by
  let v := a.base.armed.ready.live
  let c := s.desk.indexedFork i j
  let t := s.desk.vacant
  let arrive (e : Response) : Frontline F P :=
    ⟨e.apply s.desk c t (t+1),e.next s.desk c (t+1) s.mark,s.pool⟩
  have f : Fork v.family i j c := v.forkRead hit same
  have fr := s.desk.fresh c
  have plan := v.book.plan rfl rfl f (v.free fr)
  obtain ⟨r,stem⟩ := a.base.plain.indexed v hit same
  obtain ⟨equ,legal⟩ := q.structural a hit same
  have rew : s.joining i j=arrive .fuse := congrArg arrive equ
  rw [rew]
  exact h.collapse v f fr plan stem legal

theorem Names.step (h : Names g s b) (a : OpenPhase sc u s w) (q : Clear s)
    (e : s.next=some z) :
    Names g z (receipt g s w b) ∧
      ∃ o, (receipt g s w b).calls=b.calls++[o] ∧
        o.create.length=(if s.desk.meet.isSome then 1 else 0) := by
  unfold Frontline.next at e
  unfold receipt
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases f : s.desk.discover with
    | none => simp [f] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [f,Option.some.injEq] at e
      subst z
      have v := a.base.armed.ready.live
      obtain ⟨_,_,idle,_,hit⟩ := v.discovered f
      have on := (ForestLine.Executable.Shelf.places v.sparse hit).2
      have atRest := Desk.waitingEq.mpr ⟨j,on,idle,rfl⟩
      exact ⟨h.rise atRest i,discover (b.tag (s.desk.s.g.block j)),rfl,rfl⟩
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [same,↓reduceIte,Option.some.injEq] at e
      subst z
      let v := a.base.armed.ready.live
      let c := s.desk.indexedFork i j
      have f : Fork v.family i j c := v.forkRead m same
      have plan := v.book.plan rfl rfl f (v.free (s.desk.fresh c))
      have good := batch v f plan (q.structural a m same).2
      refine ⟨h.join a q m same,fold g b.calls b.tag (c.keys s.desk.s.g.block),rfl,?_⟩
      rw [good.born]
      rfl
    simp [same] at e

#print axioms Names.step
end PortPulse
