import PortScrubOrder

/-! Physical address load for the three streaming passes. The only
external position used is the saved allocation pointer. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}

def workBase (T N : Nat) := T+25*N
def roles (T N : Nat) := T+24*N
def tags (T N : Nat) := T+8*N

structure Range (N T A : Nat) : Prop where
  low : 64≤A
  high : A+N≤T

structure Start (N T A : Nat) (x : Ctrl F P) : Prop where
  size : x.index 1=N
  archive : x.index 12=A
  owners : x.index 19=T+2*N
  labels : x.index 20=tags T N
  roles : x.index 21=PortScrub.roles T N
  root : x.index 28=T
  work : x.index 16=workBase T N

def atStep (d src dist : Nat) := block [.mov d src] ;;ₚ hop d 1 dist
def seed (t : Table) :=
  ((((((PortRole.recover t ;;ₚ PortRoster.prep t) ;;ₚ atStep 28 36 256) ;;ₚ
    atStep 19 28 2) ;;ₚ atStep 20 19 6) ;;ₚ atStep 21 20 16) ;;ₚ atStep 16 21 1)

structure Step (x y : Ctrl F P) (d src dist : Nat) : Prop where
  sum : y.index d=x.index src+x.index 1*dist
  fix : ∀ i,i≠d→i≠11→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem atRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (d src dist : Nat)
    (one : d≠1) (other : d≠11) :
    ∃ y,Runs sc u (atStep d src dist) x y (x.index 1*(dist+3)+3) ∧ Step x y d src dist := by
  let v := setI x d (x.index src)
  have eq : v.index 1=x.index 1 := set_ne _ _ one.symm
  have run := hopRun sc u v d 1 dist one other (by decide)
  rw [eq] at run
  refine ⟨jumped v d dist (x.index 1),((straight sc u x [.mov d src]).seq run).mono
    (by change 1+_≤_;omega),?_,?_,rfl,rfl,rfl⟩
  · unfold jumped v
    rw [set_ne _ _ other,set_eq,set_eq]
  intro i a b
  unfold jumped v
  rw [set_ne _ _ b,set_ne _ _ a,set_ne _ _ a]

theorem Step.fit (h : Step x y i j k) (hd : 10≤i) (hi : i≤36) : Untouched x y 10 36 :=
  ⟨fun _ l=>h.fix _ (by omega) (by omega),h.field,h.val,h.res⟩

theorem fromBase (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x) :
    ∃ y, Runs sc u (PortRole.recover t ;;ₚ PortRoster.prep t) x y (165*physical u.n+62) ∧
      Untouched x y 10 36 ∧ y.index 12=extent t u ∧ y.index 36=R := by
  obtain ⟨v,c,f,r,k⟩ := PortRole.recoverRun sc sp
  have high := PortFreshBank.before t u
  have layout : PortRoster.Layout t u v := by
    refine ⟨(k _ (by omega) (by omega)).trans sp.dim,
      (k _ (by omega) (by omega)).trans sp.pairs,sp.small,?_⟩
    rw [k _ (by omega) (by omega)]
    exact sp.room
  obtain ⟨w,e,m,l⟩ := PortRoster.prepRun sc layout
  exact ⟨w,(c.seq e).mono (by unfold PortScanMeta.fee physical;omega),
    ⟨fun _ a=>(m.same _ (by omega)).trans (f.same _ a),m.field.trans f.field,
      m.val.trans f.val,m.res.trans f.res⟩,l.memory,(m.same _ (by decide)).trans (r.trans ar.first)⟩

theorem seedRun (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (size : x.index 1=physical u.n) :
    ∃ y,Runs sc u (seed t) x y (461*physical u.n+77) ∧ Untouched x y 10 36 ∧
      Start (physical u.n) (mark u.n R) (extent t u) y := by
  obtain ⟨z,run,base,ext,root⟩ := fromBase sc sp ar
  have dim := (base.same 1 (by decide)).trans size
  obtain ⟨d,r₁,a⟩ := atRun sc u z 28 36 256 (by decide) (by decide)
  obtain ⟨e,r₂,b⟩ := atRun sc u d 19 28 2 (by decide) (by decide)
  obtain ⟨g,r₃,c⟩ := atRun sc u e 20 19 6 (by decide) (by decide)
  obtain ⟨h,r₄,m⟩ := atRun sc u g 21 20 16 (by decide) (by decide)
  obtain ⟨y,r₅,q⟩ := atRun sc u h 16 21 1 (by decide) (by decide)
  have fix (i : Nat) (lo : i<10 ∨ 36<i) : y.index i=x.index i :=
    (q.fix _ (by omega) (by omega)).trans ((m.fix _ (by omega) (by omega)).trans
    ((c.fix _ (by omega) (by omega)).trans ((b.fix _ (by omega) (by omega)).trans
    ((a.fix _ (by omega) (by omega)).trans (base.same i lo)))))
  have a1 := (a.fix 1 (by decide) (by decide)).trans dim
  have b1 := (b.fix 1 (by decide) (by decide)).trans a1
  have c1 := (c.fix 1 (by decide) (by decide)).trans b1
  have m1 := (m.fix 1 (by decide) (by decide)).trans c1
  have a2 := a.sum
  have b2 := b.sum
  have c2 := c.sum
  have m2 := m.sum
  have q2 := q.sum
  refine ⟨y,((((run.seq r₁).seq r₂).seq r₃).seq r₄ |>.seq r₅).mono (by omega),
    ⟨fix,q.field.trans (m.field.trans (c.field.trans (b.field.trans (a.field.trans base.field)))),
      q.val.trans (m.val.trans (c.val.trans (b.val.trans (a.val.trans base.val)))),
      q.res.trans (m.res.trans (c.res.trans (b.res.trans (a.res.trans base.res))))⟩,
    (fix _ (by decide)).trans size,?_,?_,?_,?_,?_,?_⟩
  · rw [q.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide),
      c.fix _ (by decide) (by decide),b.fix _ (by decide) (by decide),
      a.fix _ (by decide) (by decide),ext]
  · rw [q.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide),
      c.fix _ (by decide) (by decide)]
    unfold mark;omega
  · rw [q.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide)]
    unfold tags mark;omega
  · rw [q.fix _ (by decide) (by decide)]
    unfold roles mark;omega
  · rw [q.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide),
      c.fix _ (by decide) (by decide),b.fix _ (by decide) (by decide)]
    unfold mark;omega
  unfold workBase mark;omega

#print axioms atRun
#print axioms Step.fit
#print axioms fromBase
#print axioms seedRun

end PortScrub
