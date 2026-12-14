import PortScrubSeed

/-! Reserve a dimension-eight bank builder outside the tournament and
outside all live masks. The input still has its original dimension. -/
namespace PortRefresh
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
open PortScrub (atRun atStep)

def queue (N R : Nat) := R+312*N
def copyBase (N R : Nat) := R+319*N
def heap (N R : Nat) := R+320*N
def fence (N R i : Nat) := 128≤i ∧ (i<R ∨ heap N R≤i)

def init (t : Table) :=
  ((((((PortRole.recover t ;;ₚ PortRoster.prep t) ;;ₚ atStep 28 36 256) ;;ₚ
    atStep 36 28 24) ;;ₚ atStep 27 36 32) ;;ₚ atStep 37 27 7) ;;ₚ atStep 97 37 1)

structure Range (N T A p C : Nat) : Prop where
  start : 128≤p
  low : p+2*N≤A
  high : A+N≤T
  disjoint : T+6*N≤C

structure Start (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P) : Prop where
  dim : x.index 1=physical u.n
  ptr : x.index 10=queueBase t u
  roster : x.index 12=extent t u
  dirs : x.index 28=mark u.n R
  roles : x.index 36=PortRole.bank u.n R
  output : x.index 27=queue (physical u.n) R
  tmp : x.index 37=copyBase (physical u.n) R
  space : x.index 97=heap (physical u.n) R

structure Idle (x y : Ctrl F P) : Prop where
  fix : ∀ i,i<10 ∨ 37<i ∧ i≠97 → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
theorem beginAt (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x) :
    ∃ y, Runs sc u (PortRole.recover t ;;ₚ PortRoster.prep t) x y (165*physical u.n+62) ∧
      Untouched x y 10 36 ∧ y.index 10=queueBase t u ∧ y.index 12=extent t u ∧ y.index 36=R := by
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
      m.val.trans f.val,m.res.trans f.res⟩,l.left,l.memory,(m.same _ (by decide)).trans (r.trans ar.first)⟩

theorem initRun (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (size : x.index 1=physical u.n) :
    ∃ y,Runs sc u (init t) x y (500*physical u.n+77) ∧ Idle x y ∧ Start t u R y := by
  obtain ⟨z,run,base,ptr,ext,root⟩ := beginAt sc sp ar
  have dim := (base.same 1 (by decide)).trans size
  obtain ⟨d,r₁,a⟩ := atRun sc u z 28 36 256 (by decide) (by decide)
  obtain ⟨e,r₂,b⟩ := atRun sc u d 36 28 24 (by decide) (by decide)
  obtain ⟨g,r₃,c⟩ := atRun sc u e 27 36 32 (by decide) (by decide)
  obtain ⟨h,r₄,m⟩ := atRun sc u g 37 27 7 (by decide) (by decide)
  obtain ⟨y,r₅,q⟩ := atRun sc u h 97 37 1 (by decide) (by decide)
  have da := (a.fix 1 (by decide) (by decide)).trans dim
  have db := (b.fix 1 (by decide) (by decide)).trans da
  have dc := (c.fix 1 (by decide) (by decide)).trans db
  have dm := (m.fix 1 (by decide) (by decide)).trans dc
  have ad : d.index 28=mark u.n R := by
    rw [a.sum,dim,root];unfold mark;omega
  have bd : e.index 36=PortRole.bank u.n R := by
    rw [b.sum,da,ad];unfold mark PortRole.bank;omega
  have cd : g.index 27=queue (physical u.n) R := by
    rw [c.sum,db,bd];unfold queue PortRole.bank;omega
  have md : h.index 37=copyBase (physical u.n) R := by
    rw [m.sum,dc,cd];unfold queue copyBase;omega
  have same (i) (h : i≠11 ∧ i≠27 ∧ i≠28 ∧ i≠36 ∧ i≠37 ∧ i≠97) :
      y.index i=z.index i := by
    rw [q.fix _ (by omega) (by omega),m.fix _ (by omega) (by omega),
      c.fix _ (by omega) (by omega),b.fix _ (by omega) (by omega),a.fix _ (by omega) (by omega)]
  refine ⟨y,(((((run.seq r₁).seq r₂).seq r₃).seq r₄).seq r₅).mono (by omega),
    ⟨fun i h => (same _ (by omega)).trans (base.same _ (by omega)),
      q.field.trans (m.field.trans (c.field.trans (b.field.trans (a.field.trans base.field)))),
      q.val.trans (m.val.trans (c.val.trans (b.val.trans (a.val.trans base.val)))),
      q.res.trans (m.res.trans (c.res.trans (b.res.trans (a.res.trans base.res))))⟩,
    (same _ (by decide)).trans dim,(same _ (by decide)).trans ptr,(same _ (by decide)).trans ext,
    ?_,?_,?_,?_,?_⟩
  · rw [q.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide),
      c.fix _ (by decide) (by decide),b.fix _ (by decide) (by decide),ad]
  · rw [q.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide),
      c.fix _ (by decide) (by decide),bd]
  · rw [q.fix _ (by decide) (by decide),m.fix _ (by decide) (by decide),cd]
  · rw [q.fix _ (by decide) (by decide),md]
  rw [q.sum,dm,md];unfold copyBase heap;omega

#print axioms beginAt
#print axioms initRun

end PortRefresh
