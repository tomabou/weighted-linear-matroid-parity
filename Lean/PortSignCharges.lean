import PortSignMirror
/-! Stream old and fresh cut cards. Each cut costs 24N+24, even on the
unary-address machine, including a mirror of the entire membership stream. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {w : Lex P}

variable {sets : Nat→Nat→Bool}
open ParityBud (sep)

def Bills (x : Ctrl F P) (T N : Nat) (sets : Nat→Nat→Bool) (f : Nat→Lex P) :
    Nat→List Nat→Prop
  | _,[] => True
  | q,k::ks => value x q=f k ∧ T+2*N≤x.index (q+3) ∧
    (∀i<N,x.index (x.index (q+3)+i)=(sets k i).toNat) ∧ Bills x T N sets f (q+7) ks

theorem Bills.next (a : Bills x T N sets f B ks) (m : Change x y T D N)
    (lo : 49≤T) (l : T+2*N≤B) (r : B+7*ks.length≤D) :
    Bills y T N sets f B ks := by
  induction ks generalizing B with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at r
    have base := a.2.1
    have pt := m.ix (B+3) (by omega) (by omega)
    exact ⟨(m.key (by omega)).trans a.1,by rwa [pt],fun i hi=>by
      rw [pt,m.ix (x.index (B+3)+i) (by omega) (by omega),a.2.2.1 _ hi],
      ih a.2.2.2 (by omega) (by omega)⟩

def item := mirror ;;ₚ lane ;;ₚ Replay.many 35 7
def payAll := loop (.le 18 35) item
def payFee (N m : Nat) := m*(24*N+24)+1

theorem itemRun (sc : Scalars P) (u : Input F P) (m : Tuned x N T D U)
    (cur : x.index 35=q) (lo : T+2*N≤q) (hi : q+2≤D)
    (bits : T+2*N≤x.index (q+3))
    (data : ∀i<N,x.index (x.index (q+3)+i)=(s i).toNat)
    (links : Links x N T g) (bd : Bounded N g) :
    ∃y,Runs sc u item x y (24*N+22) ∧ Delta x y T (T+N) D (D+2*N) ∧
      y.index 35=q+7 ∧ ∀i<N,raw y D i=raw x D i-cut g s (value x q) i := by
  obtain ⟨v,p,b,h,w⟩ := mirrorRun sc u m cur lo rfl bits data
  have mv := m.next ((patched b D D).enlarge (by omega) (by omega) (by omega) (by omega))
  obtain ⟨z,r,e,j,k⟩ := laneRun sc u mv h hi w
    (links.keep (patched b D D) m.low (by omega)) bd
  let y := setI z 35 (z.index 35+7)
  have edit : Delta x y T (T+N) D (D+2*N) := by
    refine ⟨?_,fun _ hh=>(e.val _ hh).trans (congrFun b.val _),e.field.trans b.field,
      e.res.trans b.result⟩
    intro i u₁ u₂
    unfold y;rw [set_ne _ _ (by omega),e.ix i u₁ (by omega),(patched b D D).ix _ u₁ u₂]
  refine ⟨y,(p.seq (r.seq (Replay.manyRun sc u z 35 7))).mono (by omega),
    edit,by unfold y;rw [set_eq,j],?_⟩
  intro i hi'
  change raw z D i=_
  rw [k i hi']
  simp only [raw,value,b.val]

theorem payAllRun (sc : Scalars P) (u : Input F P) (m : Tuned x N T D U)
    (cur : x.index 35=B) (stop : x.index 18=B+7*ks.length) (lo : T+2*N≤B)
    (hi : B+7*ks.length≤D) (data : Bills x T N sets f B ks)
    (links : Links x N T g) (bd : Bounded N g) :
    ∃y,Runs sc u payAll x y (payFee N ks.length) ∧ Change x y T D N ∧
      ∀i<N,raw y D i=raw x D i-sep sets f ks i (g i) := by
  induction ks generalizing B x with
  | nil =>
    have done : test x (.le 18 35) := by rw [test,stop,cur];simp
    refine ⟨x,(Runs.stop sc u done item).mono (by simp [payFee]),Delta.self _ _ _ _ _,?_⟩
    intro i _
    rw [sep];grind
  | cons k ks ih =>
    rw [List.length_cons] at stop hi ⊢
    have go : ¬test x (.le 18 35) := by rw [test,stop,cur];omega
    obtain ⟨v,p,b,h,r⟩ := itemRun sc u m cur lo (by omega)
      data.2.1 data.2.2.1 links bd
    have edit : Change x v T D N := b.enlarge (by omega) (by omega) (by omega) (by omega)
    have low := m.low
    obtain ⟨y,c,e,a⟩ := ih (m.next edit) h
      (by rw [b.ix 18 (by omega) (by omega),stop];omega) (by omega) (by omega)
      (data.2.2.2.next edit low (by omega) (by omega)) (links.keep b low (by omega))
    refine ⟨y,(Runs.again go p c).mono (by unfold payFee;rw [Nat.succ_mul ks.length];omega),edit.trans e,?_⟩
    intro i hi'
    rw [a i hi',r i hi',cut,data.1,sep]
    grind only

#print axioms Bills.next
#print axioms itemRun
#print axioms payAllRun

end PortSignInstall
