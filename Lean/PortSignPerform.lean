import PortSignStages
/-! The actual four-phase transfer computes the signed formula, without
passing a cut-distance oracle, normalized height oracle, or source map. -/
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
open ParityPeelPass (Gate)
open ParityInstall (Tags)
variable {a : Tags Nat} {m₀ : Nat→Nat} {e : Gate Nat} {es : List (Gate Nat)}
open PortGauge.Form (Raw)
open ParityBud (sep)
variable {sets : Nat→Nat→Bool}

structure Work (x : Ctrl F P) (N T D U B J X : Nat) (a : Tags Nat) (m₀ : Nat→Nat)
    (es : List (Gate Nat)) (xs ks : List Nat) (sets : Nat→Nat→Bool)
    (f : Nat→Lex P) : Prop where
  tune : Tuned x N T D U
  start : x.index 26=J
  first : x.index 21=B
  rows : x.index 19=X
  last : x.index 14=X+xs.length
  endAt : x.index 18=B+7*ks.length
  stop : x.index 18=J+7*es.length
  low : T+2*N≤B
  new : B≤J
  high : B+7*ks.length≤D
  ahead : T+2*N≤X
  labels : Raw x X xs
  fresh : Gates x N a m₀ J es
  bill : Bills x T N sets f B ks

theorem Work.next (m : Work x N T D U B J X a m₀ es xs ks sets f)
    (ed : Change x y T D N) : Work y N T D U B J X a m₀ es xs ks sets f := by
  have l := m.tune.low
  have k := m.low
  have n := m.new
  exact ⟨m.tune.next ed,(ed.ix 26 (by decide) (by omega)).trans m.start,
    (ed.ix 21 (by decide) (by omega)).trans m.first,(ed.ix 19 (by decide) (by omega)).trans m.rows,
    (ed.ix 14 (by decide) (by omega)).trans m.last,(ed.ix 18 (by decide) (by omega)).trans m.endAt,
    (ed.ix 18 (by decide) (by omega)).trans m.stop,k,n,m.high,m.ahead,
    rawNext m.labels ed l m.ahead,m.fresh.next ed l (by omega),m.bill.next ed l k m.high⟩

def corrected (g : Nat→Nat) (col f : Nat→Lex P) (sets : Nat→Nat→Bool)
    (xs ks : List Nat) (i : Nat) :=
  (if i∈xs then -col (g i) else col (g i))-sep sets f ks i (g i)

theorem performRun (sc : Scalars P) (u : Input F P)
    (m : Work x N T D U B J X a m₀ es xs ks sets f)
    (nd : xs.Nodup) (bd : ∀i∈xs,i<N) :
    ∃y,Runs sc u perform x y (performFee N es.length xs.length ks.length) ∧ Change x y T D N ∧
      Vector y N D (corrected (wire a m₀ id es) (raw x U) f sets xs ks) := by
  obtain ⟨x₁,p₁,t₁,l₁,q₁⟩ := seedRun sc u m.tune
  have sep₀ := m.tune.sep
  have k₁ := m.next t₁
  have j₁ : Linked x₁ N T D U id := by
    refine ⟨k₁.tune,l₁,fun _ i=>i,?_⟩
    intro i hi;rw [q₁ _ hi,t₁.price (i:=id i) (D:=U) (by simp only [id];omega)]
    rfl
  obtain ⟨x₂,p₂,t₂,l₂⟩ := applySourceRun sc u j₁ k₁.start (Nat.le_trans k₁.low k₁.new)
    k₁.stop k₁.fresh
  have k₂ := k₁.next t₂
  obtain ⟨x₃,p₃,t₃,l₃,q₃⟩ := applyRowRun sc u l₂ k₂.rows k₂.ahead k₂.last k₂.labels nd bd
  have k₃ := k₂.next t₃
  obtain ⟨y,p₄,t₄,q₄⟩ := applyBillRun sc u k₃.tune k₃.first k₃.endAt k₃.low k₃.high
    k₃.bill l₃ l₂.bound
  have e := t₁.trans t₂
  refine ⟨y,(p₁.seq (p₂.seq (p₃.seq p₄))).mono (by unfold performFee;omega),
    (e.trans t₃).trans t₄,?_⟩
  intro i hi
  have b := l₂.bound _ hi
  rw [q₄ _ hi,q₃ _ hi,corrected,e.price (D:=U) (i:=wire a m₀ id es i) (by omega)]

#print axioms Work.next
#print axioms performRun

end PortSignInstall
