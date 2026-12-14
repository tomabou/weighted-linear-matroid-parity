import PortSignWire
import PortChartContactRotate
/-! The decoded formula on real, retained, and fresh labels is precisely
the signed price of the newly created proposal. -/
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
open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest reserve rack rackRows rackCols rackAxes)
open PortChart.Exit.Reopen.Gauge (feesContact)
open ParityBud (sep)
open ParityPivotDual (col)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P} {b : Proposal F (Lex P)}

def sourceMap (b : Proposal F (Lex P)) :=
  wire (b.tags b.matching) b.matching id b.newGates

def formula (b : Proposal F (Lex P)) (w : Nat→Lex P) :=
  corrected (sourceMap b) w b.p b.zones (rack b).rows (b.old++b.new)

def Pre (b : Proposal F (Lex P)) (w : Nat→Lex P) :=
  ∀i∈b.beforeRows++b.beforeCols,w i=col b.beforeRows b.a i

theorem formulaEq (b : Proposal F (Lex P)) (w : Nat→Lex P) (i : Nat)
    (perm : (b.old++b.new).Perm b.cs) :
    formula b w i=col b.rows (fun j=>w (sourceMap b j)) i-b.amount i (sourceMap b i) := by
  simp only [formula,corrected,Proposal.amount,col,(rackRows b).mem_iff,
    ParityInvariantCuts.permutation perm]

theorem separate (ok : h.Contact sc u) : Separate h.board.newGates := by
  have l := ok.annotation.plan.labels
  have e := (List.nodup_append.mp l.after).1
  refine ⟨(List.nodup_append.mp (List.nodup_append.mp e).2.1).2.1,
    (List.nodup_append.mp l.before).2.1,?_⟩
  exact fun i m n=>l.fresh i m (List.mem_append_right _ n)

theorem unchanged (ok : h.Contact sc u)
    (live : i∈h.board.beforeRows++h.board.beforeCols) : sourceMap h.board i=i := by
  have l := ok.annotation.plan.labels
  apply wireMiss
  · intro row
    rcases List.mem_append.mp live with r|s
    · exact l.fresh _ row (List.mem_append_left _ r)
    obtain ⟨p,m,e⟩ := List.mem_map.mp row
    subst i; exact ok.annotation.plan.fresh _ m s
  intro col₀
  rcases List.mem_append.mp live with r|s
  · exact (List.nodup_append.mp l.before).2.2 i r i col₀ rfl
  exact l.sep i s (List.mem_append_right _ col₀)

theorem zeroCut (b : Proposal F (Lex P)) (i : Nat) : b.amount i i=0 := by
  unfold Proposal.amount
  induction b.cs with
  | nil => rfl
  | cons _ _ ih => rw [sep,ite_eq_left rfl,ih]; grind

theorem oldPrice (ok : h.Contact sc u) (pre : Pre h.board f)
    (live : i∈h.board.beforeRows++h.board.beforeCols) :
    formula h.board f i=h.board.signed i := by
  have old : i∈h.board.src ↔ i∈h.board.beforeRows := by
    rcases List.mem_append.mp live with r|s
    · exact iff_of_true (List.mem_append_left _ r) r
    have o : i∉h.board.src := ok.annotation.plan.labels.sep _ s
    exact iff_of_false o (fun e=>o (List.mem_append_left _ e))
  rw [formulaEq _ _ _ ok.annotation.all,Proposal.signed,Proposal.prices]
  simp only [col,ParityDecode.signed,old,unchanged ok live,pre i live,
    ok.capital.same _ live,zeroCut]
  grind only

#print axioms formulaEq
#print axioms separate
#print axioms unchanged
#print axioms zeroCut
#print axioms oldPrice

end PortSignInstall
