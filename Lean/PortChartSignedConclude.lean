import PortChartSignedScene

/-! A cap-only termination writes the actual limit to the event registers;
a contact termination uses the actual selected packet. No contact label
is claimed when a tie goes to the cap. -/
namespace PortChart.Cutoff
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex)
open TensorBlocks (Table)
open StencilPort (header)
open PortWorld (Init Request zone clone series firstHeads reserve reserveFee Hit Link Padded)
open PortRecordBank (Trees)
open PortScanSort (levels)
open PortScanTariff (packet)
open PortLaneProofBill (orient)
open PortLaneProofDeadline (packed)
open PortWorldActual (task value warm config bill)
open PortWorldDeadline (SafeYard checkedOrder)
open PortLaneSceneDeadline (Saved)
open PortGauge.Trim.Yard (vault beforeVault gap fence)
open ForestLine.Executable (Desk)
open PortStrips (Shadow Parked)
open PortSignedCap (contactTime)
open PortClockShift (snapshot snapshotRun)
open PortRefresh (fetchRun fetchCost)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : Request t price D x} {cap : Option (Lex P)} {u : Input F P} {sc : Scalars P}

structure Frame (x y: Ctrl F P) : Prop where
  keep : ∀i,i<10 ∨ 128≤i → y.index i=x.index i
  vals : ∀i,16≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem Frame.link (q : Frame x y) (wide : 128≤header t) (u : Input F P) (R:Nat) :
    Link t u R x y :=
  ⟨⟨fun i h _ _=>q.keep _ (by omega),fun i _=>congrFun q.field i,
    fun i h _=>q.vals i h,q.res⟩,fun i lo _=>q.keep i (.inr lo)⟩

theorem Picked.updated (q : Picked prior cap y) :
    Picked prior cap (setI y 104 1) := by
  refine ⟨q.status,?_⟩
  intro i m
  obtain ⟨e,val,amount,hi,left,right⟩:=q.found i m
  let z:=setI y 104 1
  have keep (j:Nat) (lo:128≤j) : z.index j=y.index j:=set_ne _ _ (by omega)
  have h₁:z.index 101=y.index 101:=rfl
  have h₂:z.index (z.index 101+2)=y.index (y.index 101+2):=by rw [h₁,keep _ (by omega)]
  have h₃:z.index (z.index 101+3)=y.index (y.index 101+3):=by rw [h₁,keep _ (by omega)]
  refine ⟨?_,val,amount,hi,by rw [show (setI y 104 1).index _=_ from h₂];exact left,
    by rw [show (setI y 104 1).index _=_ from h₃];exact right⟩
  change PortLaneWholeOutput.decoded z=_
  unfold PortLaneWholeOutput.decoded
  dsimp only
  rw [h₂,h₃,h₁,keep (_+5) (by omega),keep (_+1) (by omega),keep (_+1) (by omega)]
  exact e

theorem chosen {q : FiveScan.Task Nat Nat (Lex P) F} {i : Nat×Nat}
    (m : (FiveScan.run q).winner=some i) :
    (FiveScan.run q).time=some (FiveScan.due q i) := by
  rw [(FiveScan.verified q).1] at m ⊢
  rcases (FiveScan.receipt q (FiveScan.order q)).2 with ⟨_,f,_⟩|⟨j,_,_,_,f,ans⟩
  · rw [m] at f;contradiction
  rw [m] at f; cases f;exact ans

theorem empty {q : FiveScan.Task Nat Nat (Lex P) F}
    (m : (FiveScan.run q).winner=none) : (FiveScan.run q).time=q.cap := by
  rw [(FiveScan.verified q).1] at m ⊢
  rcases (FiveScan.receipt q (FiveScan.order q)).2 with ⟨_,_,ans⟩|⟨j,_,_,_,f,_⟩
  · exact ans
  rw [m] at f;contradiction

theorem fetched (h : Picked prior cap y) {e : Nat×Nat}
    (win : (FiveScan.run (capped (task prior) cap)).winner=some e) :
    ∃z,Runs D.sc D.u (snapshot ;;ₚ fetchCost) y z 36 ∧
      Frame y z ∧ Hit prior.desk D.u.n e z := by
  obtain ⟨decode,val,fee,high,left,right⟩ := h.found e win
  obtain ⟨d,s,stable,out⟩ := snapshotRun D.sc D.u high left right
  have same := stable.keep 101 (by decide)
  obtain ⟨z,m,q⟩ := fetchRun D.sc D.u (x:=d) (by omega)
  refine ⟨z,s.seq m,⟨fun i a=>(q.fix i (by omega) (by omega)).trans (stable.keep i (by omega)),
    fun i a=>(q.vals i (by omega) (by omega)).trans (congrFun stable.val _),
    q.field.trans stable.field,q.res.trans stable.res⟩,q.pair.trans (out.trans decode),
    (congrFun q.field 1).trans ((congrFun stable.field _).trans val),?_⟩
  rw [q.cost,same,PortDeadlineMerge.key,stable.val]; exact fee

theorem finish (h : Picked prior cap y) (p : Preloaded y cap) :
    ∃z,Runs D.sc D.u conclude y z 44 ∧ Frame y z ∧ Decoded prior.desk D.u.n cap z := by
  let r:=setI y 104 1
  let q:=capped (task prior) cap
  have init : Runs D.sc D.u (block [.lit 104 1]) y r 1:=straight _ _ _ _
  have keep (i:Nat) (a:i<10 ∨ 128≤i) : r.index i=y.index i:=set_ne _ _ (by omega)
  have f : r.index 103=(if (FiveScan.run q).winner.isSome then 2 else 1):=h.updated.status
  have l : r.index 104=1:=rfl
  cases win : (FiveScan.run q).winner with
  | none =>
    have yes : test r (.le 103 104) := by simp [test,f,l,win]
    have t : Runs D.sc D.u (block useCap) r (after D.sc r useCap) 3:=straight _ _ _ _
    refine ⟨_,(init.seq (Runs.yes yes t _)).mono (by decide),
      ⟨keep,fun i lo=>cutoffFrame (x:=r) i lo,rfl,rfl⟩,?_,?_⟩
    · intro d eq
      change (FiveScan.run q).time=some d at eq
      rw [empty win] at eq
      rw [cutoffPrice]
      exact p _ eq
    · intro i eq
      change (FiveScan.run q).winner=some i at eq;rw [win] at eq;contradiction
  | some e =>
    have no : ¬test r (.le 103 104) := by simp [test,f,l,win]
    obtain ⟨z,d,g,a⟩:=fetched h.updated win
    refine ⟨z,(init.seq (Runs.no no d _)).mono (by decide),
      ⟨fun i m=>(g.keep _ m).trans (keep _ m),g.vals,g.field,g.res⟩,?_,?_⟩
    · intro d eq
      change (FiveScan.run q).time=some d at eq
      rw [chosen win] at eq
      exact a.amount.trans (Option.some.inj eq)
    · intro i eq
      change (FiveScan.run q).winner=some i at eq;rw [win] at eq; cases eq;exact a

#print axioms Frame.link
#print axioms Picked.updated
#print axioms chosen
#print axioms empty
#print axioms fetched
#print axioms finish
end PortChart.Cutoff
