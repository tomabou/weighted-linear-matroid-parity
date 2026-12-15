import PeelLeadCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Publish the paired stream using two actual indirect stores at K
and K+1. All manifest and terminal membership banks survive. -/
namespace PeelSeal
open Lean.Grind PeelImage StencilCode StencilPort StencilPivotCursor
  StencilPivotWindow StencilQuiet ParityMachine
open RollCode (Tape setI)
open FiveStore (Store)
open TensorBlocks (Table)
open StencilPivotQueue (Pairs)
open PortPeelABI (Output)

variable {F : Type} {x y z : Tape F} {t : Table} {N w D p : Nat}
  {b : PeelCode.State} {xs : Pairs}

theorem readback {a : Nat → Nat} (v : PeelLoop.words a p xs)
    (f : ∀ i, p≤i → i<p+2*xs.length → y.ix i=a i) :
    StencilPivotQueue.words y p xs := by
  induction xs generalizing p with
  | nil => exact trivial
  | cons e xs ih =>
    obtain ⟨i,j⟩ := e
    rw [List.length_cons] at f
    exact ⟨(f _ (by omega) (by omega)).trans v.1,(f _ (by omega) (by omega)).trans v.2.1,
      ih v.2.2 (fun _ _ _ => f _ (by omega) (by omega))⟩

variable [Field F] [DecidableEq F] {s : Store F}

set_option maxHeartbeats 1300000 in
theorem run (im : Image t s N w D p (PeelSolve.limit p xs.length) x y b)
    (output : PeelSolve.Result p xs b) (low : key D N+2≤p) (slots : 5*xs.length+1≤2*N) :
    ∃ v, Runs (cmd t) y v (fee N) ∧ Output t s N w D p xs x v := by
  obtain ⟨z,g,k,atK⟩ := StencilPivotFetch.find im.live
  obtain ⟨buf,frame⟩ := StencilShearOne.low im.live k
  have hdr := ceiling t
  have l := bounds im.live
  have sz := im.upper
  unfold PeelSolve.limit at sz
  have zhi (i : Nat) (hi : 27≤i) := k.fixed i (Or.inr (Or.inr hi))
  have up : z.ix (header t+1)=y.ix (header t+1) := zhi _ (by omega)
  have first : z.ix 28=p+3*xs.length :=
    (zhi _ (by decide)).trans ((im.reg 6 (by decide)).trans output.start)
  have last : z.ix 29=p+5*xs.length :=
    (zhi _ (by decide)).trans ((im.reg 7 (by decide)).trans output.stop)
  let v := after z save
  have fixed (i : Nat) (a : i≠10) (b : i≠key D N) (c : i≠key D N+1) :
      v.ix i=z.ix i := by
    simp [v,save,after,act,setI,put,atK,a,b,c,show 10≠key D N by omega]
  have vb : StencilRelink.Buffer t s N w D v :=
    keep buf (fun _ _ => fixed _ (by omega) (by omega) (by omega)) (fun _ _ => rfl)
  have start : v.ix (key D N)=p+3*xs.length := by
    simp [v,save,after,act,setI,put,atK,first,show 10≠key D N by omega,show key D N≠10 by omega]
  have stop : v.ix (key D N+1)=p+5*xs.length := by
    simp [v,save,after,act,setI,put,atK,last,show 10≠key D N by omega,show 29≠key D N by omega]
  have old : y.ix (header t+1)=x.ix (header t+1) := im.fixed _ (by omega) (.inl (by omega))
  have new : v.ix (header t+1)=y.ix (header t+1) :=
    (fixed _ (by omega) (by omega) (by omega)).trans up
  have data (i : Nat) (lo : p≤i) (hi : i≤p+5*xs.length) : v.ix i=b.a i := by
    rw [fixed _ (by omega) (by omega) (by omega),zhi _ (by omega)]
    exact im.data _ lo (by unfold PeelSolve.limit;omega)
  have words := readback output.data (y:=v) (fun _ _ _ => data _ (by omega) (by omega))
  refine ⟨v,(g.seq (straight z save)).mono ?_,vb,⟨by omega,by omega,by omega,by rw [start];exact words⟩,
    start,⟨low,by omega,stop,(data _ (by omega) (by omega)).trans output.link,words⟩,
    ⟨by omega,?_,?_⟩⟩
  · change 1+(N*(10+3)+2)+3≤13*N+30
    omega
  · intro i hl _ ht
    rw [fixed _ (by omega) (by omega) (by omega),zhi _ (by omega)]
    exact im.fixed _ (by omega) (by unfold PeelSolve.limit;omega)
  intro i hl ht
  have vmem : v.mem i=z.mem i := rfl
  rw [vmem,frame.keep _ hl (by omega)]
  exact im.field _ (Nat.le_trans (StencilBufferIO.floor t) hl)

#print axioms readback
#print axioms run
end PeelSeal
