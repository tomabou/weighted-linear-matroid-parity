import WordFieldDimension
import WordFieldPublish
/-! Reload both permanent dimensions. Slots 6 and 7 are the only
transient arguments: a begin and end pointer to real labels. -/
namespace WordRAM.FieldCPU.Seal
open Lean.Grind StencilCode
open RollCode (Tape setI)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilPort (header)
open StencilStartup (directory)

set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {X Y Z : Tape F} {d p n k m N i j D a : Nat} {T : TensorBlocks.Table}
  {u : ParityCode.Input F P}

variable {xs : List Nat} {s : ForestLine.Executable.Frontline F P}
  {b t : Nat} {name : Nat→Nat}

def prime (d : Nat) : List Atom :=
  [.set 10 (d+8),.set 5 (d+8),.set 2 0,.set 3 0]
def load : List Atom := [.get 11 10,.inc 10,.get 12 10]
def restore (T : TensorBlocks.Table) :=
  let h:=header T
  block (prime h) ;;ₜ .part (RollTally.tally 10 h 66) ;;ₜ
    .part (RollTally.tally 5 h 17) ;;ₜ block load ;;ₜ
    .part (RollTally.tally 3 12 2) ;;ₜ .part (RollTally.tally 5 12 2)

structure ListAt (X : Tape F) (xs : List Nat) : Prop where
  beginAt : 13≤X.ix 6
  endAt : X.ix 7=X.ix 6+xs.length
  list : Terminal.cells X.ix (X.ix 6) xs

theorem restoreRun (legal : u.Legal) (seed : X.ix (header T)=physical u.n)
    (archive : kept (directory T u.n) (physical u.n) u X) (arg : ListAt X xs) :
    ∃ Y, Runs (restore T) X Y (fee u.n) ∧
      (∀j,13≤j → Y.ix j=X.ix j) ∧ Terminal.Loaded u (directory T u.n) (physical u.n) Y xs := by
  let h:=header T
  let N:=physical u.n
  let D:=directory T u.n
  have hi : 22≤h:=by unfold h header;omega
  have pos : 22≤D := by change 22≤h+8+3*N;omega
  have high : 22≤slot D N:=by unfold slot;omega
  let M:=after X (prime h)
  have mh : M.ix h=N := by
    apply Eq.trans _ seed
    change M.ix h=X.ix h
    simp only [M,prime,after,act,setI,ParityMachine.put];grind only
  obtain ⟨A,ra,a⟩:=tally mh 10 66 (by decide) (by omega) (by omega)
  have ah : A.ix h=N:=(a.fixed _ (by omega) (by omega)).trans mh
  obtain ⟨B,rb,b⟩:=tally ah 5 17 (by decide) (by omega) (by omega)
  have loc : B.ix 10=slot D N := by
    rw [b.fixed _ (by decide) (by decide),a.acc]
    change h+8+N*66=h+8+3*N+63*N;omega
  have panel : B.ix 5=D+14*N:=by
    rw [b.acc,a.fixed _ (by decide) (by decide)]
    change h+8+N*17=h+8+3*N+14*N;omega
  have frame (j : Nat) (lo : 13≤j) : B.ix j=X.ix j:=by
    rw [b.fixed _ (by omega) (by omega),a.fixed _ (by omega) (by omega)]
    simp only [M,prime,after,act,setI,ParityMachine.put];grind only
  let C:=after B load
  have cnt : C.ix 12=count u:=by
    have l:=(frame (slot D N+1) (by omega)).trans archive.2
    simp only [C,load,after,act,setI,ParityMachine.put];grind only
  have G : C.ix 11=u.g:=by
    change B.ix (B.ix 10)=_
    rw [loc,frame _ (by omega)];exact archive.1
  obtain ⟨L,rl,l⟩:=tally cnt 3 2 (by decide) (by decide) (by decide)
  obtain ⟨Y,ry,y⟩:=tally ((l.fixed 12 (by decide) (by decide)).trans cnt)
    5 2 (by decide) (by decide) (by decide)
  have fixed (j : Nat) (off : j≠3 ∧ j≠4 ∧ j≠5) : Y.ix j=C.ix j:=by
    rw [y.fixed _ (by omega) (by omega),l.fixed _ (by omega) (by omega)]
  have old (j : Nat) (off : j=6 ∨ j=7 ∨ 13≤j) : Y.ix j=X.ix j := by
    rw [fixed _ (by omega)]
    have bc : C.ix j=B.ix j:=by simp only [C,load,after,act,setI,ParityMachine.put];grind only
    rw [bc,b.fixed _ (by omega) (by omega),a.fixed _ (by omega) (by omega)]
    simp only [M,prime,after,act,setI,ParityMachine.put];grind only
  have fix (j : Nat) (lo : 13≤j) := old j (by omega)
  refine ⟨Y,((straight X (prime h)).seq (ra.seq (rb.seq ((straight B load).seq
    (rl.seq ry))))).mono ?_,fix,?_,?_,y.cursor,?_,?_,?_,?_,?_⟩
  · have size:=legal.2.1
    change 4+(N*(66+3)+2+(N*(17+3)+2+(3+(count u*(2+3)+2+(count u*(2+3)+2)))))≤90*N+30
    unfold N physical count ParityCode.Input.n
    unfold ParityCode.Input.n at size;omega
  · rw [fixed _ (by decide)]
    change B.ix 2=0
    rw [b.fixed _ (by decide) (by decide),a.fixed _ (by decide) (by decide)];rfl
  · rw [y.fixed _ (by decide) (by decide),l.acc]
    change B.ix 3+count u*2=_
    rw [b.fixed _ (by decide) (by decide),a.fixed _ (by decide) (by decide)]
    change 0+count u*2=_
    omega
  · rw [y.acc,l.fixed _ (by decide) (by decide)]
    change B.ix 5+count u*2=D+14*N+2*count u
    rw [panel];omega
  · rw [old _ (by omega)];have:=arg.beginAt;omega
  · rw [old _ (by omega),old _ (by omega)];exact arg.endAt
  · rw [fixed _ (by decide)];exact G
  rw [old _ (by omega)]
  have lift {ix iy : Nat→Nat} {a : Nat} {L : List Nat}
      (h : Terminal.cells ix a L) (lo : 13≤a) (eq : ∀ j,13≤j → iy j=ix j) :
      Terminal.cells iy a L:=by
    induction L generalizing a with
    | nil=>trivial
    | cons i L ih=>exact ⟨(eq _ lo).trans h.1,ih h.2 (by omega)⟩
  exact lift arg.list arg.beginAt fix

#print axioms restoreRun
end WordRAM.FieldCPU.Seal
