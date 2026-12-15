import WordFieldDebtStep
namespace WordRAM.FieldCPU.Debt
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

def prime (h : Nat) : List Atom :=
  [.mov 15 4,.set 10 (h+8),.set 11 (h+8),.set 7 0,.set 8 0,.set 13 0,.set 14 0]
def fetch : List Atom := [.get 12 11,.inc 11,.get 11 11]
def endArgs : List Atom := [.mov 4 15,.set 15 2]
def start (T : TensorBlocks.Table) :=
  let h:=header T
  block (prime h) ;;ₜ .part (RollTally.tally 10 h 17) ;;ₜ .part (RollTally.tally 11 h 66) ;;ₜ
    block fetch ;;ₜ .part (RollTally.tally 7 12 2) ;;ₜ .part (RollTally.tally 8 11 3) ;;ₜ
    block endArgs

def before (u : Input F P) := 89*physical u.n + 5*u.g + 6*count u + 20

theorem beginAt (B : List Nat) (dim : X.ix (header T)=physical u.n)
    (archive : Seal.kept (directory T u.n) (physical u.n) u X) :
    ∃Y, Runs (start T) X Y (before u) ∧
      Point X Y 0 (directory T u.n+14*physical u.n) B u := by
  let h:=header T
  let N:=physical u.n
  let D:=directory T u.n
  have hi : 22≤h:=by unfold h header;omega
  have large : 22≤Seal.slot D N:=by change 22≤h+8+3*N+63*N;omega
  let A:=after X (prime h)
  have ah : A.ix h=N:=by
    have f : A.ix h=X.ix h:=by simp only [A,prime,after,act,setI,ParityMachine.put];grind only
    exact f.trans dim
  obtain ⟨G,rg,g⟩:=Seal.tally ah 10 17 (by decide) (by omega) (by omega)
  obtain ⟨L,rl,l⟩:=Seal.tally ((g.fixed h (by omega) (by omega)).trans ah)
    11 66 (by decide) (by omega) (by omega)
  have loc : L.ix 11=Seal.slot D N := by
    rw [l.acc,g.fixed _ (by decide) (by decide)]
    change h+8+N*66=h+8+3*N+63*N;omega
  have panel : L.ix 10=D+14*N:=by
    rw [l.fixed _ (by decide) (by decide),g.acc]
    change h+8+N*17=h+8+3*N+14*N;omega
  have old (j : Nat) (a : j≠4) (b : j≠10) (c : j≠11) : L.ix j=A.ix j:=
    (l.fixed _ a c).trans (g.fixed _ a b)
  have high (j : Nat) (p : 22≤j) : L.ix j=X.ix j:=by
    rw [old _ (by omega) (by omega) (by omega)]
    simp only [A,prime,after,act,setI,ParityMachine.put];grind only
  let C:=after L fetch
  have cnt : C.ix 11=count u:=by
    have p : L.ix (Seal.slot D N+1)=count u:=(high _ (by omega)).trans archive.2
    simp only [C,fetch,after,act,setI,ParityMachine.put];grind only
  have gy : C.ix 12=u.g:=by
    change L.ix (L.ix 11)=_
    rw [loc,high _ large];exact archive.1
  obtain ⟨P,rp,p⟩:=Seal.tally gy 7 2 (by decide) (by decide) (by decide)
  obtain ⟨Q,rq,q⟩:=Seal.tally ((p.fixed 11 (by decide) (by decide)).trans cnt)
    8 3 (by decide) (by decide) (by decide)
  let Y:=after Q endArgs
  have same (i : Nat) (a : i≠4) (b : i≠7) (c : i≠8) (d : i≠11) (e : i≠12) :
      Q.ix i=L.ix i:=by
    rw [q.fixed i a c,p.fixed i a b]
    simp [C,fetch,after,act,setI,ParityMachine.put,d,e]
  have reg (i : Nat) (a : i≠4) (b : i≠7) (c : i≠8) (d : i≠11) (e : i≠12) (f : i≠15) :
      Y.ix i=L.ix i:=by
    simp [Y,endArgs,after,act,setI,ParityMachine.put,a,f,same i a b c d e]
  refine ⟨Y,((straight X (prime h)).seq (rg.seq (rl.seq ((straight L fetch).seq
    (rp.seq (rq.seq (straight Q endArgs))))))).mono ?_,⟨⟨?_,?_⟩,?_,?_,?_,?_,rfl,?_⟩⟩
  · change 7+(N*(17+3)+2+(N*(66+3)+2+(3+(u.g*(2+3)+2+(count u*(3+3)+2+2)))))≤_
    unfold before N;omega
  · change Q.mem=X.mem
    rw [q.mem,p.mem,show C.mem=L.mem from rfl,l.mem,g.mem];rfl
  · intro j clean'
    unfold clean at clean'
    by_cases eq : j=4
    · subst j
      change Q.ix 15=_
      rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide),
        old _ (by decide) (by decide) (by decide)]
      rfl
    rw [reg j eq (by omega) (by omega) (by omega) (by omega) (by omega),
      old _ eq (by omega) (by omega)]
    simp only [A,prime,after,act,setI,ParityMachine.put];grind only
  · change Q.ix 7=_
    rw [q.fixed _ (by decide) (by decide),p.acc]
    change L.ix 7+u.g*2=_
    rw [old _ (by decide) (by decide) (by decide)]
    change 0+u.g*2=_;omega
  · change Q.ix 8=_
    rw [q.acc,p.fixed _ (by decide) (by decide)]
    change L.ix 8+count u*3=_
    rw [old _ (by decide) (by decide) (by decide)]
    change 0+count u*3=_;omega
  · rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact panel
  all_goals
    rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      old _ (by decide) (by decide) (by decide)];rfl

#print axioms beginAt
end WordRAM.FieldCPU.Debt
