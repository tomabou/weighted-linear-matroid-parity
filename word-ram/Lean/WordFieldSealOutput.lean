import WordFieldRestore
import WordFieldSealRun
/-! The full output suffix, starting with only a pair of argument
pointers and the current-index readout. No recurrence of the augmenting
paths, no field reconstruction, and no debit against unused credits. -/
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

open Native.Pane (Directory)
open WordRelative.Source (boot Good seed)
open ParityCode (Scalars Ctrl)
open Ordinary (Codec)
open Native (Code File)
open StencilRelink (Buffer)
open RollCode (pack)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f ret : Nat} {sc : Scalars P} {z : Ctrl F P} {s : ForestLine.Executable.Frontline F P}
  {front back : List Code} {K : FiveStore.Store F} {w : Nat}


open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
variable {t : Nat} {x : Sheet F P} {xs : List Nat} {name : Nat→Nat} {A : PortLedger.Record}

theorem directoryOn (v : Directory b n D N X s name)
    (eq : ∀j,13≤j → Y.ix j=X.ix j) : Directory b n D N Y s name := by
  have lo:=v.lo
  refine ⟨v.lo,v.hi,v.cap,?_,?_,?_,?_⟩
  · intro i m
    have a:=v.hdr i m
    refine ⟨a.base,a.endAt,a.cap,?_,?_,?_,a.limit⟩
    all_goals
      rw [eq _ (by unfold Native.Pane.address;omega)]
      first | exact a.block | exact a.row | exact a.label
  · intro i hi m
    rw [eq _ (by unfold Native.Pane.address;omega)]
    exact v.absent _ hi m
  · intro i m
    rw [eq _ (by unfold Native.Pane.key;omega)]
    exact v.ptr _ m
  intro j i m
  rw [eq _ (by unfold Native.Pane.order;omega)]
  exact v.list _ _ m

def dest (T : TensorBlocks.Table) (p : Nat) := p+size (restore T)+1
def prefixAt (T : TensorBlocks.Table) (front : List Code) :=
   front++place (restore T) front.length (dest T front.length)
def program (T : TensorBlocks.Table) (front back : List Code) :=
   link front (restore T) (dest T front.length) (Terminal.emit (dest T front.length)++back)

theorem prefixLen (T : TensorBlocks.Table) (front : List Code) :
    (prefixAt T front).length=dest T front.length := by
  simp [prefixAt,dest,place,StencilCode.length,Nat.add_assoc]

theorem programEq (T : TensorBlocks.Table) (front back : List Code) :
    program T front back=
      prefixAt T front++Terminal.emit (prefixAt T front).length++back := by
  rw [prefixLen]
  simp only [program,prefixAt,link,List.append_assoc]

def total (n : Nat) := fee n+1+Terminal.fee n

theorem harvest (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (legal : u.Legal) (a : PortChart.Exit.RoundState.Rotor.Ready sc u x)
    (track : Tracked u x A) (c : Contact x)
    (table : Directory b n (directory T u.n) (physical u.n) X x.line name)
    (buf : Buffer T K (physical u.n) w (directory T u.n) X)
    (archive : kept (directory T u.n) (physical u.n) u X)
    (perm : xs.Perm (reals sc u x.harvest)) (arg : ListAt X xs)
    (empty : z.result=[])
    (pre : Start (program T front back) u (pack z X front.length) t)
    (space : Small b (t+total u.n)) :
    ∃ out j, Native.Run C (env C u weights) (program T front back)
      (state C H (pack z X front.length)) (.finish out) j ∧
      Native.reveal out=x.harvest.result sc u ∧ j≤total u.n := by
  obtain ⟨Y,g,v,input⟩:=restoreRun legal buf.live.dim archive arg
  obtain ⟨j,sm,p,r⟩:=FieldCPU.run sc C H weights front
    (Terminal.emit (dest T front.length)++back) (dest T front.length) g pre
    (space.down (by unfold total;omega))
  have pos : front.length+size (restore T)≤t+j:=p.moves.1
  have eq:=programEq T front back
  have start : Start (prefixAt T front++Terminal.emit (prefixAt T front).length++back)
      u (pack z Y (prefixAt T front).length) (t+j+1) := by
    rw [←eq,prefixLen]
    exact ⟨⟨Nat.succ_le_succ pos,fun i=>Nat.le_succ_of_le (p.moves.2 i)⟩,
      Nat.le_succ_of_le p.prog,Nat.le_succ_of_le p.rows,Nat.le_succ_of_le p.pairs,
      Nat.le_succ_of_le p.columns⟩
  obtain ⟨out,i,run,res,low⟩:=Terminal.publish C H weights legal a track c (directoryOn table v)
    perm input empty start (space.down (by unfold total;omega))
  rw [←eq,prefixLen] at run
  exact ⟨out,_,r.append run,res,by unfold total;omega⟩

theorem fee_le (legal : u.Legal) : total u.n ≤ 5880*(u.n*u.n) := by
  have l:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n l
  unfold total Terminal.fee fee physical
  omega

#print axioms harvest
#print axioms fee_le
end WordRAM.FieldCPU.Seal
