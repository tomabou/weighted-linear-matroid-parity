import WordHighHinge


namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias.Pay
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}


def source (a:Sheet F P) (i:Nat):= if raw a.line i=.plus then i else parent a.line i

def freshSource (a y:Sheet F P) (i:Nat):=
  if i∈axes a then source a i else parent y.line i

def reverse (a:Sheet F P) (i:Nat):= decide (i∈axes a ∧ raw a.line i=.minus)

def pay (neg:Bool) (X:ParityPrice.Lex P) := if neg then -X else X

theorem settled (en:Enabled T sc u a) (live:i∈axes a) (act:raw a.line i≠.idle):
    role a (source a i)=.plus ∧
    a.book.p i=pay (reverse a i) (Raw.offset a (source a i)+WordClockMin.o a) := by
  have rd:=en.reached.authorized.1
  have rest:=WordRelative.Signed.reached en.big en.even en.legal en.reached
  obtain ⟨send,row⟩:=rawSource rd.state.toRoundInvariant rest live act
  refine ⟨send,?_⟩
  unfold Raw.offset WordClockMin.o pay reverse source
  cases eq:raw a.line i <;>simp [eq,live] at row ⊢ <;>grind only

theorem assigned (en:Enabled T sc u a) (tr:Debit ok G post' E bill)
    (mi:i∈axes post') (idle:raw post'.line i=.idle)
    (birth:i∈Raw.changed a post'):
    role a (freshSource a post' i)=.plus ∧
    post'.book.p i=pay (reverse a i) (Raw.offset a (freshSource a post' i)+WordClockMin.o post'):=by
  obtain ⟨pay',active⟩:=formula tr mi
  have eq:Low32.Salary.saved post' i=post'.book.p i:=by rw [Low32.Salary.saved,cent,idle];rfl
  rw [eq,amount,idle] at pay'
  unfold WordSize.now at pay'
  by_cases old:i∈axes a
  · have act:raw a.line i≠.idle:=by
      have t:(i∉axes a ∨ raw post'.line i≠raw a.line i):=
        _root_.of_decide_eq_true (List.mem_filter.mp birth).2
      grind
    obtain ⟨send,row⟩:=settled en old act
    rw [ite_eq_left old,Low32.Salary.saved,cent,row] at pay'
    unfold freshSource
    rw [ite_eq_left old]
    refine ⟨send,?_⟩
    unfold pay reverse WordClockMin.o at *
    cases q:raw a.line i <;>simp only [q,old,true_and,decide_true,decide_false,
      Bool.false_eq_true,reduceCtorEq,ite_true,ite_false,ParityGuard.move] at pay' ⊢ <;>
      grind only
  rw [ite_eq_right old] at pay'
  refine ⟨by rw [freshSource,ite_eq_right old];exact (Raw.membership ok).mp (active old),?_⟩
  simpa [freshSource,old,pay,reverse,ParityGuard.move,WordClockMin.o] using pay'

theorem retained (tr:Debit ok G post' E bill)
    (mi:i∈axes post') (idle:raw post'.line i=.idle)
    (prior:i∉Raw.changed a post'):
    i∈axes a ∧ raw a.line i=.idle ∧ post'.book.p i=a.book.p i:=by
  obtain ⟨live,eq⟩:=Low32.Salary.preserved tr mi prior
  have old:raw a.line i=.idle:=by
    by_contra ne
    exact prior (List.mem_filter.mpr ⟨mi,decide_eq_true (.inr (by grind))⟩)
  rw [Low32.Salary.saved,Low32.Salary.saved,cent,cent,old,idle] at eq
  exact ⟨live,old,eq⟩

#print axioms assigned
#print axioms retained
end Bias.Pay
end WordRAM.Native
