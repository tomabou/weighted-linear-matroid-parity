import WordGaugeFull
namespace WordRAM.Native.Low32.Flat.Balanced
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open PortController (grand)
open Reopen.Gauge.Word (Shadow Low Fine WordOf center target Bank)
variable {x : Sheet F P} {old h y : Mem b} {p q : Lex P} {α β : Nat→Int}
  {ρ : Env b} {k l m : Nat} {s : Int}

def Lines (sc : Scalars P) (x : Sheet F P) (h : Mem b) (n r : Nat) :=
  ∀i∈axes x,∃p:Nat,p<r+steps x.book (axes x) ∧ get h .gram 1 (dir i) 0=p ∧
    Full sc h n p (H x.book i)

theorem process (ok : Ready sc u x) (ex : Extend old x.book (axes x) r)
    (reg : Registers ρ n r (count x)) (pre : InputAt sc n x old dir r 0)
    (t : Nat) (le : t≤x.book.cs.length) :
    ∃ h,Fast old h ρ n r (steps x.book (axes x)+2*t) ∧ Lines sc x h n r ∧
      ∀j<t,Full sc h n (r+steps x.book (axes x)+2*j+1) (goal x.book (key x.book j)) := by
  induction t with
  | zero=>
    obtain ⟨_,run,pr⟩:=stage ok ex.toTape reg pre _ (Nat.le_refl _)
    obtain ⟨_,l,_,all⟩:=leavesFull ex.toTape reg pre run pr _ (Nat.le_refl _)
    refine ⟨_,l,?_,by simp⟩
    intro i mi
    have hi:=List.idxOf_lt_length_iff.mpr mi
    have p:=all _ hi
    have z:=ex.rev _ hi
    rw [atAxis,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_idxOf hi] at p z
    exact ⟨_,by unfold addr steps;omega,(l.tape _ _).trans z,p⟩
  | succ t ih=>
    obtain ⟨h,f,lines,all⟩:=ih (by omega)
    have st:=ok.state.mounted.st
    have d:=Slice.docket st ok.state.mounted.stock.cab
    have mk:=key_mem le
    have live:=st.escrow.toNetwork.loc.scope _ mk _ (d.both mk).1
    obtain ⟨lo,atTip⟩:=pre.base _ live
    obtain ⟨v,vl,fromTip,has⟩:=lines _ live
    have again:=atTip.kept f.toFrame lo
    have double:=ex.dbl _ le
    rw [Nat.add_assoc] at double
    obtain ⟨g,fg,fr,dbl⟩:=Fast.next reg f (by unfold count;omega) double (by omega) (by omega) again again
    have aim:=ex.aim _ le
    rw [←f.tape,fromTip,Int.toNat_natCast,Nat.add_assoc r _ (2*t),Nat.add_assoc r _ 1] at aim
    obtain ⟨h',h'run,last,fin⟩:=nextPair reg fg (by unfold count;omega) aim (by omega) (by omega)
      (has.toHas.kept fr (by omega)) dbl
    rw [show 2*(t+1)=2*t+1+1 by omega,←Nat.add_assoc,←Nat.add_assoc]
    refine ⟨h',h'run,?_,?_⟩
    · intro i m
      obtain ⟨p,pl,d,e⟩:=lines i m
      exact ⟨p,pl,(last.tape _ _).trans ((fr.tape _ _).trans d),
        (e.shift fr (by omega)).shift last (by omega)⟩
    intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with past|rfl
    · exact ((all j past).shift fr (by omega)).shift last (by omega)
    rw [Nat.add_assoc r _ (2*j),Nat.add_assoc r _ 1]
    exact fin

theorem generate (ok : Ready sc u x) (ex : Extend old x.book (axes x) r)
    (reg : Registers ρ n r (count x)) (pre : InputAt sc n x old dir r 0) :
    ∃ h q,Exec old ρ batch h q ∧ Frame old h n r ∧ Extend h x.book (axes x) r ∧
      Exact sc h x n r ∧ q≤4+(12+14220*(n+1))*count x := by
  obtain ⟨h,run,lines,aim⟩:=process ok ex reg pre _ (Nat.le_refl _)
  obtain ⟨q,ev,cost⟩:=run.finish reg
  refine ⟨h,q,ev,run.toFrame,ex.kept run.toFrame,
    ⟨⟨?_,fun j hj=>(aim j hj).bounds⟩,?_,fun j hj=>(aim j hj).physical.1⟩,cost⟩
  · intro i mi
    obtain ⟨p,pl,eq,e⟩:=lines i mi
    exact ⟨p,pl,eq,e.bounds⟩
  intro i mi
  obtain ⟨p,_,eq,e⟩:=lines i mi
  rw [eq,Int.toNat_natCast]
  exact e.physical.1

#print axioms generate
end WordRAM.Native.Low32.Flat.Balanced
