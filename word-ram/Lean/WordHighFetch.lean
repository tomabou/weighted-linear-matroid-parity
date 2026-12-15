import WordHighSelect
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



open Low32 (Const)
open Low32.Chrono (tracks)
open Low32.Chrono.Tint (number Reads load)
open Low32.Chrono.Relay (Live)
open Low32.Chrono.Tint.Photo (Archive shows)
open Low32.Ingest (bit dir)
open Account.Rise (see cursor seeRead prior readSame shown)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open Low32.Chrono.Tint (iteE andE notE)
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Photo (Taken)
open Raw.Affine (boss)
open Account.Rise (waiting same)
variable {final:Bool} {old now:Sheet F P}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open Low32.Chrono.Tint.Station (access)
open Low32.Chrono.Double (read)

inductive Case (sc:Scalars P) (u:Input F P) : Bool → Sheet F P → Sheet F P → Prop where
  | close (a:Sheet F P):Case sc u true a a
  | next {a:Sheet F P} {ok:Ready sc u a} {now D E bill} (tr:Debit ok D now E bill):
    Case sc u false a now

theorem Case.payable (tr:Case sc u final old now) (en:Enabled T sc u old)
    (j:jobs final old now i=true):
    i∈axes now ∧ role old (freshSource old now i)=.plus ∧
    now.book.p i=pay (reverse old i) (Raw.offset old (freshSource old now i)+WordClockMin.o now) ∧
    (i∈axes old→ raw old.line i≠.idle) ∧ (i∉axes old→leads now i):=by
  cases tr with
  | close a=>
    obtain ⟨mi,act⟩:=(terminal _ _ _).mp j
    rw [freshSource,ite_eq_left mi]
    exact ⟨mi,(settled en mi act).1,(settled en mi act).2,fun _=>act,fun n=>False.elim (n mi)⟩
  | next tr=>
    obtain ⟨ch,sl⟩:=(normal _ _ _).mp j
    have mi:=(List.mem_filter.mp ch).1
    have r:=assigned en tr mi sl ch
    have prior:(i∉axes old ∨ raw now.line i≠raw old.line i):=
      _root_.of_decide_eq_true (List.mem_filter.mp ch).2
    exact ⟨mi,r.1,r.2,by grind,fun n=>newLead tr mi n⟩

def takePlus:=see 15 cursor
def borrowPrev:=Expr.add (see 4 cursor) (.reg .labels)
def borrowNext:=Expr.add (read 4 (read 0 cursor)) (.reg .labels)
def transfer:=Expr.test rec0 borrowNext (.test takePlus borrowPrev (.reg .old))
def mutateSign:=Expr.test rec0 (.reg .labels) (.test takePlus (.reg .scale) (.reg .labels))

theorem fetch (cn:Const ρ) (idx:atReg ρ .old (i+1:Nat))
    (book:Taken H.main old N) (map:tracks H.main 0 N (number now.line.desk))
    (live:Live H.main N now.line.desk.s) (lim:i<N)
    (tr:Case sc u final old now) (en:Enabled T sc u old) (j:jobs final old now i=true)
    (room:Small b N) (bound:∀i∈axes old,i<N):
    Reads H.main ρ transfer (freshSource old now i+1:Nat) ∧
    Reads H.main ρ mutateSign (Centers.sign (reverse old i)):=by
  obtain ⟨mi,pl,_,act,ld⟩:=tr.payable en j
  have sz:Small b (freshSource old now i+1):=room.down (bound _ (en.reached.authorized.1.state.mounted.st.armed.ready.live.live pl))
  have is:=seeRead (H:=H) cn (slot:=3) (by decide) (prior cn (.reg idx))
  rw [book.present i lim] at is
  unfold freshSource at sz ⊢
  by_cases m₀:i∈axes old
  · have y:=seeRead (H:=H) cn (slot:=15) (by decide) (prior cn (.reg idx))
    rw [book.plus _ m₀] at y
    rw [ite_eq_left m₀] at is sz ⊢
    have cases₁:=act m₀
    have eq:raw old.line i=old.line.desk.s.g.role i:=by
      unfold raw at cases₁ ⊢
      cases own:old.line.mark (old.line.desk.s.g.block i) with
      | none=>rfl
      | some d=>
        rw [own] at cases₁
        by_cases eq:i=d
        · subst d;simp
        simp [eq] at cases₁
    refine ⟨is.no (by decide) ?_,is.no (by decide) ?_⟩
    · unfold source at sz ⊢
      rw [←eq] at y
      by_cases plus:raw old.line i=.plus
      · simp only [plus,decide_true,bit,ite_true] at y ⊢
        exact y.no (by decide) (.reg idx)
      have minus:raw old.line i=.minus:=by cases e:raw old.line i <;>grind
      rw [ite_eq_right plus] at sz ⊢
      simp [minus,bit] at y
      apply y.yes
      have r:=seeRead (H:=H) cn (slot:=4) (by decide) (prior cn (.reg idx))
      rw [priorParent book.toArchive m₀ (oldLead en m₀ minus)] at r
      rw [Int.natCast_add]
      exact r.added (.reg cn.one) sz
    rw [←eq] at y
    cases e:raw old.line i with
    | plus=>simp [e,bit,reverse,m₀,Centers.sign] at y ⊢;exact y.no (by decide) (.reg cn.one)
    | minus=>simp [e,bit,reverse,m₀,Centers.sign] at y ⊢;exact y.yes (.reg cn.neg)
    | idle=>contradiction
  rw [ite_eq_right m₀] at is sz ⊢
  refine ⟨is.yes ?_,is.yes (by simpa [reverse,m₀,Centers.sign] using (Reads.reg (h:=H.main) cn.one))⟩
  have a:=access cn (j:=0) (by decide) (prior (H:=H) cn (.reg idx))
  rw [map _ lim,number,ite_eq_left mi] at a
  have r:=access cn (j:=4) (by decide) a
  rw [liveParent live (ld m₀)] at r
  rw [Int.natCast_add]
  exact r.added (.reg cn.one) sz

#print axioms fetch
end Bias.Pay
end WordRAM.Native
