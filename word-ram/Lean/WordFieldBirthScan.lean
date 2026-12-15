import WordFieldBirthProvider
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



namespace Bias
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

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

open Centers (Assembled addressPair)
variable {base N start : Nat} {tag ctr : Nat→Nat} {buf:Nat→Nat→Int}
  {rd:Ready sc u old}

open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono.Tint (Reads load)
open Low32.Chrono.Tint.Photo (Archive shows)
open WordWide (lit)
open Raw.Affine (boss oldTip)
variable {ρ:Env b} {e e₁ e₂:Expr} {val:Int} {slot page:Nat}

open Low32.Chrono (tracks)
open Low32.Chrono.Tint (Model number)
open PortBill renaming physical → capacityN
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Reentry (ReadyFile)
open Seeds (Kept)
variable {limit price:Nat}

open Seeds (test stepped branch jump)


def eligible:=Expr.test (.load .gram (lit 8) (lit 0) (.reg .old)) .zero
    (.test (.load .gram (lit 8) (lit 15) (.reg .old)) .zero
      (.test (see 15 (.reg .old)) (.reg .labels) .zero))

def frontAt (pc:Nat):List Code:=
  [.lit .old 0,.capture .ti (.reg 19),.branch test .zero (pc+100),
   .compute false .tj eligible,.compute false .old (.add (.reg .old) (.reg .labels)),
   .branch (.reg .tj) .zero (pc+1),.branch waiting .zero (pc+49),
   .compute false .outer aIdle,.compute false .inner bIdle,.compute false .seen origin]
def middle (pc:Nat):List Code:=
  jump pc ++ [.compute false .outer aBusy,.compute false .inner bBusy,
    .compute false .seen cBusy,.compute false .terms origin]
def block (pc:Nat):=frontAt pc ++ issue ++ middle pc ++ emit ++ jump pc

theorem slots (pc:Nat):(block pc).length=100:=rfl

def pending (old a:Sheet F P) (i n:Nat):=
  (List.range' i n).filter fun j=>j∈Raw.birth old a

theorem next (old a:Sheet F P) (i n:Nat):
    pending old a i (n+1)=if i∈Raw.birth old a then i::pending old a (i+1) n else
      pending old a (i+1) n:=by
  simp only [pending,List.range'_succ,List.filter_cons,decide_eq_true_eq]

theorem count (old:Sheet F P) (en:Enabled T sc u a):
    (pending old a 0 (capacityN u.n)).length=(Raw.birth old a).length:=by
  have st:=en.reached.authorized.1
  have p (i:Nat):i∈pending old a 0 (capacityN u.n) ↔ i∈Raw.birth old a:=by
    unfold pending
    rw [←List.range_eq_range',List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun m=>m.2,fun m=>⟨(Packed.high en.legal en.reached).2 _
      (List.mem_filter.mp (List.mem_filter.mp m).1).1,m⟩⟩
  apply Nat.le_antisymm
  · have e:(pending old a 0 (capacityN u.n)).Nodup:=by
      rw [pending,←List.range_eq_range'];exact List.nodup_range.filter _
    exact ParityForecast.distinct_cost e (fun _ m=>(p _).mp m)
  have e:(Raw.birth old a).Nodup:=(st.state.mounted.st.armed.ready.live.sparse.1.filter _).filter _
  exact ParityForecast.distinct_cost e (fun _ m=>(p _).mpr m)

theorem member (rd:Ready sc u old) (ok:Ready sc u a):
    i∈Raw.birth old a ↔ role a i=.plus ∧ role old i≠.plus:=by
  simp only [Raw.birth,List.mem_filter,decide_eq_true_eq,Raw.membership rd,Raw.membership ok,role]

theorem oldLive (tr:Debit rd G a E bill) (pos:role a i=.plus):i∈axes old:=by
  by_cases prior:role old i=.plus
  · exact rd.state.mounted.st.armed.ready.live.live prior
  rcases Raw.Birth.exposed tr pos prior with g|g <;>exact g.1

theorem active (feed:Feed H sc u old a V M dec m) (tr:Debit rd G a E bill)
    (c:Const ρ) (ix:atReg ρ .old i) (lt:i<capacityN u.n):
    ∃q,Eval H.main ρ eligible (bit (decide (i∈Raw.birth old a))) q ∧ q≤180:=by
  have e:=Eval.load (a:=.gram) (c.literal (h:=H.main) (8:Nat) (by decide))
    (c.literal (0:Nat) (by decide)) (var_read ix)
  rw [(feed.roleTag _ lt).1,number] at e
  by_cases ma:i∈axes a
  · rw [ite_eq_left ma] at e
    have w:=Eval.load (a:=.gram) (c.literal (h:=H.main) (8:Nat) (by decide))
      (c.literal (15:Nat) (by decide)) (var_read ix)
    rw [(feed.roleTag _ lt).2 ma] at w
    by_cases pos:role a i=.plus
    · rw [decide_eq_true pos] at w
      have t:=Eval.load (a:=.gram) (c.literal (h:=H.main) (28:Nat) (by decide))
        (c.literal (15:Nat) (by decide)) (var_read ix)
      rw [feed.oldTag.plus _ (oldLive tr pos)] at t
      by_cases before:role old i=.plus
      · rw [decide_eq_true before] at t
        rw [decide_eq_false (fun m=>(member rd tr.after |>.mp m).2 before)]
        exact ⟨_,.no e (by omega) (.no w (by decide) (.no t (by decide) .zero)),by decide⟩
      rw [decide_eq_false before] at t
      rw [decide_eq_true ((member rd tr.after).mpr ⟨pos,before⟩)]
      exact ⟨_,.no e (by omega) (.no w (by decide) (.yes t (var_read c.one))),by decide⟩
    rw [decide_eq_false pos] at w
    rw [decide_eq_false (fun m=>pos ((member rd tr.after).mp m).1)]
    exact ⟨_,.no e (by omega) (.yes w .zero),by decide⟩
  rw [ite_eq_right ma] at e
  rw [decide_eq_false (fun m:i∈Raw.birth old a=>ma (List.mem_filter.mp (List.mem_filter.mp m).1).1)]
  exact ⟨_,.yes e .zero,by decide⟩

#print axioms active
end Rise
end Account
end Bias
end WordRAM.Native
