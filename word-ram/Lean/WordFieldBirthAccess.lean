import WordFieldBirthRecalc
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


def setIdle (H:File b) (i j d:Nat):=(save (save (save H .outer i) .inner j) .seen d)

theorem openIdle (front tail:List Code) (pc:Small b (front.length+99))
    (cfg:Published H sender m) (ix:Reads H.main H.env aIdle i)
    (jx:Reads H.main H.env bIdle j)
    (dx:Reads H.main H.env origin d):
    let U:=setIdle H i j d
    ∃q,Run C I (front++block front.length++tail) (atPC σ H (front.length+7))
      (.step (atPC σ U (front.length+10))) q ∧ q≤5000 ∧
      Published U sender m ∧ Locations U i j d:=by
  let A:=save H .outer i
  let B:=save A .inner j
  let C₀:=save B .seen d
  obtain ⟨qi,ui,vi,wi⟩:=scanRead (C:=C) (I:=I) (σ:=σ) (D:=H) (dst:=.outer)
    (pc.down (show front.length+7≤_ by omega))
    (WordBootCell.embedded front (block front.length) tail 7 (by change 7<100;decide))
    ix (by decide) rfl rfl rfl rfl
  obtain ⟨qj,uj,vj,wj⟩:=scanRead (C:=C) (I:=I) (σ:=σ) (D:=A) (dst:=.inner)
    (pc.down (show front.length+8≤_ by omega))
    (WordBootCell.embedded front (block front.length) tail 8 (by change 8<100;decide))
    jx (by decide) rfl rfl rfl rfl
  obtain ⟨qd,ud,vd,wd⟩:=scanRead (C:=C) (I:=I) (σ:=σ) (D:=B) (dst:=.seen)
    (pc.down (show front.length+9≤_ by omega))
    (WordBootCell.embedded front (block front.length) tail 9 (by change 9<100;decide))
    dx (by decide) rfl rfl rfl rfl
  have l:(load aIdle+2)+(load bIdle+2)+(load origin+2)≤5000:=by decide
  exact ⟨_,.more ui (.more uj (.one ud)),by omega,
    ⟨⟨cfg.src,cfg.dst,cfg.blk,cfg.dig⟩,⟨cfg.fixed.one,cfg.fixed.neg,cfg.fixed.space⟩⟩,
    ⟨ownEnv H .outer wi,ownEnv A .inner wj,ownEnv B .seen wd⟩⟩
#print axioms openIdle

def setBusy (H:File b) (i j k d:Nat):=(save (save (save (save H .outer i) .inner j) .seen k) .terms d)

theorem openBusy (front tail:List Code) (pc:Small b (front.length+99))
    (cfg:Published H sender m) (ix:Reads H.main H.env aBusy i)
    (jx:Reads H.main H.env bBusy j)
    (kx:Reads H.main H.env cBusy k)
    (dx:Reads H.main H.env origin d):
    let U:=setBusy H i j k d
    ∃q,Run C I (front++block front.length++tail) (atPC σ H (front.length+49))
      (.step (atPC σ U (front.length+53))) q ∧ q≤5000 ∧
      Published U sender m ∧ Slots U i j k d:=by
  let A:=save H .outer i
  let B:=save A .inner j
  let C₀:=save B .seen k
  let D:=save C₀ .terms d
  obtain ⟨qi,ui,vi,wi⟩:=scanRead (C:=C) (I:=I) (σ:=σ) (D:=H) (dst:=.outer)
    (pc.down (show front.length+49≤_ by omega))
    (WordBootCell.embedded front (block front.length) tail 49 (by change 49<100;decide))
    ix (by decide) rfl rfl rfl rfl
  obtain ⟨qj,uj,vj,wj⟩:=scanRead (C:=C) (I:=I) (σ:=σ) (D:=A) (dst:=.inner)
    (pc.down (show front.length+50≤_ by omega))
    (WordBootCell.embedded front (block front.length) tail 50 (by change 50<100;decide))
    jx (by decide) rfl rfl rfl rfl
  obtain ⟨qk,uk,vk,wk⟩:=scanRead (C:=C) (I:=I) (σ:=σ) (D:=B) (dst:=.seen)
    (pc.down (show front.length+51≤_ by omega))
    (WordBootCell.embedded front (block front.length) tail 51 (by change 51<100;decide))
    kx (by decide) rfl rfl rfl rfl
  obtain ⟨qd,ud,vd,wd⟩:=scanRead (C:=C) (I:=I) (σ:=σ) (D:=C₀) (dst:=.terms)
    (pc.down (show front.length+52≤_ by omega))
    (WordBootCell.embedded front (block front.length) tail 52 (by change 52<100;decide))
    dx (by decide) rfl rfl rfl rfl
  have l:(load aBusy+2)+(load bBusy+2)+(load cBusy+2)+(load origin+2)≤5000:=by decide
  exact ⟨_,.more ui (.more uj (.more uk (.one ud))),by omega,
    ⟨⟨cfg.src,cfg.dst,cfg.blk,cfg.dig⟩,⟨cfg.fixed.one,cfg.fixed.neg,cfg.fixed.space⟩⟩,
    ⟨⟨ownEnv H .outer wi,ownEnv A .inner wj,ownEnv B .seen wk⟩,ownEnv C₀ .terms wd⟩⟩
#print axioms openBusy

end Rise
end Account
end Bias
end WordRAM.Native
