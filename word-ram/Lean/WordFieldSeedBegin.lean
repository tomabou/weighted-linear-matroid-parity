import WordFieldSeedScan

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

namespace Seeds
open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono (Present)
open Low32.Chrono.Tint (Model)
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open PortBill (physical)
open Reentry (ReadyFile)
variable {N p price:Nat} {front tail:List Code}

def beginRow (H:File b) (j k:Nat) := save (save (save H .outer j) .inner 0) .seen k

theorem beginAt (front tail:List Code) (pc:Small b (front.length+47))
    (cfg:Published H i m)
    (left:get H.main .gram 13 (i+1) 0=j) (orig:get H.main .gram 13 0 1=k)
    (ml:j<m) (mk:k<m):
    Run C I (front++block front.length++tail) (atPC σ H (front.length+6))
      (.step (atPC σ (beginRow H j k) (front.length+9))) 65 ∧
      Published (beginRow H j k) i m ∧ Locations (beginRow H j k) j 0 k:=by
  let A:=save H .outer j
  let B:=save A .inner 0
  have c:=cfg.fixed
  have sz:=cfg.dst.small
  have t:=Eval.load (a:=.gram) (c.literal (h:=H.main) (13:Nat) (by decide))
    (var_read cfg.src) zero_read
  rw [left] at t
  have u:=compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.outer)
    (pc.down (show front.length+6≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 6 (by change 6<48;decide))
    t (nat_fits (sz.down (by omega)))
  have v:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (z:=0) (dst:=.inner)
    (pc.down (show front.length+7≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 7 (by change 7<48;decide))
    (c.fits (by decide))
  have co:Const B.env:=⟨c.one,c.neg,c.space⟩
  have e:=Eval.load (k:=1) (a:=.gram) (co.literal (h:=B.main) (13:Nat) (by decide))
    zero_read (var_read co.one)
  change get B.main .gram 13 0 1=k at orig
  rw [orig] at e
  have w:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.seen)
    (pc.down (show front.length+8≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 8 (by change 8<48;decide))
    e (nat_fits (sz.down (by omega)))
  exact ⟨.more u (.more v (.one w)),⟨⟨cfg.src,cfg.dst,cfg.blk,cfg.dig⟩,⟨c.one,c.neg,c.space⟩⟩,
    ⟨ownEnv H .outer (nat_fits (sz.down (by omega))),ownEnv A .inner (c.fits (by decide)),
      ownEnv B .seen (nat_fits (sz.down (by omega)))⟩⟩

structure Stage (H:File b) (sc:Scalars P) (u:Input F P) (a:Sheet F P)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m r w K i n:Nat):Prop where
  cfg:ReadyFile H m
  tab:TripleTable H V M m r w K
  axis:atReg H.env .old i
  active:Feed H sc u a V M dec m
  haveRows:Ledger H sc u a V M dec m (pending a i n)

theorem Stage.stepped (st:Stage H sc u a V M dec m r w K i (n+1))
    (small:Small b (i+1)) (N:Nat) :
    let U:=Seeds.stepped H N i (decide (role a i=.plus))
    Published U i m ∧ TripleTable U V M m r w K ∧ Feed U sc u a V M dec m ∧
      Ledger U sc u a V M dec m (pending a i (n+1)):=by
  let A:=save (save H .ti N) .tj (bit (decide (role a i=.plus)))
  have u:=st.cfg
  have c:=u.constants
  have t:=st.tab
  exact ⟨⟨⟨ownEnv A .old (nat_fits small),u.hit,u.blk,u.dig⟩,⟨c.one,c.neg,c.space⟩⟩,
    ⟨t.br,t.bw,t.aux,t.main,t.norm,t.size⟩,⟨st.active.tags,st.active.offer⟩,⟨st.haveRows.send,st.haveRows.price⟩⟩

/-- Only writes to the two sender pointer coordinates. -/
def Kept (H U:File b):Prop:=
  ∀j,Small b j→∀t,Small b t→∀k,Small b k→
    j≠13 ∨ t=0 ∨ k=0 ∨ k>2→get U.main .gram j t k=get H.main .gram j t k

theorem Kept.patched (p:Patched H U i m):Kept H U:=by
  intro j sj t st k sk e
  exact p.other _ sj _ st _ sk (by omega)

theorem Kept.trans (p:Kept H U) (q:Kept U D):Kept H D:=
  fun _ sj _ st _ sk d=>(q _ sj _ st _ sk d).trans (p _ sj _ st _ sk d)

#print axioms beginAt
#print axioms Stage.stepped
end Seeds
end Account
end Bias
end WordRAM.Native
