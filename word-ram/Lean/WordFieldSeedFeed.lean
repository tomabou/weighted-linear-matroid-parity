import WordFieldDirectMeter
import WordHighSender
import WordGaugeAwake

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

def eligible := Expr.test (.load .gram (lit 8) (lit 3) (.reg .old)) .zero
   (.load .gram (lit 8) (lit 15) (.reg .old))

def Tag (H:File b) (a:Sheet F P) (N:Nat) := ∀ i<N,
  get H.main .gram 8 3 i=(if i∈axes a then 1 else 0) ∧
  (i∈axes a → get H.main .gram 8 15 i=bit (decide (role a i=.plus)))

theorem tag (p:Present H.main N (axes a)) (q:Model H.main N a.line.desk):Tag H a N:=by
  obtain ⟨f,w,g⟩:=q
  intro i m
  refine ⟨p i m,fun e=>?_⟩
  have t:=(w i m).1
  rw [g i e] at t
  exact t

theorem active (z:Tag H a N) (ready:Ready sc u a) (cfg:Const H.env)
    (hi:atReg H.env .old i) (lt:i<N):
    ∃q,Eval H.main H.env eligible (bit (decide (role a i=.plus))) q ∧ q≤78:=by
  have e:=Eval.load (a:=.gram) (cfg.literal (h:=H.main) (8:Nat) (by decide))
    (cfg.literal (3:Nat) (by decide)) (var_read hi)
  rw [(z i lt).1] at e
  by_cases m:i∈axes a
  · rw [ite_eq_left m] at e
    have w:=Eval.load (a:=.gram) (cfg.literal (h:=H.main) (8:Nat) (by decide))
      (cfg.literal (15:Nat) (by decide)) (var_read hi)
    rw [(z i lt).2 m] at w
    exact ⟨_,.no e (by decide) w,by decide⟩
  have ne:role a i≠.plus:=fun h=>m (ready.state.mounted.st.armed.ready.live.live h)
  rw [ite_eq_right m] at e
  rw [decide_eq_false ne]
  exact ⟨_,.yes e .zero,by decide⟩

def pending (a:Sheet F P) (i n:Nat) :=
  (List.range' i n).filter fun j=>role a j=.plus

theorem next (a:Sheet F P) (i n:Nat):
    pending a i (n+1)=if role a i=.plus then i::pending a (i+1) n else pending a (i+1) n:=by
  simp only [pending,List.range'_succ,List.filter_cons,decide_eq_true_eq]

theorem count (en:Enabled T sc u a) :
    (pending a 0 (physical u.n)).length=(Raw.plus a).length:=by
  have st:=en.reached.authorized.1
  have p (i:Nat):i∈pending a 0 (physical u.n) ↔ i∈Raw.plus a:=by
    unfold pending
    rw [←List.range_eq_range',List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun m=>(Raw.membership st).mpr m.2,fun m=>⟨(Packed.high en.legal en.reached).2 _
      (List.mem_filter.mp m).1,(Raw.membership st).mp m⟩⟩
  apply Nat.le_antisymm
  · have e:(pending a 0 (physical u.n)).Nodup:=by
      rw [pending,←List.range_eq_range'];exact List.nodup_range.filter _
    exact ParityForecast.distinct_cost e (fun _ m=>(p _).mp m)
  have e:(Raw.plus a).Nodup:=st.state.mounted.st.armed.ready.live.sparse.1.filter _
  exact ParityForecast.distinct_cost e (fun _ m=>(p _).mpr m)

structure Feed (H:File b) (sc:Scalars P) (u:Input F P) (a:Sheet F P) (V:Store)
    (M:Nat→Int) (dec:Coord→Option Nat) (m:Nat):Prop where
  tags:Tag H a (physical u.n)
  offer:∀x:a.line.desk.s.Sender,∃i k:Nat,get H.main .gram 13 (x.val+1) 0=i ∧
    get H.main .gram 13 0 1=k ∧ Supply sc u a x V M dec m i 0 k

theorem grew (v:Supply sc u a x V M dec m i j k)
    (ext:∀l<m,V' l=V l ∧ M' l=M l) (le:m≤n):Supply sc u a x V' M' dec n i j k:=by
  have l:=v.left;have r:=v.right;have o:=v.origin
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [(ext i l).1,(ext i l).2,(ext j r).1,(ext j r).2,(ext k o).1,(ext k o).2]
  exact v.source

theorem Feed.push (v:Feed H sc u a V M dec m) (en:Enabled T sc u a)
    (q:Patched H D i m) (ext:∀l<m,V' l=V l ∧ M' l=M l) (sm:Small b 66)
    (width:Small b (physical u.n)):Feed D sc u a V' M' dec (m+2):=by
  have ready:=en.reached.authorized.1
  constructor
  · intro j hj
    have e(k:Nat)(hk:k≤15):get D.main .gram 8 k j=get H.main .gram 8 k j:=
      q.other _ (sm.down (by decide)) k (sm.down (by omega)) _ (width.down (by omega)) (by omega)
    rw [e 3 (by decide),e 15 (by decide)]
    exact v.tags j hj
  intro x
  obtain ⟨l,k,sl,sk,o⟩:=v.offer x
  have lo:=(Packed.high en.legal en.reached).2 _ (ready.state.mounted.st.armed.ready.live.live x.property)
  exact ⟨l,k,(q.other 13 (sm.down (by decide)) _ (width.down lo) 0 small_zero (by omega)).trans sl,
    (q.other 13 (sm.down (by decide)) 0 small_zero 1 (sm.down (by decide)) (by omega)).trans sk,grew o ext (by omega)⟩

#print axioms count
#print axioms Feed.push
end Seeds
end Account
end Bias
end WordRAM.Native
