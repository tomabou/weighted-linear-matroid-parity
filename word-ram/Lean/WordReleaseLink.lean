import WordReleasePlanning
import WordReleaseVoucher
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver front back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt front t

variable {ticket:Pocket F P}


open WordOrbit.Stamp (Patch Birth)
open RebuildMove (bud)
open WordClockMin (hgt role o bid)
variable {B:RebuildLive.State F (ParityPrice.Lex P)} {g r:Nat} {mk:k∈B.w.keys}


open Alarm (Quote Ground ReadyClock)
open Alarm.TriggerBit (Operands Holds branch branchAt)
open WordOrbit.Address (axes)
open Stitch (Resident)
open Virtual.Feed (Credits Slots)
open WordAudit.Clock.Cuts (launch)
open Chrono.Relay.Wing (Began)
variable {m R L K:Nat} {V V':WordRAM.Store} {M M':Nat→Int} {dec:Coord→Option Nat}
    {z y:Sheet F P} {buf₀:Nat→Nat→Int} {arg:Virtual.Feed.Map}
    {ac:Ready sc u x} {de ed:PortLedger.Record} {bill:Bill} {prior:Mem b}

open Chrono.Relay (Panel Live)
open Chrono.Relay.Wing (SavedDims Payload enter enterAt)
open Salary.Roster.Journal (Placed)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
variable {Y J:File b} {birth:Birth F P} {paid:Bool}

/-- During the release receiver the dimension registers are lent to the
   packed field pass. Its saved header, not a ghost register restoration,
   re-establishes the signed bank. -/
structure StoredBank (H:File b) (V:WordRAM.Store) (M:Nat→Int) (m R L K:Nat):Prop where
  aux:WordRAM.Table H.aux V m R L
  main:∀i<m,get H.main .digit 0 i 0=M i
  norm:∀i d,(V i d).natAbs≤16
  size:∀i,(M i).natAbs≤K

theorem StoredBank.ofTable (v:TripleTable H V M m R L K):StoredBank H V M m R L K:=
  ⟨v.aux,v.main,v.norm,v.size⟩

theorem StoredBank.move (v:StoredBank H V M m R L K) (aux:Y.aux=H.aux)
    (dg:Y.main .digit=H.main .digit):StoredBank Y V M m R L K:=by
  refine ⟨by rw [aux];exact v.aux,?_,v.norm,v.size⟩
  intro i mi;unfold WordRAM.get;rw [dg];exact v.main _ mi

theorem moveTabs (sm:Small b 66) (a:Nest.Tabs h N x.book)
    (keep:∀p,Small b p→p≠8→∀j l,get prior .gram p j l=get h .gram p j l):
    Nest.Tabs prior N x.book:=by
  have f2:=keep 2 (sm.down (by decide)) (by decide)
  have f7:=keep 7 (sm.down (by decide)) (by decide)
  exact ⟨⟨fun j m=>(f2 _ _).trans (a.all.first _ m),fun j m=>(f2 _ _).trans (a.all.last _ m),
    fun j m i li=>(f7 _ _).trans (a.all.bits _ m _ li)⟩,a.sides,
    (keep 5 (sm.down (by decide)) (by decide) _ _).trans a.count,
    fun i j e=>(keep 14 (sm.down (by decide)) (by decide) _ _).trans (a.key i j e)⟩

def receiving (front:List Native.Code) (t:Table):List Native.Code:=
  receiver (stagedAt (inside front)) [] t
def firstGate (front:List Native.Code) (t:Table):List Native.Code:=receiving front t++enter

theorem receivedLength (front:List Native.Code) (t:Table):
    (receiving front t).length=endAt (stagedAt (inside front)) t:=by
  simp [receiving,receiver,endAt,onBoard,chart,ChartNative.code,ChartNative.body,resumeAt,
    show ∀i,(send i).length=24 from fun _=>rfl,(sense t).length,
    show (finish 1).length=11 from rfl,Nat.add_assoc]

theorem firstLength (front:List Native.Code) (t:Table):
    (firstGate front t).length=(receiving front t).length+18:=by
  unfold firstGate;rw [List.length_append];rfl

theorem receivedPlace (front tail:List Native.Code) (t:Table):
    receiving front t++tail=receiver (stagedAt (inside front)) tail t:=by
  simp only [receiving,receiver,onBoard,chart,ChartNative.code,List.append_assoc,List.append_nil,
    List.cons_append]

local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log
variable {i:Nat}

theorem raisedAt (front tail:List Native.Code) (pc:Small b (front.length+17))
    (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket) (book:y.book=ticket.result.book)
    (st:Payload H.main nn u x k (s₀).offset tx (plan r δ))
    (args:Chrono.Trail.Args H.env nn (wayPoint r δ).1 P₀ (wayPoint r δ).2)
    (dims:SavedDims H.main R L i)
    (stash:Build.Hidden H.main nn (s₀).offset (PortController.grand u) k)
    (live:∀i∈axes x.pre,i<nn)
    (sp:Small b (nn+2)) (sz:Small b ((s₀).offset+PortController.grand u))
    (width:∀j∈tx.children,Small b ((s₀).offset+(PortController.grand u+j)+1))
    (bank:StoredBank H V M (m+1) R L K)
    (slots:Priced sc u x H.main V M dec m arg):
    ∃(Y:File b) (fee:Nat),Native.Run C I (front++enter++tail) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+18))) fee ∧
      fee≤563+34*nn+32*u.n*(624+4800*tx.children.length) ∧
      Placed Y.main x ∧ Panel Y.main nn u x.book (some k) (plan r δ) ∧
      Began Y.env nn P₀ (wayPoint r δ).2 a₀ R L ∧ atReg Y.env .old k ∧
      Y.aux=H.aux ∧
      (get Y.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1) ∧
      Y.main .digit=H.main .digit ∧
      (∀p,Small b p→p≠8→∀j l,get Y.main .gram p j l=get H.main .gram p j l) ∧
      TripleTable Y V M (m+1) R L K ∧ Priced sc u x Y.main V M dec m arg ∧
      Nest.Tabs Y.main nn x.book:=by
  obtain ⟨_,_,agree,_⟩:=planned r event old live book
  have two:nn=2*(32*u.n):=by unfold PortBill.physical;omega
  have att:=enterAt (codec:=C) (I:=I) (σ:=σ) (H:=H) (u:=u) (x:=x) (k:=k) (n:=32*u.n)
    (i:=P₀) (j:=(wayPoint r δ).2) (d:=(s₀).offset) (v:=(wayPoint r δ).1) (R:=R) (L:=L)
    (v₀:=i) (t₀:=tx) (g:=plan r δ) (sc:=sc) front tail pc
  rw [←two] at att
  obtain ⟨Y,c,run,le,z,panel,beg,lost,aux,side,alt,keep⟩:=
    att st args dims stash live r sp sz width agree
  have dg:=alt _ (by decide:WordRAM.Bank.digit≠.gram)
  have b':=bank.move aux dg
  exact ⟨Y,c,run,le,z,panel,beg,lost,aux,side,dg,keep,
    ⟨beg.blocks,beg.width,b'.aux,b'.main,b'.norm,b'.size⟩,
    slots.transfer (keep 13 (beg.space.down (by decide)) (by decide)),
    moveTabs beg.space st.table keep⟩
#print axioms raisedAt
end WordAudit.Schur
