import WordReleaseCut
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
variable {Y J:File b} {birth₀:Birth F P} {paid:Bool}

open WordAudit.Pairs.Build (Arms)
open WordAudit.Foreign.Weave (response)
open PortController (grand)
local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log
variable {i:Nat}

open Chrono.Tint.Photo (Taken)
open Repair.Reseat (notClock)
open Bias.Pay.Cycle (ArchiveFrame Rooted)
open WordRAM.Native.Centers (Intact)
open Bias.Pay (Current Pool)

open ParityUnits ParitySenderTrack
open Chrono (block)
open Chrono.Double (Valid)
variable {a:Desk F P} {U₀:Units a.s.g Nat} {l₀:List Nat}

open Chrono (touched)
open Ingest (bit dir)


namespace Layer
open WordField (Change live)
open WordField.Return (reduced)
open WordRAM.Native.Consult.Track.Flow.Fuse.Wire (cutAt budget cutRun)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage.Layout (Region)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (flushUnit)
open StencilStartup (directory)
open StencilPort (header)
open FiveBound (width)
open RollKernel (Recipe)
open WordOrbit.Address (advance fresh)
variable {ℓ:Nat} {recipe:Recipe .rect (2*ℓ) (4*ℓ+1)}
local notation "DR" => Prod.fst (x.book.link k)
local notation "DC" => Prod.snd (x.book.link k)
local notation "DY" => x.book.stalk k
local notation "DD" => directory recipe.tab u.n
local notation "WW" => FiveBound.width u.n
local notation "HH" => StencilPort.header recipe.tab

open WordField (Indexed Agree Model birth)
open WordField.Gate (spec Safe)
open WordField.Painter (Job)
open Sweeper (Pass)
local notation "plus" => WordOrbit.Address.advance x y name top

theorem sameModel (old:Model X name top S) (f:Nat→Nat) (eq:∀i,live X i→f i=name i):
    Model X f top S:=by
  refine ⟨⟨fun i m=>(eq i m).trans_lt (old.lt _ m),?_⟩,?_,old.blank,old.own.mono ?_⟩
  · intro i j mi mj;rw [eq i mi,eq j mj];exact old.inj _ _ mi mj
  · intro i mi j mj;rw [eq i mi,eq j mj];exact old.eq _ mi _ mj
  rintro i d ⟨j,e,mj,me,rfl,rfl,h⟩
  exact ⟨j,e,mj,me,eq _ mj,eq _ me,h⟩

theorem coldModel (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) X₀) (line:y.line=ticket.result.front)
    (off:ticket.result.spent=false) (model:Model (priorTo r δ false) name top S):
    Model y.line plus top S:=by
  have dst:y.line=zed r δ:=by rw [result r old line,off];rfl
  apply sameModel (by rw [dst];exact model)
  intro i mi
  rw [dst] at mi
  have m:live X₀ i:=(debit r event old).1 i mi
  exact WordOrbit.Address.atOld name top y (by unfold axes;rw [←trail.structural.2.2.2.1];exact m)

def Flip (g:Birth F P):Bool:=decide (g.root∉g.desk.shelf.rows)
def shadeOf (g:Birth F P):Nat→Bool:=(g.desk.tag g.fork g.tip g.bud).inside

noncomputable def kind (r:Realized sc u x k tx) (δ:ParityPrice.Lex P):WordField.Plan:=
  .attach (Flip (plan r δ)) (shadeOf (plan r δ)) P₀ (wayPoint r δ).1 (row x k) (col x k)

theorem latchKind (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket):
    let g:=plan r δ
    birth g.desk.shelf (g.desk.tag g.fork a₀ (a₀+1))=kind r δ:=by
  intro g
  have e:(g.desk.tag g.fork a₀ (a₀+1)).stem=some P₀:=Log.closedStem
  have j:g.desk.s.mouth g.fork=(wayPoint r δ).1:=(debit r event old).2.2.2.1
  have h:P₀∈g.desk.shelf.rows ↔ P₀∈(X₀).desk.shelf.rows:=priorSide r event old
  unfold birth kind
  rw [e]
  change (if P₀∈g.desk.shelf.rows then _ else _)=WordField.Plan.attach
    (decide (P₀∉g.desk.shelf.rows)) _ _ _ _ _
  rw [←j]
  by_cases m:P₀∈g.desk.shelf.rows
  · simp [m,row,col,h.mp m];exact ⟨rfl,rfl,rfl,rfl⟩
  have ne:P₀∉(X₀).desk.shelf.rows:=fun z=>m (h.mpr z)
  simp [m,row,col,ne];exact ⟨rfl,rfl,rfl,rfl⟩

theorem latchFits {s:Frontline F P} {Ω:Nat→Nat} {cut:Cutout}
    (v:Indexed (reduced s.desk s.mark cut s.pool) name top)
    (agr:Agree (reduced s.desk s.mark cut s.pool) (latch s cut i j) name Ω top (top+2))
    (space:top+2≤N) (fr:s.desk.shelf.Fresh (s.desk.tag cut i j))
    (pl:s.desk.s.Plan cut i j) (rev:Bool) (r a t d:Nat):
    WordField.Painter.Fits (latch s cut i j) Ω N
      (spec (.attach rev (s.desk.tag cut i j).inside r a t d)) (.attach rev) top (s.desk.s.tipKey cut):=by
  have cur:Indexed s name top:=⟨v.lt,v.inj⟩
  have ag:Agree s (latch s cut i j) name Ω top (top+2):=⟨agr.toIndexed,agr.ge,agr.keep,agr.new⟩
  refine ⟨⟨by cases rev <;>rfl,?_⟩,by cases rev <;>rfl,by cases rev <;>rfl⟩
  intro l ml
  have lo:=Nat.lt_of_lt_of_le (agr.lt l ml) space
  have eq:=WordField.Painter.inside cur ag fr pl ml
  cases rev <;> cases k:(s.desk.tag cut i j).inside l <;>
    simp [Job.mode,WordField.Painter.choose,spec,Nat.not_lt_of_ge (Nat.le_of_lt lo),←eq,k]

theorem details (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) X₀) (line:y.line=ticket.result.front)
    (on:ticket.result.spent=true) (idx:WordOrbit.Address.Fits x name top) (room:top+2≤N)
    (v:Indexed (priorTo r δ true) name top):
    let g:=plan r δ
    let src:=priorTo r δ true
    src.desk.shelf.Sparse ∧ Agree src y.line name plus top (top+2) ∧
      Change src y.line (kind r δ) [] ∧ Safe src y.line (spec (kind r δ)) ∧
      WordField.Painter.Fits y.line plus N (spec (kind r δ)) (.attach (Flip g)) top (g.desk.s.tipKey g.fork) ∧
      live X₀ P₀ ∧ live X₀ (wayPoint r δ).1 ∧
      live y.line (row x k) ∧ y.line.desk.s.g.block (row x k)=g.desk.s.tipKey g.fork:=by
  intro g src
  let z:=zed r δ
  have eq:y.line=latch z g.fork a₀ (a₀+1):=by rw [result r old line,on];rfl
  have ag:=WordField.link (y:=y) idx
  rw [addition r event old trail line,on] at ag
  have agree:Agree src y.line name plus top (top+2):=by
    refine ⟨ag.toIndexed,ag.ge,?_,?_⟩
    · intro i mi hi
      have m:live X₀ i:=(debit r event old).1 i mi
      exact ag.keep i (by unfold WordField.live;rw [←trail.structural.2.2.2.1];exact m) hi
    intro i ni hi
    apply ag.new _ _ hi
    rw [eq] at hi
    change i∈(g.desk.shelf.applyClip (g.desk.tag g.fork a₀ (a₀+1))).axes at hi
    have u:=((Shelf.axisRead.mp hi).resolve_left ni).2
    obtain ⟨a,b⟩:=unused trail
    exact u.elim (fun e=>e.symm ▸ a) (fun e=>e.symm ▸ b)
  obtain ⟨opened,tree⟩:=old.openedFork event rfl
  have w:g.desk.Unsealed sc:=opened
  have f:Fork w.family P₀ (wayPoint r δ).2 g.fork:=tree
  have fr:g.desk.shelf.Fresh (g.desk.tag g.fork a₀ (a₀+1)):=by
    obtain ⟨a,b⟩:=unused trail
    have sub (i:Nat) (hi:live z i):i∈axes x:=by
      unfold axes;rw [←trail.structural.2.2.2.1];exact (debit r event old).1 _ hi
    exact ⟨fun m=>a (sub _ m),fun m=>b (sub _ m),Nat.ne_of_lt (Nat.lt_succ_self _)⟩
  have pl:=w.book.plan rfl rfl f (w.free fr)
  have ok:Safe src y.line (spec (kind r δ)):=by
    have h:=WordField.Gate.attachment (s:=z) (t:=a₀) (d:=a₀+1) w f fr pl
    unfold WordField.Gate.Can at h
    rw [show birth z.desk.shelf (z.desk.tag g.fork a₀ (a₀+1))=kind r δ from latchKind r event old] at h
    rw [eq]
    have a:=h.resolve_left (by unfold kind;intro k;contradiction)
    exact ⟨a.1.pivot,a.1.fresh⟩
  have pivot:live X₀ P₀ ∧ live X₀ (wayPoint r δ).1:=by
    have rc:=w.sparse.2 _ _ ok.pivot
    have x₁:live X₀ (spec (kind r δ)).row:=(debit r event old).1 _ (List.mem_append_left _ rc.1)
    have x₂:live X₀ (spec (kind r δ)).col:=(debit r event old).1 _ (List.mem_append_right _ rc.2)
    unfold kind at x₁ x₂
    cases ev:Flip (plan r δ) <;> simp only [ev,spec] at x₁ x₂ <;> exact ⟨by assumption,by assumption⟩
  refine ⟨w.sparse,agree,?_,ok,?_,pivot.1,pivot.2,?_,?_⟩
  · rw [eq,←latchKind r event old]
    exact WordField.Return.graft (z:=z) w.sparse fr pl
  · rw [eq] at agree ⊢
    exact latchFits (s:=z) (cut:=g.fork) (i:=a₀) (j:=a₀+1) v agree room fr pl _ _ _ _ _
  · have t:=ok.fresh
    unfold kind at t
    cases ev:Flip (plan r δ) <;> rw [ev] at t <;> exact (t rfl).1
  rw [eq]
  change (if row x k=a₀ ∨ row x k=a₀+1 then _ else _)=_
  rw [ite_eq_left (by unfold row;split <;>simp)];rfl
#print axioms details
end Layer
end WordAudit.Schur
