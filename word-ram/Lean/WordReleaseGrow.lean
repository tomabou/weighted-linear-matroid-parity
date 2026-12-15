import WordReleaseLatch
import WordReleaseRise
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
variable {Y J:File b} {birth:Birth F P} {paid:Bool}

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
open WordField (Model)
open Sweeper (Pass)
open WordRAM.Native.Consult.Track.Flow.Fuse.Wire (liftAt askHot hot growRun askGrow)
open WordRAM.Native.Consult.Track.Flow (Hold Ask)
local notation "plus" => WordOrbit.Address.advance x y name top

theorem countChange (r:Realized sc u x k tx)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket) (book:y.book=ticket.result.book):
    x.book.cs.length=y.book.cs.length+(if ticket.result.spent then 0 else 1):=by
  have m:k∈x.book.cs:=r.sites.mem
  have e:=List.length_erase_of_mem m
  have p:=List.length_pos_of_mem m
  have patch:=settledPatch r old
  rw [book]
  cases h:ticket.result.spent
  · rw [(patch.2.2 h).order]
    simp only [WordOrbit.Stamp.next,WordOrbit.Stamp.rest,Option.isSome_none,Bool.false_eq_true,ite_false]
    omega
  rw [(patch.2.1 h).order]
  simp only [WordOrbit.Stamp.next,WordOrbit.Stamp.rest,Option.isSome_some,ite_true,List.length_cons]
  omega

theorem grow (C:Codec F f) (weights:Ix b→Word b)
    (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) X₀)
    (line:y.line=ticket.result.front) (book:y.book=ticket.result.book)
    (idx:WordOrbit.Address.Fits x name top)
    (site:Region prog p (liftAt recipe p ret)) (endAt:ret≤n) (fits:prog.length≤n)
    (law:u.Legal) (st:Start prog u (pack ctrl U p) n)
    (buf:Buffer recipe.tab S nn WW DD U) (height:DD+16*nn≤U.ix (HH+1))
    (dir:Pane.Directory b n DD nn U y.line plus) (cap:top+2*ticket.result.spent.toNat≤nn)
    (len:y.line.desk.shelf.axes.length≤nn) (small:∀i∈axes y,i<nn)
    (model:Model (priorTo r δ ticket.result.spent) name top S)
    (fixed:Const H.env) (saved:Scratch.Alias H.main X₀ name)
    (key:Scratch.Saved H.main x k P₀ (wayPoint r δ).2 (wayPoint r δ).1)
    (num:get H.main .gram 5 0 9=y.book.cs.length)
    (high:get H.main .gram 13 0 6=top)
    (side:get H.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1)
    (room:Small b (n+(FiveStore.width S*flushUnit recipe u.n+budget recipe u.n))):
    ∃Z G T cost,Native.Run C (env C u weights) prog (state C H (pack ctrl U p))
      (.step (state C G (pack ctrl Z ret))) cost ∧
      cost+FiveStore.width T*flushUnit recipe u.n≤FiveStore.width S*flushUnit recipe u.n+budget recipe u.n ∧
      Hold H G ∧ Start prog u (pack ctrl Z ret) (n+cost) ∧
      Buffer recipe.tab T nn WW DD Z ∧ Model y.line plus (top+2*ticket.result.spent.toNat) T ∧
      U.ix (HH+1)≤Z.ix (HH+1) ∧
      ∀j,DD+11*nn≤j→j<U.ix (HH+1)→Z.ix j=U.ix j:=by
  have prior:WordRAM.Fits b (x.book.cs.length:Int):=by rw [←key.count];exact Subtype.property _
  have now:WordRAM.Fits b (y.book.cs.length:Int):=by rw [←num];exact Subtype.property _
  have flag:=askHot fixed key.count num prior now (countChange r old book)
  cases on:ticket.result.spent
  · rw [on] at flag model
    have current:=coldModel r event old trail line on model
    unfold liftAt at site
    have guard:Small b n:=room.down (Nat.le_add_right _ _)
    obtain ⟨probe,_⟩:=site.part (q:=p+2) rfl
    obtain ⟨v,ini,le⟩:=Consult.Track.Flow.face (C:=C) (I:=env C u weights) (rev:=false)
      (σ:=lower b C (pack ctrl U p)) (probe.line (guard.down fits)) flag (G:=H) ⟨rfl,rfl,fun _ _=>rfl⟩
    have pos:0<u.n:=Nat.le_trans law.1 law.2.1
    have cost:=(Consult.Track.Flow.Fuse.Wire.amortized (r:=0) (w:=0) (t:=0) recipe pos
      (by rw [Nat.zero_mul];omega)).2
    unfold Consult.Track.Flow.Fuse.Wire.growFee at cost
    rw [Nat.zero_mul] at cost
    exact ⟨U,H,S,v,ini,by omega,⟨rfl,rfl,fun _ _=>rfl⟩,Consult.Track.startAt st (by omega) (by omega),
      buf,current,Nat.le_refl _,fun _ _ _=>rfl⟩
  rw [on] at flag model cap
  have room₀:top+2≤nn:=cap
  obtain ⟨sp,ag,act,safe,fit,ml,mr,mi,block⟩:=details r event old trail line on idx room₀ model.toIndexed
  obtain ⟨row₀,col₀⟩:=slots r event old trail line on name top
  let g:=plan r δ
  have side₀:get H.main .gram 8 14 P₀=if Flip g then 1 else 0:=by
    rw [side]
    change (if P₀∈g.desk.shelf.rows then _ else _)=if decide (P₀∉g.desk.shelf.rows) then _ else _
    by_cases m:P₀∈g.desk.shelf.rows <;>simp [m]
  have block₀:U.ix (Pane.address DD nn top)=g.desk.s.tipKey g.fork:=by
    have z:=(dir.hdr _ mi).block
    rw [row₀] at z
    exact z.trans block
  obtain ⟨read,val⟩:=askGrow (mask₀:=shadeOf g) (r:=row x k) (c:=col x k)
    fixed saved ml mr key.sender key.start side₀ high
  exact growRun sc C weights site endAt fits law st buf height dir room₀ len small sp model ag
    act safe fit row₀ col₀ block₀ fixed flag read val room

#print axioms countChange
#print axioms grow
end Layer
end WordAudit.Schur
