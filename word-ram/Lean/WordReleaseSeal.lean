import WordReleasePrime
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


namespace Hue
open Dormant
open WordOrbit.Stamp.Color (Tags read)
local notation "rosters" => Station.splitPool u x.book k x.routes
local notation "cover" => Nest.shield x.book k x.book.cs

open Chrono (readAt)
open Chrono.Tint.Station (access)
open Chrono.Tint (Model UpTo First Second)
open Chrono.Relay.Dye (Guard)
open Chrono.Relay.Grant (Decorated)
open Chrono.Relay.Wing (Enrolled)
open WordOrbit.Stamp (rest)
open Chrono.Record (Data saved)
variable {Z:File b} {o₀:Mem b} {a₁:Nat}

theorem shift (fr:Chrono.Frame h prior 15 j) (sp:Small b p) (ne:p≠15) (i t:Nat):
    get prior .gram p i t=get h .gram p i t:=by
  have sm:Small b (WordRAM.idx b i).val:=(WordRAM.idx b i).isLt
  have v:=fr.gr p sp _ sm (.inl ne) t
  have e:WordRAM.idx b (WordRAM.idx b i).val=WordRAM.idx b i:=Fin.ext (idx_eq sm)
  unfold WordRAM.get at v;rw [e] at v;exact v

theorem revised (s:Small b 66) (fr:Chrono.Frame h prior 15 j) (dec:Decorated h N y):
    Decorated prior N y:=by
  have rec₂:=shift fr (s.down (show 2≤66 by decide)) (by decide)
  have rec₇:=shift fr (s.down (show 7≤66 by decide)) (by decide)
  have rec₈:=shift fr (s.down (show 8≤66 by decide)) (by decide)
  have rec₁:=shift fr (s.down (show 14≤66 by decide)) (by decide)
  have roster:=dec.roster
  have core:Placed prior y:=
    ⟨fun i mi=>(rec₁ _ _).trans (roster.left _ mi),fun i mi=>(rec₁ _ _).trans (roster.right _ mi),
      fun i mi=>(rec₁ _ _).trans (roster.keys _ mi),(shift fr (s.down (by decide)) (by decide) _ _).trans roster.count⟩
  have v:Live prior N y.line.desk.s:=by
    refine ⟨fun i si=>by rw [rec₈];exact dec.live.toTable _ si,?_,dec.live.room⟩
    intro i mi;unfold Chrono.Relay.parent Chrono.Relay.key
    rw [rec₈];exact dec.live.valid i mi
  exact ⟨⟨core,⟨fun i m=>(rec₂ _ _).trans (dec.idx.first _ m),fun i m=>(rec₂ _ _).trans (dec.idx.last _ m),
    fun j m i mi=>(rec₇ _ _).trans (dec.idx.bits _ m _ mi)⟩,
    fun i mi=>(rec₈ _ _).trans (dec.present _ mi),
    ⟨fun i mi=>(rec₂ _ _).trans (dec.hist.left _ mi),
      fun i mi=>(rec₂ _ _).trans (dec.hist.right _ mi),dec.hist.bound⟩⟩,
    v,fun i mi=>(rec₈ _ _).trans (dec.rows _ mi),fun i mi=>(rec₈ _ _).trans (dec.marks _ mi)⟩

theorem primeRoles (p:PrimedPaint H J u x y k N R L j birth)
    (stamp:Enrolled J Y N x y k R L birth paid):
    Model Y.main N y.line.desk ∧ Data Y.main N x:=by
  refine ⟨upright p.roles (fun j l v=>stamp.aside _ (by omega) v),?_⟩
  intro j m i mi
  unfold Chrono.Record.Cell
  rw [stamp.rest _ (stamp.const.space.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact p.routes _ m _ mi

theorem certify (p:PrimedPaint H J u x y k N R L j birth)
    (stamp:Enrolled J Y N x y k R L birth paid)
    (live:∀i∈axes y,i<N)
    (fr:Chrono.Frame Y.main o₀ 15 a₁) (new:Data o₀ N y):
    Certified H {Y with main:=o₀} N x y k R L birth paid:=by
  have s:=stamp.const.space
  have exp:=shift fr (s.down (show 8≤66 by decide)) (by decide)
  have role₀:Model o₀ N y.line.desk:=upright (primeRoles p stamp).1 (fun j _ _=>exp j)
  refine ⟨revised s fr stamp.decor,fun i=>(exp _ _).trans ((stamp.aside 14 (by decide) (by decide) i).trans (p.side i)),
    role₀,new,?_,?_,stamp.const,stamp.len,stamp.cell,stamp.bl,stamp.wi,
    (fr.other _ (by decide)).trans ((stamp.other _ (by decide)).trans (p.other _ (by decide))),
    by dsimp;rw [stamp.aux,p.aux],by dsimp;rw [stamp.aux,p.aux],?_⟩
  · intro i mi;unfold Chrono.Tint.Entry.view
    exact (exp _ _).trans (stamp.gate p.gate i mi)
  · intro i mi
    obtain ⟨f,h,v⟩:=role₀
    have a:=(h i (live _ mi)).2.2
    rw [v i mi] at a;exact a
  intro j sj a b c d e l i t
  exact (shift fr sj l i t).trans ((stamp.rest _ sj a b c d e _ _).trans (p.rest _ sj d i t))

#print axioms certify
open Chrono.Relay.Wing (loadedBright loadedDim dimRun bright Source)
open Alarm.TriggerBit (keepAt)
open WordOrbit.Stamp.Snapshot (loss)
open WordRelative.Source (Reach)

theorem recordAt (front back:List Native.Code) (room:Small b front.length)
    (p:PrimedPaint H J u x y k N R L j birth)
    (stamp:Enrolled J Y N x y k R L birth true)
    (step:Debit ac de y ed bill) (live:∀i∈axes y,i<N)
    (key:loss x bill=some k) (patch:Patch x.book y.book (some k) (some birth)):
    ∃Z,Native.Run C I (front++[.execute false Chrono.Record.cmd]++back)
      (atPC σ Y front.length) (.step (atPC σ Z (front.length+1))) (5+N*110) ∧
      Certified H Z N x y k R L birth true:=by
  obtain ⟨flag,old⟩:=primeRoles p stamp
  have clear:Chrono.slot x.book (some k)∉saved x bill:=by
    rw [Chrono.Record.saved,key];exact fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
  let code₀:=front++[Native.Code.execute false Chrono.Record.cmd]++back
  have place:Native.fetch code₀ (Ordinary.go σ front.length)=.execute false Chrono.Record.cmd:=by
    unfold Native.fetch Ordinary.go
    dsimp only;rw [idx_eq room]
    exact WordBootCell.embedded front [.execute false Chrono.Record.cmd] back 0 (by simp)
  obtain ⟨o,run,f,data⟩:=Chrono.Record.native (codec:=C) (I:=I) step old stamp.decor.idx patch.new clear
    (flag.route step.after patch.new) stamp.const stamp.len stamp.cell place
  refine ⟨_,?_,certify p stamp live f data⟩
  simpa only [code₀,atPC,Ordinary.next,Ordinary.go,idx_eq room] using run

theorem dimAt (front back:List Native.Code) (dest:Nat) (room:Small b (front.length+10))
    (p:PrimedPaint H J u x y k nn R L j birth)
    (step:Debit ac de y ed bill) (tr:Tracked u x de) (legal:u.Legal)
    (reach:Reach t sc u x) (reach':Reach t sc u y)
    (key:loss x bill=some k) (patch:Patch (F:=F) x.book y.book (some k) none)
    (desk:y.line.desk=birth.desk):
    ∃Y fee,Native.Run C I (front++Alarm.TriggerBit.keep++dimRun dest++back)
      (atPC σ J front.length) (.step (atPC σ Y dest)) fee ∧
      fee≤204*nn+54+409*y.book.cs.length ∧ Certified H Y nn x y k R L birth false:=by
  let f:=front++Alarm.TriggerBit.keep
  have l:f.length=front.length+3:=by unfold f;rw [List.length_append];rfl
  obtain ⟨B,r,m,a,br,bw,hold⟩:=keepAt (C:=C) (I:=I) (σ:=σ) front (dimRun dest++back)
    (room.down (by omega)) p.beg p.lost
  obtain ⟨Y,q,go,cost,s⟩:=loadedDim (codec:=C) (I:=I) (σ:=σ) f back dest
    (room.down (by omega)) step tr legal reach reach' (by rw [m];exact p.roster) patch desk
      hold br bw (by rw [m];exact p.panel)
  have stamp:Enrolled J Y nn x y k R L birth false:=by
    obtain ⟨deco,aside,gate,c,len,aux,cell,d₁,d₂,rest,fr⟩:=s
    rw [m] at aside gate rest fr
    exact ⟨deco,aside,gate,c,len,aux.trans a,cell,d₁,d₂,rest,fr⟩
  have same:y.book.cs=saved x bill:=by rw [Chrono.Record.saved,key,patch.order];rfl
  have data:=Chrono.Record.dropped step (primeRoles p stamp).2 (same ▸ List.Subset.refl _)
  rw [l] at go
  simp only [f,List.append_assoc] at r go ⊢
  exact ⟨Y,_,r.append go,by omega,certify p stamp (WordOrbit.Packed.high legal reach').2
    (a₁:=0) Chrono.Frame.id data⟩
#print axioms recordAt
#print axioms dimAt
theorem brightAt (front back:List Native.Code) (room:Small b (front.length+16))
    (p:PrimedPaint H J u x y k nn R L j birth)
    (step:Debit ac de y ed bill) (tr:Tracked u x de) (legal:u.Legal)
    (reach:Reach t sc u x) (reach':Reach t sc u y)
    (key:loss x bill=some k) (patch:Patch x.book y.book (some k) (some birth))
    (desk:y.line.desk=FoldData.post birth)
    (sn:Small b (nn+1)) (bud:birth.bud=birth.tip+1)
    (side:get H.main .gram 8 14 birth.root=if birth.root∈birth.desk.shelf.rows then 0 else 1)
    (tip:Small b (birth.tip+2))
    {U₀:Units birth.desk.s.g Nat} (valid:Valid nn birth U₀) (tree:Fork U₀ birth.root j birth.fork)
    (brief:FoldData birth nn j):
    ∃Y fee,Native.Run C I (front++bright++[.execute false Chrono.Record.cmd]++back)
      (atPC σ J front.length) (.step (atPC σ Y (front.length+17))) fee ∧
      fee≤1113*nn+547+409*y.book.cs.length ∧ Certified H Y nn x y k R L birth true:=by
  let f:=front++bright
  have l:f.length=front.length+16:=by unfold f;rw [List.length_append];rfl
  have beg:=p.beg
  have src:Source J birth birth.root j R L:=⟨beg.blocks,beg.width,beg.left,beg.right,beg.stem,beg.tip,
    beg.toConst,bud,(p.side _).trans side,tip⟩
  obtain ⟨Y,q,go,cost,decor,aside,gate,aux,cell,bl,wi,c,len,oth,fr⟩:=
    loadedBright (codec:=C) (I:=I) (σ:=σ) front ([.execute false Chrono.Record.cmd]++back)
      (room.down (by omega)) step tr legal reach reach' p.roster patch sn beg.terms p.lost src valid tree brief desk p.panel
  have stamp:Enrolled J Y nn x y k R L birth true:=⟨decor,aside,gate,c,len,aux,cell,bl,wi,oth,fr⟩
  obtain ⟨Z,write,done⟩:=recordAt (C:=C) (I:=I) (σ:=σ) f back (by rw [l];exact room) p stamp
    step (WordOrbit.Packed.high legal reach').2 key patch
  rw [l] at write
  simp only [f,List.append_assoc] at go write ⊢
  exact ⟨Z,_,go.append write,by omega,done⟩
#print axioms brightAt
end Hue
end WordAudit.Schur
