import WordReleaseLinkedFrame
import WordReleaseLinkedImage
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 12500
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

open ParityUnits (Units)
open ParitySenderTrack
open Chrono (block)
open Chrono.Double (Valid)
variable {a:Desk F P} {U₀:Units a.s.g Nat} {l₀:List Nat}

open Chrono (touched)
open Ingest (bit dir)



theorem linkedRelease (r:Realized sc u x k tx) (a:Aim H.main X₀ name nn)
    (low:2≤nn) (c:Arms H.env nn k (grand u)) (dst:index σ 26=idx) (last:index σ 19=nn)
    (arch:Anchor.Witness sc u x k H.aux name)
    (width:2*grand u≤nn) (sz:Small b ((s₀).offset+grand u))
    (room:∀j∈tx.children,Small b ((s₀).offset+(grand u+j)+1))
    (alive:Live H.main nn (X₀).desk.s)
    (wired:Wired H.main (X₀).desk.s) (tabs:Nest.Tabs H.main nn x.book)
    (ids:∀j∈x.book.cs,j<nn)
    (answers:∀j∈tx.children,get H.main .gram 8 22 j=Nest.encode (response u x j k tx name))
    (old:tracks H.main 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)
    (sp:Small b (nn+2)) (live:∀i∈axes x.pre,i<nn)
    (roster:Placed H.main x) (his:History H.main x.book nn) (ready:Chrono.Present H.main nn (axes x.pre))
    (dims:SavedDims H.main R L i)
    (side:get H.main .gram 8 14 P₀=if P₀∈(X₀).desk.shelf.rows then 0 else 1)
    (slots:Continuation sc u x H.main nn V M dec m arg)

    (restoreCode:Code) (restoreFee:Nat)
    (restoreRun: ∀ (J:File b) (v:Ctrl F P),
      J.aux=H.aux → Began J.env nn P₀ (wayPoint r δ).2 a₀ R L →
      (∀i<m+1,get J.main .digit 0 i 0=M i) →
      Small b ((scratchFirst front t).length+1) →
      ∃Z,Native.Run C (env C u weights) (linked front back t restoreCode)
        (state C J (jump v (scratchFirst front t).length))
        (.step (state C Z (jump v ((scratchFirst front t).length+1)))) restoreFee ∧
        Z.main=J.main ∧ Z.env=J.env ∧ TripleTable Z V M (m+1) R L K)
    (primary:∀i<m+1,get H.main .digit 0 i 0=M i)
    (roomAll:Small b (n+amt+price t W+hitPrice t W))
    (codeFit:afterFlags (scratchFirst front t++[restoreCode]) t≤n)
    (pre:Start (linked front back t restoreCode) u
      (pack ctrl U ((stagedAt (inside front)).length+24)) n)
    (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (book:y.book=ticket.result.book) (line:y.line=ticket.result.front)
    (en:Enabled t sc u x) (step:Debit ac de y ed bill) (ticks:bill.ticks=1) (paid:bill.releases=1)
    (tracked:Tracked u x de) (src:ac.step=some y)
    (sm:Small b (m+1)) (ord:(WordRAM.order R L).filterMap dec=(Ground u).reverse)
    (ok:∀c i,dec c=some i→i∈Ground u) (focus:Bias.Focused sc u y V M dec (m+1) m)
    (timed:x.pre.time sc=some (o x.pre-o y))
    (max:Small b (3*K)) (words:Room b 3 1 16 L)
    (routes:Dormant.Routes H.main x nn) (before:Chrono.Tint.Model H.main nn (X₀).desk)
    (baseHigh:D+nn*nn≤U.ix (Tab+1)):
    let whole:=linked front back t restoreCode
    let untilPC:=afterFlags (scratchFirst front t++[restoreCode]) t
    ∃ (v:Ctrl F P) (Z Y:File b) (q j:Nat),
      Native.Run C (env C u weights) whole (atPC σ H front.length)
        (.step (state C Y (jump v untilPC))) q ∧
      q≤openingCost t u x k W tx.children.length+2010+400*nn+restoreFee+
        (hitPrice t W+1544+233*R+60*L+23003*nn+409*y.book.cs.length) ∧
      j≤amt ∧ Start whole u (jump v untilPC) (n+j+price t W+hitPrice t W) ∧
      Buffer t S nn W D (tape v) ∧ TripleTable Y V M (m+1) R L K ∧
      Certified Z Y nn x y k R L (plan r δ) ticket.result.spent ∧
      Pool Y sc u x y V M dec (m+1) nn m arg.full ∧
      Scratch.Saved Z.main x k P₀ (wayPoint r δ).2 (wayPoint r δ).1 ∧
      Scratch.Saved Y.main x k P₀ (wayPoint r δ).2 (wayPoint r δ).1 ∧
      Scratch.Alias Y.main X₀ name ∧
      (∀i j,get Y.main .gram 13 i j=get H.main .gram 13 i j) ∧
      (∀i j,get Y.main .gram 28 i j=get H.main .gram 28 i j) ∧
      (∀i,Small b i→D+11*nn≤i→i<D+64*nn→(i<D+60*nn∨D+62*nn≤i)→(tape v).ix i=index σ i) ∧
      D+nn*nn≤(tape v).ix (Tab+1) ∧
      get Z.main .gram 8 14 P₀=(if P₀∈(plan r δ).desk.shelf.rows then 0 else 1):=by
  intro whole untilPC
  let f:=scratchFirst front t
  have stepPC:f.length+1≤n:=(linkedBound front t restoreCode).trans codeFit
  obtain ⟨suffix,_,image⟩:=linkedPieces front back t restoreCode
  have img:whole=f++(restoreCode::suffix):=image
  have pre₀:=pre
  change Start whole u _ n at pre₀
  rw [img] at pre₀
  obtain ⟨v,J,q₀,j,openRun,openBill,ja,start,buffer,ix,field,ins,face,placed,panel,began,cut,
    aux,side,digit,rows,prices,tab,shield,wire,hidden,saved,aliases,coords⟩:=
    openScratch (front:=front) (back:=restoreCode::suffix) (weights:=weights) r a low c dst last arch width sz room
      alive wired tabs ids answers old le pos high shown buf cap model size hp ceil sp live roster his ready dims side
      slots.read (roomAll.down (Nat.le_add_right _ _)) ((Nat.le_succ _).trans stepPC) pre₀ event open₀ book
  rw [←img] at openRun start
  have jMain : ∀i<m+1,get J.main .digit 0 i 0=M i:=by
    intro i h
    unfold WordRAM.get
    rw [digit]
    exact primary i h
  obtain ⟨Z,restoreStep,main,envEq,table⟩:=
    restoreRun J v aux began jMain
      (roomAll.down ((show (scratchFirst front t).length+1≤n from stepPC).trans (by omega)))
  have holds : Began Z.env nn P₀ (wayPoint r δ).2 a₀ R L := envEq.symm ▸ began
  have off : atReg Z.env .old k := by rw [envEq];exact cut
  have port : Continuation sc u x J.main nn V M dec m arg := by
    have p:=rows 13 (c.space.down (by decide)) (by decide) (by decide)
    have h:=rows 28 (c.space.down (by decide)) (by decide) (by decide)
    have o:=slots.photo
    exact ⟨prices,slots.sender,fun i m=>(p _ _).trans (slots.sig i m),
      ⟨⟨fun i m=>(h _ _).trans (o.plus _ m),fun i m=>(h _ _).trans (o.idle _ m),
        fun i m=>(h _ _).trans (o.mark _ m),fun i m _ u v=>(h _ _).trans (o.prev i m _ u v)⟩,
        fun i m=>(h _ _).trans (o.present i m)⟩⟩
  have routesJ:Dormant.Routes J.main x nn:=fun k mk i mi=>
    (rows 15 (c.space.down (by decide)) (by decide) (by decide) _ _).trans (routes k mk i mi)
  have prevJ := Hue.upright before (fun i lo hi=>coords i (by omega) hi)
  have startZ : Start whole u (jump v ((f++[restoreCode]).length)) (n+j+price t W) := by
    have s : Start whole u (pack v (tape v) f.length) (n+j+price t W) := start
    exact Consult.Track.startAt s (Nat.le_refl _)
      ((linkedResume front t restoreCode).le.trans ((show (scratchFirst front t).length+1≤n from stepPC).trans (by omega)))
  obtain ⟨Y,v',q₁,fin,fee,preserve,buf₁,endSt,table₁,cert,pool⟩:=
    finishFlags (front:=f++[restoreCode]) (back:=back) (weights:=weights) r en step ticks tracked src
      event open₀ book line model ins face holds off live (main.symm ▸ port)
      (main.symm ▸ tab) sm table ord ok focus timed max words buffer cap ceil sp
      (main.symm ▸ placed) (main.symm ▸ panel) (main.symm ▸ side) low (main.symm ▸ shield)
      (main.symm ▸ wire) (main.symm ▸ hidden) (main.symm ▸ routesJ) (main.symm ▸ prevJ) paid
      startZ ((show afterFlags (f++[restoreCode]) t≤n from codeFit).trans (by omega))
      (roomAll.down (by omega))
  have saveZ:Scratch.Saved Z.main x k P₀ (wayPoint r δ).2 (wayPoint r δ).1:=main.symm ▸ saved
  have aliasZ:Scratch.Alias Z.main X₀ name:=main.symm ▸ aliases
  obtain ⟨saveY,aliasY⟩:=cert.scratch saveZ aliasZ
  have fromH : ∀p,Small b p→p≠8→p≠27→∀i j,get Z.main .gram p i j=get H.main .gram p i j:=by
    rw [main]
    exact rows
  obtain ⟨gr13,gr28⟩:=cert.earlier fromH
  have lo : 22≤Tab:=by have hh:=StencilQuiet.low t;omega
  have finishIX (i:Nat) (si:Small b i) (l:D+11*nn≤i) (_h:i<D+64*nn)
      (out:i<D+60*nn∨D+62*nn≤i):(tape v').ix i=index σ i :=
    (preserve.fixed _ (.inr (.inr (by omega)))).trans (ix i si (by omega) (by rw [pos];omega))
  have norm : U.ix (Tab+1)≤n := pre.moves.2 (Tab+1)
  have highSlot : Tab+1≤U.ix (Tab+1) := by
    have pos : 1≤nn*nn := Nat.mul_pos (by omega) (by omega)
    omega
  have hiCell:Small b (Tab+1):=roomAll.down ((highSlot.trans norm).trans (by omega))
  have hit : index σ (Tab+1)=U.ix (Tab+1):=shown.keep _ hiCell (.inr (.inr (.inl ⟨by omega,by omega⟩)))
  have highEq : (tape v').ix (Tab+1)=U.ix (Tab+1):=
    (preserve.fixed _ (.inr (.inr (by omega)))).trans
      ((ix _ hiCell (by omega) (by rw [pos];omega)).trans hit)
  have restoreRun' : Native.Run C (env C u weights) whole (state C J (jump v f.length))
      (.step (state C Z (jump v (f++[restoreCode]).length))) restoreFee := by
    rw [linkedResume];exact restoreStep
  exact ⟨v',Z,Y,_,j,openRun.append (restoreRun'.append fin),by omega,ja,endSt,buf₁,table₁,
    cert,pool,saveZ,saveY,aliasY,gr13,gr28,finishIX,highEq.symm ▸ baseHigh,main.symm ▸ side⟩

#print axioms linkedRelease
end WordAudit.Schur
