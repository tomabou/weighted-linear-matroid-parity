import WordReleasePrepared
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat → Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open Ordinary
open WordOrbit.Address (axes)
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}

open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRelative.Source WordOrbit.Stamp.Color
open Tint.Return.Inactive (preserve)
variable {rd:Ready sc u x} {bill:Bill} {D E:PortLedger.Record}


open Salary.Roster.Journal (Shield Placed Settings moduleCode issue)
open Reopen
open PortBill (physical)
open WordBootAuxCPU (atPC)
open ParityUnits WordOrbit.Stamp.Arm
variable {T:TensorBlocks.Table}


namespace Wing
open Salary.Roster.Journal (Keyed keyAt lossWord except)
open WordBootGate (save ownEnv)
variable {R L:Nat} {H A:File b} {rel:Bool}
variable {U:Units g.desk.s.g Nat}


open WordAudit.Pairs
open WordAudit.Nest (Tabs Output)

open Tint (number)
variable {v v₀:Nat} {t₀:WordAudit.Tick F P}

theorem liftReadyFlags (front tail:List Code) (room:Small b (front.length+1))
    (pay:Payload H.main (2*n) u x k d t₀ g)
    (a:Setup H.env (2*n) i j v R L d k u)
    (r:Realized sc u x k t₀)
    (sz:Small b (d+grand u)) (width:∀j∈t₀.children,Small b (d+(grand u+j)+1))
    (eq:Scatter.goal u x k d (Scatter.remain u x k)=number g.desk):
    ∃Y q, Run codec I (front++adjust++tail) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+2))) q ∧
      q≤86+n*(624+4800*t₀.children.length) ∧
      Placed Y.main x ∧ Panel Y.main (2*n) u x.book (some k) g ∧
      Y.env=H.env ∧ Y.aux=H.aux ∧
      (get Y.main .gram 8 14 g.root=if g.root∈g.desk.shelf.rows then 0 else 1) ∧
      (∀w,w=19 ∨ w=26 ∨ w=22 ∨ (14≤w ∧ w≤17) → ∀i,get Y.main .gram 8 w i=get H.main .gram 8 w i) ∧
      (∀a,a≠.gram→Y.main a=H.main a) ∧
      ∀p,Small b p→p≠8→∀j l,get Y.main .gram p j l=get H.main .gram p j l:=by
  let pr:=front++adjust++tail
  have entry (t:Nat) (mt:t<2):Native.fetch pr (go σ (front.length+t))=adjust.getD t (.ordinary .abort):=by
    simp only [Native.fetch,go,idx_eq (room.down (show front.length+t≤front.length+1 by omega))]
    exact WordBootCell.embedded front adjust tail t mt
  have next (t:Nat) (mt:t<2):Ordinary.next (go σ (front.length+t))=go σ (front.length+t+1):=by
    simp only [Ordinary.next,go,idx_eq (room.down (show front.length+t≤front.length+1 by omega))]
  have size:=a.lim.small
  have lab:∀j∈x.book.cs,Small b j:=fun _ hj=>pay.table.sm hj
  obtain ⟨h₁,r₁,his,idx,f,pr'⟩:=detachAt (codec:=codec) (I:=I) r.pre a.toConst a.removed
    pay.table.all pay.ready r.sites.mem lab size pay.old (entry 0 (by decide))
  have s:=a.space
  have tabs:Tabs h₁ (2*n) x.book:=⟨idx,pay.table.sides,
    (f.gr 5 (s.down (by decide)) 0 small_zero (.inl (by decide)) 9).trans pay.table.count,
    fun i j hit=>(f.gr 14 (s.down (by decide)) 2 (s.down (by decide))
      (.inl (by decide)) i).trans (pay.table.key i j hit)⟩
  have fixed (w:Nat) (sw:w≤24) (ne:w≠3):=
    f.gr 8 (s.down (by decide)) w (s.down (by omega)) (.inr ne)
  have stack:WordAudit.Nest.Output h₁ t₀.children.reverse:=⟨(fixed 24 (by decide) (by decide) _).trans pay.children.count,
    fun i j m=>(fixed 23 (by decide) (by decide) _).trans (pay.children.values i j m)⟩
  have cur:tracks h₁ 0 (2*n) (Reply.mixed (WordAudit.qtile u x k) d x.pre.line):=fun i mi=>
    (fixed 0 (by decide) (by decide) _).trans (pay.mixed i mi)
  have model:=Scatter.actual r tabs stack size sz width pr' cur
  obtain ⟨h₂,q,go₂,le,e,hit⟩:=Scatter.native model a.toParams r
  rw [eq] at hit
  let Y:File b:={H with main:=h₂}
  have r₂:Run codec I pr ⟨go σ (front.length+1),{H with main:=h₁}⟩
      (.step ⟨Ordinary.next (go σ (front.length+1)),Y⟩) (q+1):=by
    apply Run.one
    unfold Native.Tick
    rw [entry 1 (by decide)]
    exact .execute go₂
  rw [next 0 (by decide)] at r₁
  rw [next 1 (by decide)] at r₂
  have sz₈:=s.down (show 8≤66 by decide)
  have kept (p:Nat) (sp:Small b p) (ne:p≠8) (j l:Nat):get h₂ .gram p j l=get H.main .gram p j l:=by
    have ss:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
    have z:=(e.gr _ sp _ ss (.inl ne) l).trans (f.gr _ sp _ ss (.inl ne) l)
    have v:WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j:=Fin.ext (idx_eq ss)
    unfold get at z;rw [v] at z;exact z
  have eq₁:=kept 2 (s.down (by decide)) (by decide)
  have law:624+4800*t₀.children.length=2*Scatter.rate t₀.children.length+4:=by unfold Scatter.rate;omega
  rw [law]
  refine ⟨Y,_,r₁.append r₂,by omega,shifted s e (shifted s f pay.roster),
    ⟨hit,maintained (maintained pay.live sz₈ f (by decide)) sz₈ e (by decide),
      idx.keep e lab sz₈ (by decide),
      ⟨fun j mj=>(eq₁ _ _).trans (pay.old.left _ mj),fun j mj=>(eq₁ _ _).trans (pay.old.right _ mj),
        pay.old.bound⟩,?_⟩,rfl,rfl,?_,?_,fun a ne=>(e.other _ ne).trans (f.other _ ne),kept⟩
  · intro i mi;exact (e.gr 8 sz₈ 3 (s.down (by decide)) (.inr (by decide)) i).trans (pr' i mi)
  · exact (e.gr 8 sz₈ 14 (s.down (by decide)) (.inr (by decide)) g.root).trans
      ((fixed 14 (by decide) (by decide) _).trans pay.side)
  intro w hw i
  exact (e.gr 8 sz₈ w (s.down (by omega)) (.inr (by omega)) i).trans
    (f.gr 8 sz₈ w (s.down (by omega)) (.inr (by omega)) i)

#print axioms liftReadyFlags


theorem enterReadyFlags (front tail:List Code) (room:Small b (front.length+17))
    (pay:Payload H.main (2*n) u x k d t₀ g)
    (args:Trail.Args H.env (2*n) v i j)
    (bank:SavedDims H.main R L v₀)
    (stash:Build.Hidden H.main (2*n) d (grand u) k)
    (cover:∀e∈axes x.pre,e<2*n)
    (r:Realized sc u x k t₀)
    (sn:Small b (2*n+2)) (sz:Small b (d+grand u))
    (width:∀j∈t₀.children,Small b (d+(grand u+j)+1))
    (eq:Scatter.goal u x k d (Scatter.remain u x k)=number g.desk):
    ∃Y q, Run codec I (front++enter++tail) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+18))) q ∧
      q≤563+34*(2*n)+n*(624+4800*t₀.children.length) ∧
      Placed Y.main x ∧ Panel Y.main (2*n) u x.book (some k) g ∧
      Began Y.env (2*n) i j (Desk.spare (axes x.pre)) R L ∧ atReg Y.env .old k ∧
      Y.aux=H.aux ∧
      (get Y.main .gram 8 14 g.root=if g.root∈g.desk.shelf.rows then 0 else 1) ∧
      (∀w,w=19 ∨ w=26 ∨ w=22 ∨ (14≤w ∧ w≤17) → ∀i,get Y.main .gram 8 w i=get H.main .gram 8 w i) ∧
      (∀a,a≠.gram→Y.main a=H.main a) ∧
      ∀p,Small b p→p≠8→∀j l,get Y.main .gram p j l=get H.main .gram p j l:=by
  let f:=front++resume
  let f₂:=f++collect
  let f₃:=f₂++adjust
  have l:f.length=front.length+6:=by unfold f;rw [List.length_append];rfl
  have l₂:f₂.length=front.length+13:=by unfold f₂;rw [List.length_append,l];rfl
  have l₃:f₃.length=front.length+15:=by unfold f₃;rw [List.length_append,l₂];rfl
  obtain ⟨B,j₀,r₁,c₁,m₁,u₁,c,bl,wi,le,ri,stem,tip,sz₁⟩:=resumeAt
    (codec:=codec) (I:=I) (σ:=σ) front (collect++adjust++recover++tail)
    (room.down (by omega)) args pay.ready cover bank
  have ready:Began B.env (2*n) i j (Desk.spare (axes x.pre)) R L:=⟨c,wi,le,ri,stem,tip,bl,sz₁⟩
  obtain ⟨J,r₂,m₂,u₂,a⟩:=collectAt (codec:=codec) (I:=I) (σ:=σ) (H:=B) (u:=u) (d:=d) (k:=k)
    f (adjust++recover++tail) (room.down (by omega)) ready sn (by rw [m₁];exact stash)
  rw [m₁] at m₂
  obtain ⟨Z,q,r₃,c₃,pl,panel,hz,u₃,mem,ret,ot,fr⟩:=liftReadyFlags
    (codec:=codec) (I:=I) (σ:=σ) (H:=J) (g:=g)
    f₂ (recover++tail) (room.down (by omega)) (by rw [m₂];exact pay) a r sz width eq
  obtain ⟨Y,r₄,m₄,u₄,beg,lost⟩:=recoverAt (codec:=codec) (I:=I) (σ:=σ)
    (H:=Z) (u:=u) (d:=d) (k:=k) (N:=2*n) (i:=i) (j:=j) (v:=Desk.spare (axes x.pre)) (R:=R) (L:=L)
    f₃ tail (room.down (by omega)) (by rw [hz];exact a)
  rw [l] at r₂
  rw [l₂] at r₃
  rw [l₃] at r₄
  simp only [enter,f₃,f₂,f,List.append_assoc] at r₁ r₂ r₃ r₄ ⊢
  refine ⟨Y,_,r₁.append (r₂.append (r₃.append r₄)),by omega,?_,?_,beg,lost,
    u₄.trans (u₃.trans (u₂.trans u₁)),?_,?_,?_,?_⟩
  · rw [m₄];exact pl
  · rw [m₄];exact panel
  · rw [m₄];exact mem
  · rw [m₄,←m₂];exact ret
  · rw [m₄,←m₂];exact ot
  rw [m₄,←m₂];exact fr
#print axioms enterReadyFlags
end Wing
end Relay
end WordRAM.Native.Low32.Chrono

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

open WordAudit.Pairs.Build (Arms)
open WordAudit.Foreign.Weave (response)
open PortController (grand)
local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log
local notation "Gx" => firstGate front t
local notation "GS" => firstGate front t++back
variable {i:Nat}

theorem raisedReadyFlags (front tail:List Native.Code) (pc:Small b (front.length+17))
    (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket) (book:y.book=ticket.result.book)
    (shield:Nest.Axis H.main nn (Nest.shield x.book k x.book.cs))
    (priorWire:Wired H.main (plan r δ).desk.s)
    (st:Payload H.main nn u x k (s₀).offset tx (plan r δ))
    (args:Chrono.Trail.Args H.env nn (wayPoint r δ).1 P₀ (wayPoint r δ).2)
    (dims:SavedDims H.main R L i)
    (stash:Build.Hidden H.main nn (s₀).offset (PortController.grand u) k)
    (live:∀i∈axes x.pre,i<nn)
    (sp:Small b (nn+2)) (sz:Small b ((s₀).offset+PortController.grand u))
    (width:∀j∈tx.children,Small b ((s₀).offset+(PortController.grand u+j)+1))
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
      Priced sc u x Y.main V M dec m arg ∧
      Nest.Tabs Y.main nn x.book ∧ Nest.Axis Y.main nn (Nest.shield x.book k x.book.cs) ∧
      Wired Y.main (plan r δ).desk.s ∧ Build.Hidden Y.main nn (s₀).offset (grand u) k ∧
      ∀j,14≤j→j≤17→∀i,get Y.main .gram 8 j i=get H.main .gram 8 j i:=by
  obtain ⟨_,_,agree,_⟩:=planned r event old live book
  have two:nn=2*(32*u.n):=by unfold PortBill.physical;omega
  have att:=Chrono.Relay.Wing.enterReadyFlags (codec:=C) (I:=I) (σ:=σ) (H:=H) (u:=u) (x:=x) (k:=k) (n:=32*u.n)
    (i:=P₀) (j:=(wayPoint r δ).2) (d:=(s₀).offset) (v:=(wayPoint r δ).1) (R:=R) (L:=L)
    (v₀:=i) (t₀:=tx) (g:=plan r δ) (sc:=sc) front tail pc
  rw [←two] at att
  obtain ⟨Y,c,run,le,z,panel,beg,lost,aux,side,ret,alt,keep⟩:=
    att st args dims stash live r sp sz width agree
  have dg:=alt _ (by decide:WordRAM.Bank.digit≠.gram)
  have wire:Wired Y.main (plan r δ).desk.s:=by
    intro i hi;unfold Chrono.Tint.Entry.view;rw [ret 19 (.inl rfl)];exact priorWire i hi
  have h:=ret 26 (.inr (.inl rfl))
  exact ⟨Y,c,run,le,z,panel,beg,lost,aux,side,dg,keep,
    slots.transfer (keep 13 (beg.space.down (by decide)) (by decide)),
    moveTabs beg.space st.table keep,fun l m=>(ret 22 (.inr (.inr (.inl rfl))) _).trans (shield l m),wire,⟨(h _).trans stash.off,(h _).trans stash.size,(h _).trans stash.rem⟩,
      fun j l u=>ret j (by omega)⟩
#print axioms raisedReadyFlags
theorem openReadyFlags (r:Realized sc u x k tx) (a:Aim H.main X₀ name nn)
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
    (slots:Priced sc u x H.main V M dec m arg)
    (space:Small b (n+amt+price t W)) (fit:(Gx).length≤n)
    (pre:Start (GS) u (pack ctrl U ((stagedAt (inside front)).length+24)) n)
    (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket) (book:y.book=ticket.result.book):
    ∃ (v:Ctrl F P) (Y:File b) (q₀ j:Nat),
      Native.Run C (env C u weights) (GS) (atPC σ H front.length)
        (.step (state C Y (jump v (Gx).length))) q₀ ∧
      q₀≤openingCost t u x k W tx.children.length ∧ j≤amt ∧
      Start (GS) u (jump v (Gx).length) (n+j+price t W) ∧ Buffer t S nn W D (tape v) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→v.index i=index σ i) ∧
      (∀i,3≤i→i<v.index 2→v.field i=U.mem i) ∧ Inputs (tape v) X₀ x.book k name ∧
      pick (v.index 21) G₀ J₀=wayPoint r δ ∧
      Placed Y.main x ∧ Panel Y.main nn u x.book (some k) (plan r δ) ∧
      Began Y.env nn P₀ (wayPoint r δ).2 a₀ R L ∧ atReg Y.env .old k ∧
      Y.aux=H.aux ∧
      (get Y.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1) ∧
      Y.main .digit=H.main .digit ∧
      (∀p,Small b p→p≠8→∀j l,get Y.main .gram p j l=get H.main .gram p j l) ∧
      Priced sc u x Y.main V M dec m arg ∧
      Nest.Tabs Y.main nn x.book ∧ Nest.Axis Y.main nn (Nest.shield x.book k x.book.cs) ∧
      Wired Y.main (plan r δ).desk.s ∧ Build.Hidden Y.main nn (s₀).offset (grand u) k ∧
      ∀j,14≤j→j≤17→∀i,get Y.main .gram 8 j i=get H.main .gram 8 j i:=by
  have pc:(receiving front t).length+18≤n:=by rw [←firstLength];exact fit
  have edge:endAt (stagedAt (inside front)) t≤n:=by rw [←receivedLength];omega
  have all:(GS)=receiver (stagedAt (inside front)) (enter++back) t:=by
    unfold firstGate;rw [List.append_assoc,receivedPlace]
  rw [all] at pre
  obtain ⟨_,v,J,c₀,j,run,cost,jm,done,buf',r₁,r₂,args,aux,inputs,pick₀,post,priorWire,M₀,M₁,M₂,
    alt,keep,pkt,f,stash,res,cur,delta⟩:=writtenLiveFlag (front:=front) (back:=enter++back)
    (weights:=weights) r a low c dst last arch width sz room alive wired tabs ids answers old le pos high
    shown buf cap model size hp ceil space edge pre rfl event open₀
  rw [←all,←receivedLength] at run done
  have newSide:get H.main .gram 8 14 (plan r δ).root=
      if (plan r δ).root∈(plan r δ).desk.shelf.rows then 0 else 1:=by
    change get H.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1
    simpa only [priorSide r event open₀] using side
  obtain ⟨pay,dim,hidden,oth,save⟩:=provision c.space roster his ready dims newSide post
    alt keep pkt f stash res cur delta
  have shade:Nest.Axis J.main nn (Nest.shield x.book k x.book.cs):=by
    intro l m
    have u:=c.space.down (show 8≤66 by decide)
    have z:=c.space.down (show 22≤66 by decide)
    rw [delta.gr 8 u 22 z (by decide),res.cells 8 u 22 z (by decide),f.block 8 u 22 z (by decide)]
    exact pkt.flags _ m
  have dig:=oth _ (by decide:WordRAM.Bank.digit≠.gram)
  let τ:=lower b C (jump v (receiving front t).length)
  obtain ⟨Y,cost₁,path,lim,placed,panel,beg,lost,aux₁,side₁,digit,rows,pr,unsigned,shield,wire,hid,extra⟩:=
    raisedReadyFlags (C:=C) (I:=env C u weights) (σ:=τ) (receiving front t) back (space.down (by omega))
      r event open₀ book shade priorWire pay args dim hidden live sp sz room
      (slots.transfer (save 13 (c.space.down (by decide)) (by decide)))
  rw [←firstLength] at path
  have start:Start (GS) u (jump v (Gx).length) (n+j+price t W):=
    ⟨⟨by change (Gx).length≤_;omega,done.moves.2⟩,done.prog,done.rows,done.pairs,done.columns⟩
  refine ⟨v,Y,_,j,run.append path,by unfold openingCost;omega,jm,start,buf',r₁,r₂,inputs,
    pick₀,placed,panel,beg,lost,aux₁.trans aux,side₁,digit.trans dig,
    fun p sm ne a i=>(rows p sm ne a i).trans (save p sm ne a i),pr,unsigned,shield,wire,hid,?_⟩
  intro t lt gt i
  have u:=c.space.down (show 8≤66 by decide)
  have z:=c.space.down (show t≤66 by omega)
  rw [extra _ lt gt,delta.gr 8 u t z (by omega),res.cells 8 u t z (by omega),f.block 8 u t z (by omega)]
  exact keep 8 u t z (by omega) i
#print axioms openReadyFlags
end WordAudit.Schur
