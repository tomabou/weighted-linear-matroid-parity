import WordFieldReturnVault
import WordFieldReturnHot
import WordFieldReturnExpose
import WordFieldReturnRelay
import WordFieldReturnCash
import WordAuditPairEvent
import WordAuditBindInitial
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

structure Payload (h:Mem b) (N:Nat) (u:Input F P) (x:Sheet F P) (k d:Nat)
    (t:WordAudit.Tick F P) (g:Birth F P) :Prop where
  roster:Placed h x
  table:Tabs h N x.book
  children:WordAudit.Nest.Output h t.children.reverse
  old:History h x.book N
  ready:Present h N (axes x.pre)
  mixed:tracks h 0 N (Reply.mixed (WordAudit.qtile u x k) d x.pre.line)
  live:Live h N g.desk.s
  side:get h .gram 8 14 g.root=if g.root∈g.desk.shelf.rows then 0 else 1

theorem shifted (sm:Small b 66) (f:Frame h out 8 j) (p:Placed h x):Placed out x:=by
  have eq (w:Nat) (m:w≤2):=f.gr 14 (sm.down (by decide)) w (sm.down (by omega)) (.inl (by decide))
  exact ⟨fun i mi=>(eq 0 (by decide) _).trans (p.left i mi),
    fun i mi=>(eq 1 (by decide) _).trans (p.right i mi),
    fun i mi=>(eq 2 (by decide) _).trans (p.keys i mi),
    (f.gr 5 (sm.down (by decide)) 0 small_zero (.inl (by decide)) 9).trans p.count⟩

def adjust:List Code:=[.execute false (Chrono.set 0),.execute false Scatter.repair]

theorem liftAt (front tail:List Code) (room:Small b (front.length+1))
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
        pay.old.bound⟩,?_⟩,rfl,rfl,?_,fun a ne=>(e.other _ ne).trans (f.other _ ne),kept⟩
  · intro i mi;exact (e.gr 8 sz₈ 3 (s.down (by decide)) (.inr (by decide)) i).trans (pr' i mi)
  exact (e.gr 8 sz₈ 14 (s.down (by decide)) (.inr (by decide)) g.root).trans
    ((fixed 14 (by decide) (by decide) _).trans pay.side)

#print axioms liftAt
def enter:List Code:=resume++collect++adjust++recover

theorem enterAt (front tail:List Code) (room:Small b (front.length+17))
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
  obtain ⟨Z,q,r₃,c₃,pl,panel,hz,u₃,mem,ot,fr⟩:=liftAt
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
    u₄.trans (u₃.trans (u₂.trans u₁)),?_,?_,?_⟩
  · rw [m₄];exact pl
  · rw [m₄];exact panel
  · rw [m₄];exact mem
  · rw [m₄,←m₂];exact ot
  rw [m₄,←m₂];exact fr
#print axioms enterAt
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



open WordOrbit.Address (axes)
open ParityUnits
open Chrono
variable {ac:Ready sc u x} {de ed:PortLedger.Record} {bill:Bill} {y:Sheet F P}

local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log

open Chrono.Relay.Wing (SavedDims Payload)
open Salary.Roster.Journal (Placed)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open Chrono.Relay (Live)
open PortController (grand)
variable {R L i:Nat} {M₀ M₁ M₂ prior:Mem b} {birth:Birth F P}

/-- The receiver never touches the packed label table. On its own pages,
  the live rows and children agenda are framed independently from the
  temporary cells used for hidden values. -/
theorem provision (sm:Small b 66)
    (roster:Placed prior x) (old:History prior x.book N) (ready:Chrono.Present prior N (axes x.pre))
    (dims:SavedDims prior R L i)
    (side:get prior .gram 8 14 birth.root=if birth.root∈birth.desk.shelf.rows then 0 else 1)
    (live:Live h N birth.desk.s)
    (alt:∀r,r≠.gram→M₂ r=prior r)
    (keep:∀x,Small b x→∀y,Small b y→(x≠8 ∨ y<22)→∀i,get M₂ .gram x y i=get prior .gram x y i)
    (pack:Build.Pack M₂ N u x k tx name)
    (f:Frame M₂ M₀) (stash:Build.Hidden M₀ N g (grand u) k)
    (res:Reply.Residue M₀ M₁ X₀ Q) (mix:tracks M₁ 0 N (mixed Q g X₀))
    (delta:Chrono.Tint.Entry.Delta M₁ h):
    Payload h N u x k g tx birth ∧ SavedDims h R L i ∧ Build.Hidden h N g (grand u) k ∧
    (∀a,a≠.gram→h a=prior a) ∧
    ∀p,Small b p→p≠8→∀j l,get h .gram p j l=get prior .gram p j l:=by
  have rows (p:Nat) (sp:Small b p) (ne:p≠8) (j l:Nat):get h .gram p j l=get prior .gram p j l:=by
    have ss:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
    have v:WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j:=Fin.ext (idx_eq ss)
    have z:=(delta.gr _ sp _ ss (.inl ne) l).trans
      ((res.cells _ sp _ ss (.inl ne) l).trans
        ((f.block _ sp _ ss (.inl ne) l).trans (keep _ sp _ ss (.inl ne) l)))
    unfold WordRAM.get at z;rw [v] at z;exact z
  have copy (p:Nat) (sp:Small b p) (ne:p≠8) (j:Nat) (sj:Small b j) (l:Nat):
      get h .gram p j l=get M₂ .gram p j l:=
    (delta.gr _ sp _ sj (.inl ne) l).trans
      ((res.cells _ sp _ sj (.inl ne) l).trans (f.block _ sp _ sj (.inl ne) l))
  have slot (v:Nat) (sv:v≤26) (skip:v≠4 ∧ v≠11 ∧ v≠19 ∧ v≠10) (l:Nat):get h .gram 8 v l=get M₀ .gram 8 v l:=
    (delta.gr 8 (sm.down (by decide)) v (sm.down (by omega)) (.inr (by omega)) l).trans
      (res.cells 8 (sm.down (by decide)) v (sm.down (by omega)) (.inr (by omega)) l)
  have stage (v:Nat) (sv:v=23 ∨ v=24 ∨ v=3 ∨ v=14) (l:Nat):get h .gram 8 v l=get M₂ .gram 8 v l:=
    (slot v (by omega) (by omega) l).trans
      (f.block 8 (sm.down (by decide)) v (sm.down (by omega)) (.inr (by omega)) l)
  have survive (v:Nat) (sv:v=3 ∨ v=14) (l:Nat):get h .gram 8 v l=get prior .gram 8 v l:=
    (stage v (by omega) l).trans (keep 8 (sm.down (by decide)) v (sm.down (by omega)) (.inr (by omega)) l)
  have at14:=rows 14 (sm.down (by decide)) (by decide)
  have at2:=rows 2 (sm.down (by decide)) (by decide)
  have at29:=rows 29 (sm.down (by decide)) (by decide)
  have c2:=copy 2 (sm.down (by decide)) (by decide)
  have c7:=copy 7 (sm.down (by decide)) (by decide)
  have hid:=slot 26 (by decide) (by decide)
  have tab:=pack.clock
  have clk:Nest.Tabs h N x.book:=⟨
    ⟨fun j m=>(c2 j (tab.sm m) 0).trans (tab.all.first _ m),
      fun j m=>(c2 j (tab.sm m) 1).trans (tab.all.last _ m),
      fun j m i a=>(c7 j (tab.sm m) _).trans (tab.all.bits _ m i a)⟩,tab.sides,
    (copy 5 (sm.down (by decide)) (by decide) 0 small_zero _).trans tab.count,
    fun a j e=>(copy 14 (sm.down (by decide)) (by decide) 2 (sm.down (by decide)) _).trans (tab.key a j e)⟩
  exact ⟨⟨⟨fun _ m=>(at14 _ _).trans (roster.left _ m),fun _ m=>(at14 _ _).trans (roster.right _ m),
      fun _ m=>(at14 _ _).trans (roster.keys _ m),
      (rows 5 (sm.down (by decide)) (by decide) _ _).trans roster.count⟩,clk,
    ⟨(stage 24 (by decide) _).trans pack.stack.count,
      fun _ _ m=>(stage 23 (by decide) _).trans (pack.stack.values _ _ m)⟩,
    ⟨fun _ m=>(at2 _ _).trans (old.left _ m),fun _ m=>(at2 _ _).trans (old.right _ m),old.bound⟩,
    fun _ m=>(survive 3 (by decide) _).trans (ready _ m),
    fun _ m=>(delta.gr 8 (sm.down (by decide)) 0 small_zero (.inr (by decide)) _).trans (mix _ m),
    live,(survive 14 (by decide) _).trans side⟩,
    ⟨(at29 _ _).trans dims.first,(at29 _ _).trans dims.next,(at29 _ _).trans dims.last⟩,
    ⟨(hid _).trans stash.off,(hid _).trans stash.size,(hid _).trans stash.rem⟩,
    fun r e=>(delta.other r e).trans ((res.other r e).trans ((f.other r e).trans (alt r e))),rows⟩

#print axioms provision
end WordAudit.Schur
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



open WordOrbit.Address (axes)
open ParityUnits
open Chrono
variable {ac:Ready sc u x} {de ed:PortLedger.Record} {bill:Bill} {y:Sheet F P}

local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log

/-- A Debit allows fresh labels chosen by the witness. Here we recover the
  *specific* labels chosen by the deterministic interpreter, using the
  equality of the executed step, not an unstated uniqueness hypothesis. -/
theorem authentic (r:Realized sc u x k tx) (en:Enabled t sc u x)
    (step:Debit ac de y ed bill) (ticks:bill.ticks=1)
    (issued:Issued u x bill de ed tx) (key:tx.key=some (k,δ)) (src:ac.step=some y):
    RoundState.Trigger r.pre.state δ ∧
    ∃q,RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k q ∧
       y.line=q.result.front ∧ y.book=q.result.book:=by
  obtain ⟨_,_,_,_,_,_,evt,_⟩:=Foreign.Weave.actualKey step issued key r
  obtain ⟨idle,no,_,_⟩:=Clock.Bind.cleared en step ticks
  have sel:x.book.winner (X₀).desk (X₀).mark=some k ∧ x.pre.cap=some (δ+δ):=by
    rcases issued.origin with ⟨rfl,_⟩|⟨l,d,rfl,_,won,tied,_⟩
    · contradiction
    cases Option.some.inj key
    exact ⟨won,tied⟩
  obtain ⟨k',q,old⟩:=r.pre.state.releaseFresh rfl evt.closed evt.timed evt.pos sel.2
    (RoundState.freshQueue X₀)
  have eq:=Option.some.inj (old.selected.symm.trans sel.1)
  subst k'
  rw [ac.stepClosed idle (ac.silence idle no) evt.timed] at src
  have e:(ac.before (ac.silence idle no)).take δ=some q:=old.cash
  rw [Ready.apply,ite_eq_left sel.2,e,Option.map_some] at src
  cases Option.some.inj src
  exact ⟨evt,q,old,rfl,rfl⟩

noncomputable def wayPoint (r:Realized sc u x k tx) (δ:ParityPrice.Lex P):Nat×Nat:=
  BoardCalendar.orient (r.pre.state.mounted.st.shiftBoard δ) k P₀ G₀ J₀ r.sites.mem

noncomputable def plan (r:Realized sc u x k tx) (δ:ParityPrice.Lex P):Birth F P:=
  let B:=r.pre.state.mounted.st.shiftBoard δ
  let pool:=Station.splitPool u x.book k x.routes
  let p:=(wayPoint r δ).2
  let xs:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
  let cells:=Station.dictionary X₀ x.book k Q pool
  let Z:=(((s₀).before B δ).openArm B k r.sites.mem δ Q pool P₀ p xs).shade cells
  ⟨Z.desk,conduit P₀ xs,a₀,a₀+1,P₀⟩

theorem planned (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (live:∀i∈axes x.pre,i<N) (book:y.book=ticket.result.book):
    let birth:=plan r δ
    (ticket.result.spent=true→Patch x.book y.book (some k) (some birth)) ∧
    (ticket.result.spent=false→Patch (F:=F) x.book y.book (some k) none) ∧
    Scatter.goal u x k (s₀).offset (Scatter.remain u x k)=number birth.desk ∧
    ∃U:Units birth.desk.s.g Nat,Double.Valid N birth U ∧ Fork U P₀ (wayPoint r δ).2 birth.fork:=by
  intro birth
  have same:(s₀).desk=(X₀).desk:=rfl
  let st:=r.pre.state.mounted.st
  let B:=st.shiftBoard δ
  let pool₀:=Station.splitPool u x.book k x.routes
  let pair:=wayPoint r δ
  let xs₀:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q pool₀
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade ((s₀).before B δ) B k G₀ P₀ r.sites.mem sc δ Q pool₀ pair.1 pair.2
      xs₀ cells₀ G₁ a₀ (a₀+1) ticket.result.front.desk.s:=old.releasedCascade event same
  obtain ⟨perm,matchRows⟩:=Scatter.agreement r same hand.paid
  obtain ⟨opened,tree⟩:=old.openedFork event same
  have order:birth.desk.shelf.axes.Perm (Scatter.remain u x k):=perm
  have facts:=settledPatch r old
  rw [book]
  refine ⟨facts.2.1,facts.2.2,matchRows,opened.family,⟨rfl,fun _ a=>opened.live a,?_⟩,tree⟩
  intro i h
  exact live i (Scatter.away r (order.mem_iff.mp h)).1

#print axioms authentic
#print axioms planned
end WordAudit.Schur
