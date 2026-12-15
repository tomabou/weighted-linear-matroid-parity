import WordReleaseFlags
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


namespace Scratch
open Chrono.Tint.Alumni (vacant vacantE)
open Chrono.Relay.Wing (bankAt recall)
open WordWide (lit)
open WordAudit.Pairs.Build (back linkAt pickLive Gets)

def slot (i:Nat):Expr:=.load .gram (lit 27) (lit 31) (lit i)
def putAt (i:Nat) (t:Expr):WordRAM.Cmd:=.store .gram (lit 27) (lit 31) (lit i) t
def list : Nat→List Expr→WordRAM.Cmd
 | _,[]=>.loop .inner .zero (putAt 0 .zero)
 | i,e::tail=>.both (putAt i e) (list (i+1) tail)

def Written (h:Mem b) (i:Nat) (ys:List Nat):Prop:=
  ∀(j v:Nat),ys[j]?=some v→get h .gram 27 31 (i+j)=v

def Plan (h:Mem b) (ρ:Env b) : List Expr → List Nat → Nat → Prop
 | [],[],_=>True
 | e::es,v::vs,t=>∃n m,n+m≤t ∧
      (∀h',Chrono.Frame h h' 27 31→∃q,Eval h' ρ e v q ∧ q≤n) ∧ Plan h ρ es vs m
 | _,_,_=>False

theorem series {es:List Expr} {ys:List Nat} (cfg:Const ρ)
    (eq:es.length=ys.length) (dim:i+es.length≤8) (old:Chrono.Frame h prior 27 31)
    (z:Plan h ρ es ys v):
    ∃out cost,Exec prior ρ (list i es) out cost ∧ cost≤4+134*es.length+v ∧
      Chrono.Frame h out 27 31 ∧
      (∀l,l<i→get out .gram 27 31 l=get prior .gram 27 31 l) ∧ Written out i ys:=by
  induction es generalizing ys prior i v with
  | nil=>
    cases ys with
    | cons=>simp at eq
    | nil=>exact ⟨prior,4,.loop Eval.zero .start,by simp,old,fun _ _=>rfl,by simp [Written]⟩
  | cons e es ih=>
    cases ys with
    | nil=>simp at eq
    | cons a ys=>
      rw [List.length_cons,List.length_cons] at eq
      rw [List.length_cons] at dim
      obtain ⟨n,m,cap,d,p⟩:=z
      obtain ⟨q,run,le⟩:=d prior old
      let mid:=put prior .gram 27 31 i a
      have wr:Exec prior ρ (putAt i e) mid (55+63+(1+2*i)+q+1):=
        .store (cfg.literal (27:Nat) (by decide)) (cfg.literal (31:Nat) (by decide)) (cfg.literal i (by omega)) run
      obtain ⟨out,cost,go,bd,t,u,done⟩:=ih (v:=m) (i:=i+1) (Nat.succ.inj eq) (by omega)
        (old.put _ _) p
      refine ⟨out,_,.both wr go,by simp only [List.length_cons];omega,t,?_,?_⟩
      · intro l hl
        rw [u _ (by omega),read_put _ _ _ (cfg.space.down (by decide)) (cfg.space.down (by decide))
          (cfg.space.down (by omega)) _ _ _ run.fits,ite_eq_right (by omega)]
      intro j v hit
      cases j with
      | zero=>
        have aeq:a=v:=Option.some.inj hit
        rw [Nat.add_zero,u _ (by omega),read_put _ _ _ (cfg.space.down (by decide)) (cfg.space.down (by decide))
          (cfg.space.down (by omega)) _ _ _ run.fits,ite_eq_left (by simp),aeq]
      | succ j=>
        rw [show i+(j+1)=i+1+j by omega];exact done _ _ hit

def expressions:List Expr:=[
  .load .gram (lit 5) .zero (lit 9),
  Build.back (linkAt (bankAt 2) 0),Build.back (linkAt (bankAt 2) 1),
  .reg .tj,.reg .width,vacantE,.reg .ti,pickLive (bankAt 2) true]

structure Saved (h:Mem b) (x:Sheet F P) (k i p e:Nat):Prop where
  count:get h .gram 27 31 0=x.book.cs.length
  row:get h .gram 27 31 1=(x.book.link k).1
  col:get h .gram 27 31 2=(x.book.link k).2
  sender:get h .gram 27 31 3=i
  endpt:get h .gram 27 31 4=p
  topAt:get h .gram 27 31 5=x.pre.stamp
  start:get h .gram 27 31 6=e
  stalk:get h .gram 27 31 7=x.book.stalk k

theorem Saved.move {h':Mem b} (v:Saved h x k i p e)
    (eq:∀l,get h' .gram 27 31 l=get h .gram 27 31 l):Saved h' x k i p e:=
  ⟨(eq _).trans v.count,(eq _).trans v.row,(eq _).trans v.col,(eq _).trans v.sender,
   (eq _).trans v.endpt,(eq _).trans v.topAt,(eq _).trans v.start,(eq _).trans v.stalk⟩

def scratch:WordRAM.Cmd:=list 0 expressions
theorem intact (f:Chrono.Frame h prior 27 31) (_a:Small b 66) (j:Nat) (sm:Small b j) (ne:j≠27) (l t:Nat):
    get prior .gram j l t=get h .gram j l t:=by
  have v:Small b (WordRAM.idx b l).val:=(WordRAM.idx b l).isLt
  have u:=f.gr j sm _ v (.inl ne) t
  have eq:WordRAM.idx b (WordRAM.idx b l).val=WordRAM.idx b l:=Fin.ext (idx_eq v)
  unfold WordRAM.get at u;rw [eq] at u;exact u

theorem tabs (fr:Chrono.Frame h prior 27 31) (sm:Small b 66) (a:Nest.Tabs h N w):
    Nest.Tabs prior N w:=by
  have f2:=intact fr sm 2 (sm.down (by decide)) (by decide)
  have f7:=intact fr sm 7 (sm.down (by decide)) (by decide)
  exact ⟨⟨fun j m=>(f2 _ _).trans (a.all.first _ m),fun j m=>(f2 _ _).trans (a.all.last _ m),
    fun j m i li=>(f7 _ _).trans (a.all.bits _ m _ li)⟩,a.sides,
    (intact fr sm 5 (sm.down (by decide)) (by decide) _ _).trans a.count,
    fun i j e=>(intact fr sm 14 (sm.down (by decide)) (by decide) _ _).trans (a.key i j e)⟩

theorem predRead {E:Expr} (c:Const ρ) (u:Reads h ρ E ((i+1:Nat):Int)):Reads h ρ (Build.back E) i:=by
  obtain ⟨_,q,r⟩:=u
  have sm:Small b (i+1):=q.fits
  have z:=(Reads.raw q r).added (.reg c.neg) (by
    rw [show ((i+1:Nat):Int)+ -1=i by omega];exact nat_fits (sm.down (by omega)))
  rw [show ((i+1:Nat):Int)+ -1=i by omega] at z
  exact z

theorem active (cfg:Chrono.Trail.Args ρ N e i p) (a:Nest.Tabs h N x.book)
    (r:k∈x.book.cs) (sp:Small b (N+2)) (hidden:get h .gram 8 26 (N+2)=k)
    (live:Chrono.Present h N (axes x.pre)) (safe:∀l∈axes x.pre,l<N):
    ∃out cost,Exec h ρ scratch out cost ∧ cost≤1999+34*N ∧
      Chrono.Frame h out 27 31 ∧ Saved out x k i p e:=by
  have link (h':Mem b) (fr:Chrono.Frame h h' 27 31):
      Reads h' ρ (linkAt (bankAt 2) 0) (dir (x.book.link k).1) ∧
      Reads h' ρ (linkAt (bankAt 2) 1) (dir (x.book.link k).2) ∧
      Reads h' ρ (pickLive (bankAt 2) true) (x.book.stalk k):=by
    have v:=fr.gr 8 (cfg.space.down (by decide)) 26 (cfg.space.down (by decide)) (.inl (by decide))
    have z:=recall cfg.toConst cfg.len sp (d:=2) (by decide) ((v _).trans hidden)
    have m:=tabs fr cfg.space a
    have first:Reads h' ρ (linkAt (bankAt 2) 0) (dir (x.book.link k).1):=by
      rw [←m.all.first _ r]
      exact ⟨_,.load (cfg.literal 2 (by decide)) z zero_read,Nat.le_refl _⟩
    have last:Reads h' ρ (linkAt (bankAt 2) 1) (dir (x.book.link k).2):=by
      rw [←m.all.last _ r]
      exact ⟨_,.load (cfg.literal 2 (by decide)) z (cfg.literal 1 (by decide)),Nat.le_refl _⟩
    have g:Reads h' ρ (.load .gram (lit 7) (bankAt 2) (linkAt (bankAt 2) 0))
        (bit (x.book.sets k (x.book.link k).1)):=by
      obtain ⟨_,q,l⟩:=first
      rw [←m.all.bits _ r _ (a.sides _ r).1]
      exact ⟨_,.load (cfg.literal 7 (by decide)) z q,by change 15+78+_+1≤15+78+load (linkAt (bankAt 2) 0)+1;omega⟩
    refine ⟨first,last,?_⟩
    unfold pickLive
    apply predRead cfg.toConst
    cases on:x.book.sets k (x.book.link k).1 <;>
      simp only [Books.stalk,on,ite_true,Bool.false_eq_true,ite_false] at g ⊢
    · exact g.yes first
    exact g.no (by decide) last
  let ys:List Nat:=[x.book.cs.length,(x.book.link k).1,(x.book.link k).2,i,p,x.pre.stamp,e,x.book.stalk k]
  have go:Plan h ρ expressions ys (920+34*N):=by
    refine ⟨32,888+34*N,by omega,?_,90,798+34*N,by omega,?_,92,706+34*N,by omega,?_,
      1,705+34*N,by omega,?_,1,704+34*N,by omega,?_,4+34*N,700,by omega,?_,
      1,699,by decide,?_,699,0,by decide,?_,True.intro⟩
    · intro h' fr
      rw [←(tabs fr cfg.space a).count]
      exact ⟨_,.load (cfg.literal _ (by decide)) zero_read (cfg.literal _ (by decide)),by decide⟩
    · intro h' fr
      obtain ⟨q,w,lt⟩:=predRead cfg.toConst (link h' fr).1
      exact ⟨q,w,lt.trans (by decide)⟩
    · intro h' fr
      obtain ⟨q,w,lt⟩:=predRead cfg.toConst (link h' fr).2.1
      exact ⟨q,w,lt.trans (by decide)⟩
    · exact fun _ _=>⟨_,var_read cfg.sender,Nat.le_refl _⟩
    · exact fun _ _=>⟨_,var_read cfg.stop,Nat.le_refl _⟩
    · intro h' fr
      exact vacant cfg.toConst cfg.len (fun j hj=>(intact fr cfg.space 8 (cfg.space.down (by decide)) (by decide) 3 j).trans (live j hj)) safe
    · exact fun _ _=>⟨_,var_read cfg.start,Nat.le_refl _⟩
    intro h' fr
    obtain ⟨q,w,lt⟩:=(link h' fr).2.2
    exact ⟨q,w,lt.trans (by decide)⟩
  obtain ⟨out,cost,run,bd,f,_,d⟩:=series (i:=0) cfg.toConst rfl (by decide) Chrono.Frame.id go
  refine ⟨out,cost,run,?_,f,d 0 _ rfl,d 1 _ rfl,d 2 _ rfl,d 3 _ rfl,d 4 _ rfl,d 5 _ rfl,d 6 _ rfl,d 7 _ rfl⟩
  change cost≤4+134*8+_ at bd
  omega
#print axioms series
#print axioms active
end Scratch
end WordAudit.Schur
