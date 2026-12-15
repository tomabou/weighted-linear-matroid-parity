import WordFieldCapSource
import WordFieldDirectMeter
import WordFieldCapCarry
import WordGiftPads
import WordGaugeStamp
import WordFieldCapKeep
import WordFieldRange
import WordClockCapFund
import WordFieldRosterSides
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)




open FieldCPU.Gift.Restore (Pads Entry)
open Consult.Roster (Slots)
open Gather (desc)
variable {Q:Slots} {lhs rhs:Nat→Nat} {rows:Nat}


open Bias.Account (Ledger Seen)

/-- Physical high-row selector read by the cap collector. -/
def fetchTag (h:Mem b) (d i:Nat) := (get h .gram 13 (i+1) d).toNat

theorem tag {X:ParityPrice.Lex P} (z:Seen file sc u V M dec rows i d X) :
    get file.main .gram 13 (i+1) d=fetchTag file.main d i ∧
    Label sc (Ground u) V M dec rows (fetchTag file.main d i) X:=by
  obtain ⟨j,e,p⟩:=z
  unfold fetchTag
  rw [e,Int.toNat_natCast]
  exact ⟨rfl,p⟩

theorem fromLedger (en:Enabled T sc u x) (a:Ready sc u x) (tr:Tracked u x D)
    (ord:Placed file.main x) (view:Model file.main (physical u.n) x.line.desk)
    (block:tracks file.main 0 (physical u.n) (number x.line.desk))
    (mask:Chrono.Index file.main (physical u.n) x.book)
    (z:Ledger file sc u x V M dec rows []) (e:Direct V M lhs rhs rows m) :
    Supply file.main (physical u.n) x (fetchTag file.main 1) (fetchTag file.main 0) ∧
    Accounts sc u x (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
      dec m (fetchTag file.main 1) (fetchTag file.main 0) ∧
    ∀i,role x i=.plus→
      Label sc (Ground u) (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
        dec m (fetchTag file.main 2 i) (ParityPrice.half sc (Raw.offset x i)) := by
  have lim:=WordSize.tickets a tr
  have size:2*grand u≤physical u.n:=by have:=(WordAudit.sizes en.legal).2.1;omega
  refine ⟨⟨ord,view,block,mask,(Packed.high en.legal en.reached).2,
    fun k mk=>((Stamp.capacity en.legal en.reached).2 k mk).1,lim.trans size,
    fun i _ p=>(tag (z.send i p (by simp)).1).1,fun k mk=>(tag (z.price k mk)).1⟩,⟨?_,?_⟩,?_⟩
  · intro i _ p
    have t:=(tag (z.send i p (by simp)).1).2
    exact e.read t.toResident t.pos
  · intro k mk
    have t:=(tag (z.price k mk)).2
    exact e.read t.toResident t.pos
  intro i p
  have t:=(tag (z.send i p (by simp)).2).2
  exact e.read t.toResident t.pos

theorem onTable (en:Enabled T sc u x) (a:Ready sc u x) (tr:Tracked u x D)
    (ord:Placed file.main x) (view:Model file.main (physical u.n) x.line.desk)
    (block:tracks file.main 0 (physical u.n) (number x.line.desk))
    (mask:Chrono.Index file.main (physical u.n) x.book)
    (z:Ledger file sc u x V M dec rows []) (zero:V 0=fun _=>0) (main:M 0=0)
    (L:Lines b pc Virtual.Direct.body prog) (pos:σ.pc.val=pc)
    (p:TripleTable file V M rows r w₀ K) (hit:atReg file.env .hit rows)
    (room:Small b 8) (nz:0<rows) :
    ∃Y,Run C I prog ⟨σ,file⟩ (.step ⟨go σ (pc+4),Y⟩) (172+26*rows) ∧
      Virtual.StateOf Y V M rows r w₀ K id (fun _=>0) rows ∧
      atReg Y.env .hit rows ∧ Y.main .gram=file.main .gram ∧ Y.aux .gram=file.aux .gram ∧
      (∀a,a≠.old→a≠.terms→Y.env a=file.env a) ∧
      Supply Y.main (physical u.n) x (fetchTag file.main 1) (fetchTag file.main 0) ∧
      Accounts sc u x (Virtual.vector V id (fun _=>0)) (Virtual.prices M id (fun _=>0))
        dec rows (fetchTag file.main 1) (fetchTag file.main 0) := by
  obtain ⟨Y,run,st,h,g,a',env⟩:=Virtual.Direct.execute (C:=C) (I:=I) L pos p hit room nz
  have dir₀:Direct V M id (fun _=>0) rows rows:=⟨zero,main,Nat.le_refl _,fun _ _ _=>rfl,fun _ _ _=>rfl⟩
  obtain ⟨s,q,_⟩:=fromLedger en a tr ord view block mask z dir₀
  refine ⟨Y,run,st,h,g,a',env,?_,q⟩
  have e:∀d i j,get Y.main .gram d i j=get file.main .gram d i j:=by
    intro d i j;unfold get;rw [g]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_⟩,s.room,s.bound,s.count,?_,?_⟩
  · exact fun _ m=>(e _ _ _).trans (ord.left _ m)
  · exact fun _ m=>(e _ _ _).trans (ord.right _ m)
  · exact fun _ m=>(e _ _ _).trans (ord.keys _ m)
  · exact (e _ _ _).trans ord.count
  · obtain ⟨v,r,h⟩:=view
    refine ⟨v,?_,h⟩
    intro j m
    exact ⟨(e _ _ _).trans (r _ m).1,(e _ _ _).trans (r _ m).2.1,(e _ _ _).trans (r _ m).2.2⟩
  · exact fun _ m=>(e _ _ _).trans (block _ m)
  · exact fun _ m=>(e _ _ _).trans (mask.first _ m)
  · exact fun _ m=>(e _ _ _).trans (mask.last _ m)
  · exact fun _ m _ i=>(e _ _ _).trans (mask.bits _ m _ i)
  · exact fun _ m p=>(e _ _ _).trans (s.first _ m p)
  exact fun _ m=>(e _ _ _).trans (s.last _ m)

#print axioms fromLedger
#print axioms onTable
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
