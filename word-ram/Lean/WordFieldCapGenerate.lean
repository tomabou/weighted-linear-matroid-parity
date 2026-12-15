import WordFieldCapView
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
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
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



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


structure Supply (h:Mem b) (N:Nat) (x:Sheet F P) (A D₀:Nat→Nat) : Prop where
  journal:Placed h x
  view:Model h N x.line.desk
  blocks:tracks h 0 N (number x.line.desk)
  indices:Chrono.Index h N x.book
  room:∀i∈x.line.desk.shelf.axes,i<N
  bound:∀k∈x.book.cs,k<N
  count:x.book.cs.length≤N
  first:∀i∈x.line.desk.shelf.axes,role x i=.plus→get h .gram 13 (dir i) 1=A i
  last:∀k∈x.book.cs,get h .gram 13 (dir (Reopen.tip x.book k)) 0=D₀ (Reopen.tip x.book k)

theorem Supply.setup (s:Supply h N x A D₀) (a:Ready sc u x) : Marker.Setup h N x.line x.book :=
  ⟨s.blocks,s.indices,⟨s.journal.count,s.journal.keys⟩,fun _ m=>(a.state.mounted.st.escrow.axes m).1,s.room⟩

theorem Supply.hold (s:Supply h N x A D₀) (a:Ready sc u x) (sq:Small b 66) (room:Small b N) (fr:Chrono.Frame h g 8 18) :
    Supply g N x A D₀ := by
  have ok:=(s.setup a).keep fr sq
  refine ⟨⟨?_,?_,ok.keys.row,ok.keys.count⟩,?_,ok.rows,ok.idx,s.room,s.bound,s.count,?_,?_⟩
  · intro i m
    rw [fr.gr _ (sq.down (by decide)) _ (sq.down (by decide)) (by decide),s.journal.left _ m]
  · intro i m
    rw [fr.gr _ (sq.down (by decide)) _ (sq.down (by decide)) (by decide),s.journal.right _ m]
  · obtain ⟨v,r,q⟩:=s.view
    refine ⟨v,?_,q⟩
    intro i m
    exact ⟨(fr.gr 8 (sq.down (by decide)) 15 (sq.down (by decide)) (by decide) i).trans (r _ m).1,
      (fr.gr 8 (sq.down (by decide)) 17 (sq.down (by decide)) (by decide) i).trans (r _ m).2.1,
      (fr.gr 8 (sq.down (by decide)) 16 (sq.down (by decide)) (by decide) i).trans (r _ m).2.2⟩
  · intro i m p
    rw [fr.gr 13 (sq.down (by decide)) (dir i) (room.down (s.room _ m)) (.inl (by decide)),s.first _ m p]
  intro i m
  rw [fr.gr 13 (sq.down (by decide)) (dir (Reopen.tip x.book i)) (room.down (s.room _ (tipLive a m))) (.inl (by decide)),s.last _ m]

def assemble := Cmd.both Marker.mark gather

theorem make (c:Const ρ) (dim:atReg ρ .terms N) (s:Supply h N x A D₀)
    (a:Ready sc u x) (act:Accounts sc u x V M dec m A D₀) (fit:m≤N) :
    ∃y g k,Exec h ρ assemble g k ∧ k≤99+1857*N ∧ Chrono.Frame h y 8 18 ∧ Same y g 5 4 1 ∧
      Tally g N x A D₀ := by
  obtain ⟨y,e,r,z⟩:=Marker.all c dim (s.setup a) a
  have t:=s.hold a c.space dim.small r
  have q:=actual a t.room t.view t.blocks t.indices z
  obtain ⟨g,k,v,l,d,tape⟩:=collect c q dim.small t.journal t.bound
  have qty:=t.count
  refine ⟨_,_,_,.both e v,by omega,r,d,q.keep c d,tape,qty,t.bound,?_,?_,?_⟩
  · intro i mi
    obtain ⟨b,p,_⟩:=live a mi
    rw [d.gr _ (c.space.down (by decide)) _ _ (c.space.down (by decide)) (by decide),t.first _ b p]
  · intro i mi
    rw [d.gr _ (c.space.down (by decide)) _ _ (c.space.down (by decide)) (by decide),t.last _ (original mi).1]
  intro i mi
  have l:=act.atKey a mi
  exact ⟨Nat.lt_of_lt_of_le l.1.live fit,Nat.lt_of_lt_of_le l.2.live fit⟩

def place (pc:Nat) := [.execute false assemble] ++ banner (pc+1)

theorem generate (loc:Lines b pc (place pc) prog) (atPc:σ.pc.val=pc)
    (c:Cabin root base N σ file) (s:Supply file.main N x A D₀)
    (a:Ready sc u x) (act:Accounts sc u x V M dec m A D₀) (fit:m≤N) :
    ∃y τ U q,Run C I prog ⟨σ,file⟩ (.step ⟨τ,U⟩) q ∧ q≤100+1857*N+ticket N x ∧ τ.pc.val=pc+79 ∧
      Chrono.Frame file.main y 8 18 ∧ Same y U.main 5 4 1 ∧ Screen base (3*N) σ τ {file with main:=U.main} U ∧
      Cabin root base N τ U ∧ View sc u x τ dec m V M (name x base) ∧ Mirrored τ N x := by
  have cap:Small b (pc+79):=loc.cap
  obtain ⟨y,g,k,e,l,fr,d,t⟩:=make c.one c.dim s a act fit
  let Y:File b:={file with main:=g}
  have step:Native.Tick C I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,Y⟩) (k+1):=by
    unfold Native.Tick Native.fetch
    dsimp only
    rw [atPc,show prog.getD pc (.ordinary .abort)=.execute false assemble from loc.line 0 (show 0<79 by decide)]
    exact Do.execute e
  have site:Lines b (pc+1) (banner (pc+1)) prog:=rightPart loc
  have ok:Cabin root base N (Ordinary.next σ) Y:=⟨⟨c.tree.low,c.tree.room,c.tree.node,c.tree.leaf⟩,
    c.beginAt,c.secure,c.limit,c.wide,c.dim,c.one,c.left,c.middle,c.right⟩
  obtain ⟨τ,U,q,r,p,endAt,f,v⟩:=build (C:=C) (I:=I) site (Probe.nextpc atPc (cap.down (by omega))) ok t a act
  exact ⟨_,_,_,_,.more step r,by omega,endAt,fr,by rw [f.main];exact d,
    ⟨f.keep,f.data,f.out,f.signed,rfl,f.aux⟩,v⟩

#print axioms generate
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
