import WordFieldCapWide
import WordFieldTrieOpen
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


namespace Large
open FieldCPU.Trie (Open)
open Flat.Freeze (setReg)
theorem make (c:Const ρ) (dim:atReg ρ .terms N) (s:Supply h N x A D₀)
    (a:Ready sc u x) (act:Accounts sc u x V M dec m A D₀) (fit:m≤64*N) :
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


def wide := Expr.mul (lit 32) (.add (.reg .terms) (.reg .terms))

def place (pc:Nat) :=
  [.capture .terms (.reg 19),.lit .labels 1,.lit .scale (-1),.execute false assemble,.compute false .terms wide]
    ++ banner (pc+5)

def setUp (S:File b) (N:Nat) :=
  setReg (setReg (setReg S .terms N) .labels 1) .scale (-1)

def before (S:File b) (N:Nat) (h:Mem b) :=
  setReg {setUp S N with main:=h} .terms (64*N:Nat)

theorem boot (loc:Lines b pc (place pc) prog) (atPc:σ.pc.val=pc)
    (c:Open root base N σ) (s:Supply file.main N x A D₀)
    (a:Ready sc u x) (act:Accounts sc u x V M dec m A D₀) (fit:m≤64*N) :
    ∃y g k,Run C I prog ⟨σ,file⟩ (.step ⟨go σ (pc+5),before file N g⟩) k ∧
      k≤176+1857*N ∧ Chrono.Frame file.main y 8 18 ∧ Same y g 5 4 1 ∧
      Tally g N x A D₀ ∧ Flat.Trie.Wide.Cabin root base N (go σ (pc+5)) (before file N g) := by
  have cap:Small b (pc+83):=loc.cap
  have large:Small b 66:=cap.down (by omega)
  have dim:Small b N:=c.wide.down (by omega)
  let A₀:=setReg file .terms N
  let A₁:=setReg A₀ .labels 1
  let Y:=setUp file N
  have plus:Fits b 1:=nat_fits (large.down (show 1≤66 by decide))
  have minus:Fits b (-1):=by unfold Fits at *;omega
  have read (i:Nat) (m:i<83) (τ:Ordinary.State b f₀) (here:τ.pc.val=pc+i) :
      Native.fetch prog τ=(place pc).getD i (.ordinary .abort):=by
    unfold Native.fetch;rw [here,loc.line _ m]
  have first:Native.Tick C I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,A₀⟩) 3:=by
    unfold Native.Tick
    rw [read 0 (by decide) σ atPc]
    unfold A₀
    rw [←c.dim]
    exact Do.capture .terms (.reg 19)
  let B:=Ordinary.next σ
  let D:=Ordinary.next B
  let E:=Ordinary.next D
  let H:=Ordinary.next E
  have p:B.pc.val=pc+1:=Probe.nextpc atPc (cap.down (by omega))
  have q:D.pc.val=pc+2:=Probe.nextpc p (cap.down (by omega))
  have r:E.pc.val=pc+3:=Probe.nextpc q (cap.down (by omega))
  have t:H.pc.val=pc+4:=Probe.nextpc r (cap.down (by omega))
  have second:Native.Tick C I prog ⟨B,A₀⟩ (.step ⟨D,A₁⟩) 1:=by
    unfold Native.Tick;rw [read 1 (by decide) _ p];exact Do.lit _ plus
  have third:Native.Tick C I prog ⟨D,A₁⟩ (.step ⟨E,Y⟩) 1:=by
    unfold Native.Tick;rw [read 2 (by decide) _ q];exact Do.lit _ minus
  have one:Const Y.env:=by
    exact ⟨WordRAM.decode plus,WordRAM.decode minus,large⟩
  have reg:atReg Y.env .terms N:=show atReg A₀.env .terms N from one_bound dim
  obtain ⟨y,g,k,e,l,fr,d,w⟩:=make one reg s a act fit
  let W:File b:={Y with main:=g}
  have fourth:Native.Tick C I prog ⟨E,Y⟩ (.step ⟨H,W⟩) (k+1):=by
    unfold Native.Tick;rw [read 3 (by decide) _ r];exact Do.execute e
  have vv:Small b (64*N):=c.wide.down (by omega)
  have val:Eval W.main W.env wide (64*N:Nat) 69:=by
    have h: Fits b ((N:Int)+N):=by have l:=c.wide;unfold Small at l;unfold Fits;omega
    rw [show ((64*N:Nat):Int)=32*((N:Int)+N) by omega]
    exact .mul (one.literal 32 (by decide)) (.add (var_read reg) (var_read reg) h)
      (by rw [show 32*((N:Int)+N)=((64*N:Nat):Int) by omega];exact nat_fits vv)
  have fifth:Native.Tick C I prog ⟨H,W⟩ (.step ⟨go σ (pc+5),before file N g⟩) 71:=by
    unfold Native.Tick;rw [read 4 (by decide) _ t]
    have loc:Ordinary.next H=go σ (pc+5):=by unfold Ordinary.next;rw [t];rfl
    rw [←loc];exact Do.compute val val.fits
  exact ⟨_,_,_,.more first (.more second (.more third (.more fourth (.one fifth)))),
    by omega,fr,d,w,⟨⟨c.tree.low,c.tree.room,c.tree.node,c.tree.leaf⟩,c.beginAt,c.secure,c.limit,
      c.wide,one_bound vv,⟨one.one,one.neg,large⟩,c.left,c.middle,c.right⟩⟩

theorem generate (loc:Lines b pc (place pc) prog) (atPc:σ.pc.val=pc)
    (c:Open root base N σ) (s:Supply file.main N x A D₀)
    (a:Ready sc u x) (act:Accounts sc u x V M dec m A D₀) (fit:m≤64*N) :
    ∃y τ U q,Run C I prog ⟨σ,file⟩ (.step ⟨τ,U⟩) q ∧ q≤176+1857*N+ticket N x ∧ τ.pc.val=pc+83 ∧
      Chrono.Frame file.main y 8 18 ∧ Same y U.main 5 4 1 ∧ Screen base (3*N) σ τ (before file N U.main) U ∧
      index τ 19=N ∧ Flat.Trie.Wide.Cabin root base N τ U ∧ View sc u x τ dec m V M (name x base) ∧ Mirrored τ N x := by
  have cap:Small b (pc+83):=loc.cap
  obtain ⟨y,g,k,e,l,fr,d,t,h⟩:=boot (C:=C) (I:=I) loc atPc c s a act fit
  have site:Lines b (pc+5) (banner (pc+5)) prog:=rightPart loc
  obtain ⟨τ,U,q,r,p,endAt,f,v⟩:=build (C:=C) (I:=I) site (idx_eq (cap.down (by omega))) h t a act
  have lo:=c.tree.low
  have gap:=c.secure
  exact ⟨_,_,_,_,e.append r,by omega,endAt,fr,by rw [f.main];exact d,
    ⟨f.keep,f.data,f.out,f.signed,rfl,f.aux⟩,(f.keep 19 (cap.down (by omega)) (by decide)
      (by decide) (by decide) (.inl (by omega))).trans c.dim,v⟩

#print axioms generate
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
