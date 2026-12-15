import WordClockFacing
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}

open WordAudit.Clock (Cycle.Array Cycle.loc Cuts.pop)
open WordAudit.Clock
variable {names colorAt J:Nat→Nat} {xs:List Nat} {slot cut endAt win fail line arg:Nat}


variable {old:State b f}

variable {I:InputROM b f}



open Native.Alarm (Quote Ground Label ReadyClock)
open WordClockMin (role hgt o both)
open WordClockJump (active)
variable {sender:Nat} {lane side:Bool}



open WordAudit.Clock.Heap (Pins)
variable {tree:Bank x}


variable {g₀:Key}

open FiveScanFast (eventTree)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
variable {pre tail:List Code} {z:Nat}

open WordAudit.Clock.Heap (mutableRoot)
variable {i' j' p' n' :Nat}
variable {s₀ s₁:FiveScanFast.Lane (task x)}

variable {v₀ v₃:Datum x} {υ:State b f}

open StencilPort (header)
variable {fuel:Nat} {H₀ H₁:File b}

variable {rows hitPc:Nat} {lhs rhs:Nat→Nat}


open Native.Low32.Salary.Roster.Journal.Meter
open WordClockMin (bid)
variable {dest alt:Nat}


def Selected (sc:Scalars P) (x:Sheet F P) (σ:State b f) (val:ParityPrice.Lex P) : Prop :=
  x.time sc=some (o x + val) ∧
    match (FiveScan.run (task x)).winner with
    | some g=>index σ 31=0 ∧ val=pair sc x g ∧
      ∀t,x.cap=some t→ (o x+val)+(o x+val)<t
    | none=>index σ 31=1 ∧ WordClockMin.first x=some (index σ 30) ∧
      x.book.winner x.line.desk x.line.mark=some (index σ 30) ∧ val=bid x (index σ 30) ∧
      x.cap=some ((o x+val)+(o x+val))

def Dispatch (sc:Scalars P) (u:Input F P) (x:Sheet F P) (H:File b) (s:Machine b f)
    (dec:Coord→Option Nat) (N rows R w K:Nat) (V:Store) (M:Nat→Int) (lhs rhs:Nat→Nat)
    (done alt:Nat) : Prop :=
  (s.cpu.pc.val=alt ∧ x.time sc=none ∧ x.cap=none ∧
    (FiveScan.run (task x)).winner=none ∧ WordClockMin.first x=none ∧ s.file=H)
  ∨ (s.cpu.pc.val=done+16 ∧ ∃σ val, Selected sc x s.cpu val ∧
    WiredHit sc u x σ s.cpu H s.file dec N rows R w K V M lhs rhs val)

theorem emptyReceipt (ok:Ready sc u x)
    (lost:(FiveScan.run (task x)).winner=none) (first:WordClockMin.first x=none):
    x.time sc=none ∧ x.cap=none:=by
  have pred:WordClockMin.scan x=FiveScan.run (task x):=(FiveScanFast.agree _).1
  have e:=(WordClockMin.dispatch ok).1
  rw [WordClockMin.chosen,pred,lost,first] at e
  rw [WordClockMin.stable] at first
  exact ⟨e,by rw [Sheet.cap,Books.cap,first];rfl⟩

theorem WiredHit.retarget
    (p:WiredHit sc u x σ τ H H₁ dec N rows R w K V M lhs rhs δ)
    (pc:Nat):WiredHit sc u x σ (go τ pc) H H₁ dec N rows R w K V M lhs rhs δ:=
  ⟨⟨p.got.leg₁,p.got.leg₂,p.got.fit₁,p.got.fit₂,p.got.content⟩,p.price,p.row,p.blk,p.dig,
    p.clean,p.kept,p.data,p.out⟩

theorem WiredHit.facing {N':Nat}
    (p:WiredHit sc u x σ τ H H₁ dec N rows R w K V M lhs rhs δ)
    (v:Facing C B t N' D₀ X σ) (high:31<X.ix (header t+1)):
    Facing C B t N' D₀ X τ:=
  v.shift high (fun i sm far=>p.kept _ sm (by omega) (by omega)) p.data p.out

theorem RouteTo.exhausted {N':Nat}
    (L:RouteTo b done alt prog)
    (start:σ.pc.val=done)
    (park:Parked C B X t N' D₀ n σ)
    (ok:Ready sc u x) (lost:(FiveScan.run (task x)).winner=none)
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (space:Small b 31) (high:31<X.ix (header t+1))
    (stamp:Large.receipt sc u x σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)):
    ∃ τ J m,Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) m ∧ m≤15 ∧
      Dispatch sc u x H ⟨τ,J⟩ dec N rows R w K V M lhs rhs done alt ∧
      Facing C B t N' D₀ X τ ∧ (∀i,31<i→Small b i→index τ i=index σ i):=by
  obtain ⟨υ,r,atU,e⟩:=awaken (C:=C) (I:=I) (H:=H) L.wake start space
  have f:=e.facing park high
  have stamp':=receipt_through stamp (τ:=υ)
    (fun _ lo hi=>e.kept _ (space.down hi) (by omega))
  have op:Native.Tick C I prog ⟨υ,H⟩
      (.step ⟨if index υ 31≤index υ 10 then go υ alt else Ordinary.next υ,H⟩) 1:=
    L.branch.issue (i:=0) (op:=.le (.reg 31) (.reg 10) alt) (show 0<1 by decide) atU rfl rfl
  rw [e.zero] at op
  unfold Large.receipt at stamp'
  cases h:WordClockMin.first x with
  | none=>
    rw [h] at stamp'
    change index υ 31=0 at stamp'
    rw [ite_eq_left (Nat.le_of_eq stamp')] at op
    obtain ⟨empty,none⟩:=emptyReceipt ok lost h
    exact ⟨go υ alt,H,8,r.append (.one op),by decide,.inl
      ⟨idx_eq L.alternate,empty,none,lost,h,rfl⟩,⟨f.pins,f.data,f.out⟩,
      fun _ g sm=>e.kept _ sm (by omega)⟩
  | some j=>
    rw [h] at stamp'
    obtain ⟨one,key,piv⟩:=stamp'
    rw [ite_eq_right (by omega:¬index υ 31≤0)] at op
    have start':(Ordinary.next υ).pc.val=done+8:=
      Probe.nextpc atU (L.bound.down (by omega))
    obtain ⟨τ,J,w,pos,key',p⟩:=wireCap (C:=C) (I:=I) L.cap start' reg hit (space.down (by decide))
      h ⟨key,piv⟩
    have jump:Native.Tick C I prog ⟨τ,J⟩ (.step ⟨go τ (done+16),J⟩) 1:=
      L.join.issue (i:=0) (op:=.jump (done+16)) (show 0<1 by decide) pos rfl rfl
    obtain ⟨time,due,chosen⟩:=capReceipt ok h lost
    let fin:=go τ (done+16)
    have picked:Selected sc x fin (bid x j):=by
      refine ⟨time,?_⟩
      rw [lost]
      change index τ 31=1 ∧ _
      have kj:index fin 30=j:=key'
      rw [kj]
      exact ⟨(p.kept _ space (by decide) (by decide)).trans one,h,chosen,rfl,due⟩
    have a:=p.retarget (done+16)
    exact ⟨fin,J,15,r.append (.more op (w.append (.one jump))),by decide,
      .inr ⟨idx_eq L.bound,_,_,picked,a⟩,a.facing ⟨f.pins,f.data,f.out⟩ high,
      fun _ g sm=>(p.kept _ sm (by omega) (by omega)).trans (e.kept _ sm (by omega))⟩

#print axioms RouteTo.exhausted
end Reseat
end Repair
end WordRAM.FieldCPU

