import WordFieldCapNative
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
theorem kept (old:Engine sc u file dec K m r w₀ V M)
    (fr:Chrono.Frame file.main h 8 18) (same:Same h U.main 5 4 1)
    (pr:Screen base (3*N) σ τ (before file N U.main) U) :
    Engine sc u U dec K m r w₀ V M := by
  have bank (a:Bank) (ne:a≠.gram):U.main a=file.main a:=(same.other _ ne).trans (fr.other _ ne)
  have aux:U.aux=file.aux:=pr.aux
  have blocks:U.env .blocks=file.env .blocks:=pr.signed _ (by decide) (by decide) (by decide) (by decide)
  have width:U.env .width=file.env .width:=pr.signed _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,old.order,old.covers,old.size,old.room⟩
  obtain ⟨a,d,l,z,m,v₁,v₂,p,g,k⟩:=old.table
  have data : ∀a,a≠Bank.gram→∀i j t,get U.main a i j t=get file.main a i j t:=by
    intro a ne i j t
    unfold get;rw [bank _ ne]
  refine ⟨a,d,l,z,m,v₁,v₂,⟨?_,?_,by rw [aux];exact p.aux,?_,p.norm,p.size⟩,?_,by rw [aux];exact k⟩
  · unfold atReg;rw [blocks];exact p.br
  · unfold atReg;rw [width];exact p.bw
  · intro i mi;rw [data _ (by decide),p.main _ mi]
  refine ⟨g.slots,?_,?_,?_⟩
  · intro t x y;rw [data _ (by decide)];exact g.flags _ x y
  · intro t x y;rw [data _ (by decide)];exact g.left _ x y
  intro t x y;rw [data _ (by decide)];exact g.right _ x y

open WordAudit.Clock
open WordAudit.Clock.Cap (setupAt returnAt expose)
open Alarm (ReadyClock)
open WordClockMin (first)

def choose (pc alt:Nat):List Code:=
  setupAt (pc+4) alt ++ Cap.loop (pc+4) (pc+13) ++ returnAt (pc+16) ++ expose (pc+16)

def outcome (sc:Scalars P) (u:Input F P) (x:Sheet F P) (pc alt:Nat)
    (τ:Ordinary.State b f₀) (dec:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int) :=
  match WordClockMin.first x with
  | none => τ.pc.val=alt
  | some k => τ.pc.val=pc+23 ∧ index τ 14=k ∧
      Cuts.Pivot sc u x true dec m (index τ 4) (index τ 5) V M

def cost (N r w₀:Nat) (x:Sheet F P) :=
  12+4*N+x.book.cs.length*(268+2427*r+209*w₀)+6*x.book.cs.length

structure Retain (σ τ:Ordinary.State b f₀) : Prop where
  keep:∀i,Small b i→(i<3 ∨ 7<i)→i≠14→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem pick (loc:Lines b pc (choose pc alt) prog) (atPc:σ.pc.val=pc)
    (empty:Small b alt) (a:ReadyClock sc u x) (e:Engine sc u file dec K m r w₀ V M)
    (dim:index σ 19=N)
    (view:View sc u x σ dec m V M (name x base)) (mirror:Mirrored σ N x) :
    ∃τ Y q,Run C I prog ⟨σ,file⟩ (.step ⟨τ,Y⟩) q ∧ q≤cost N r w₀ x ∧
      outcome sc u x pc alt τ dec m V M ∧ Retain σ τ ∧ Engine sc u Y dec K m r w₀ V M := by
  have cap:Small b (pc+23):=loc.cap
  have sz:Small b 19:=cap.down (by omega)
  have code:Cap.CodeAt b pc (pc+4) (pc+13) (pc+16) alt prog:=
    ⟨leftPart (leftPart (leftPart loc)),rightPart (leftPart (leftPart loc)),
      rightPart (leftPart loc),cap.down (by omega),empty⟩
  have exposeAt:Lines b (pc+16) (expose (pc+16)) prog:=rightPart loc
  obtain ⟨A,Y,q,t,mv,f,v,l⟩:=Cap.findKey (C:=C) (I:=I) code atPc a e view mirror
  have hold:Retain σ A:=⟨fun i s h _=>f.keep i s (by omega) (by omega) (by omega) (by omega) (by omega),f.data,f.out⟩
  cases d:WordClockMin.first x with
  | none=>
    rw [d] at mv
    exact ⟨_,_,_,t,by unfold cost;omega,by unfold outcome;rw [d];exact mv,hold,v⟩
  | some k=>
    rw [d] at mv
    obtain ⟨entry,found,piv⟩:=mv
    have n:index A 19=N:=(hold.keep _ sz (by decide) (by decide)).trans dim
    obtain ⟨B,g,y,z,kept⟩:=Cap.exposeKey (C:=C) (I:=I) (H:=Y) exposeAt entry sz n found
    refine ⟨_,_,_,t.append g,by unfold cost;omega,?_,
      ⟨fun i s h n=>(kept.keep _ s (by omega) n).trans (hold.keep _ s h n),
        kept.data.trans f.data,kept.out.trans f.out⟩,v⟩
    unfold outcome;rw [d]
    exact ⟨y,z,by rw [kept.keep 4 (sz.down (by decide)) (by decide) (by decide),
      kept.keep 5 (sz.down (by decide)) (by decide) (by decide)];exact piv⟩

#print axioms pick
#print axioms kept
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
