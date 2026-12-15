import WordClockPresented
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

namespace SeedStage
variable {r:Bool} {parent dest fromPc nextPc:Nat}
open FiveScanFast (step)

structure Pinned (σ τ:State b f) (p q:Nat): Prop where
  keep:∀i,Small b i→(i<6 ∨ 21<i)→(i<p ∨ p+5≤i)→(i<q ∨ q+5≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Pinned.frame (a:Pinned τ υ p q) (f:Cuts.Frame σ τ):Pinned σ υ p q:=
  ⟨fun i h y u v=>(a.keep _ h y u v).trans (f.keep _ h (by omega) (by omega)),
    a.data.trans f.data,a.out.trans f.out⟩

theorem empty (L:Lines b pc (Burst.code 20 stop Burst.emptyLeaf) prog) (pos:σ.pc.val=pc)
    (ptr:index σ 20=p) (back:index σ 12=parent) (zero:index σ 2=0) (lp:27≤p)
    (cap:Small b (p+5)) (exit:Small b stop):
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 11 ∧ τ.pc.val=stop ∧ Pinned σ τ p q ∧
      Heap.Seed.Wired sc u x dec N V M (pair sc x) τ (.leaf (none:Datum x)) p parent 0:=by
  have good:∀r∈Burst.emptyLeaf,Burst.free σ 20 (p+Burst.emptyLeaf.length) r:=by
    simp [Burst.emptyLeaf,Burst.free]
  obtain ⟨τ,z,code,w⟩:=Burst.script (C:=C) (I:=I) (H:=H) L pos exit ptr (by omega) cap good
  have eq:Burst.emptyLeaf.map (Burst.val σ)=[0,0,0,parent,0]:=by
    simp only [Burst.emptyLeaf,List.map_cons,List.map_nil,Burst.val,zero,back]
  rw [eq] at w
  refine ⟨τ,z,code,⟨fun i h ran d _=>w.keep _ h (by omega) d,w.data,w.out⟩,?_⟩
  rw [Heap.Seed.Wired,Heap.Sound]
  exact ⟨⟨by omega,cap,w.words 0 _ rfl,by simp⟩,w.words 3 _ rfl,by simp⟩

structure Program (b pc win fail fromPc nextPc stop:Nat) (prog:List Code):Prop where
  cursor:Lines b pc (Cycle.code pc win fail) prog
  yes:Lines b win (Burst.front fromPc) prog
  leaf:Lines b fromPc (Burst.code 20 nextPc Burst.leaf) prog
  payload:Lines b nextPc (Burst.code 21 stop Burst.payload) prog
  no:Lines b fail (Burst.code 20 stop Burst.emptyLeaf) prog
  exit:Small b stop

theorem Presented.emit (a:Presented sc u x dec N V M D₀ base len σ p i r line names J parent)
    (ok:ReadyClock sc u x) (plus:role x i=.plus)
    (L:Program b pc win fail fromPc nextPc stop prog)
    (pos:σ.pc.val=pc) (zero:index σ 2=0)
    (gap:index σ 6=Cycle.loc line (cutAt x i r false)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤37 ∧ τ.pc.val=stop ∧ Pinned σ τ p (p+len) ∧
      Heap.Seed.Wired sc u x dec N V M (pair sc x) τ (.leaf (step (task x) (sourceLane x i r))) p parent 0 ∧
      ((step (task x) (sourceLane x i r)).isSome→Nonempty (Pad sc u x dec N V M D₀ base len τ p i r)):=by
  have lim:cutAt x i r true≤(roster x i r).length:=List.length_filter_le _ _
  have lo:=a.size.lo;have cap:=a.size.cap;have sz:=a.range
  obtain ⟨v,c,g,z,frame,cost⟩:=Cycle.cursor (C:=C) (I:=I) (H:=H)
    L.cursor pos a.bank lim gap a.limit a.arg (L.no.cap.down (Nat.le_add_right _ _))
    (L.yes.cap.down (Nat.le_add_right _ _))
  have b:=a.shift ok frame
  cases e:sourcePop x i r J with
  | none=>
    have st:=follows (initial plus r) a.jumps lim
    unfold sourcePop at e
    rw [e] at st z
    have vn:index v 2=0:=(frame.keep _ (cap.down (by omega)) (by decide) (by decide)).trans zero
    obtain ⟨τ,exe,fin,pre,out⟩:=empty (C:=C) (I:=I) (H:=H)
      (q:=p+len) (x:=x) (u:=u) (sc:=sc) (dec:=dec) (N:=N) (V:=V) (M:=M)
      L.no z b.cell b.back vn (by omega) (cap.down (by omega)) L.exit
    change step (task x) (sourceLane x i r)=none at st
    rw [st]
    exact ⟨τ,c+11,g.append exe,by omega,fin,pre.frame frame,out,by simp⟩
  | some yy=>
    obtain ⟨j,d⟩:=yy
    unfold sourcePop at e
    rw [e] at z
    obtain ⟨pc',next,sel⟩:=z
    have mem:=((boundPop e).resolve_right (Nat.not_lt_of_ge lim)).2
    have big:=a.big j mem
    obtain ⟨τ,exe,fin,out⟩:=Burst.assemble (C:=C) (I:=I) (H:=H)
      L.yes L.leaf L.payload pc' (p:=p) (q:=p+len) (by omega) (by omega)
      (dest:=names j) (by omega) (a.active.cap j mem) L.exit b.cell b.row sel
    obtain ⟨pad,sound⟩:=b.stored ok plus e next out
    have pre:Pinned v τ p (p+len):=
      ⟨fun i h ran d m=>out.keep i h (by omega) (by omega) (by omega) (by omega) (by omega) d m,
        out.data,out.out⟩
    exact ⟨τ,c+26,g.append exe,by omega,fin,pre.frame frame,sound,fun _=>pad⟩

#print axioms Presented.emit
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU

