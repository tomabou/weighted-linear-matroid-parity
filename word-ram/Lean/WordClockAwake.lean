import WordClockReceiptCap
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


open WordAudit.Clock.Merge (inside)

def wakeUp : List Code :=
  [.ordinary (.mov (.reg 2) (.reg 10)), .ordinary (.mov (.reg 3) (.reg 11)),
   .ordinary (.mov (.reg 4) (.reg 12)), .ordinary (.mov (.reg 5) (.reg 13)),
   .ordinary (.mov (.reg 6) (.reg 14)), .ordinary (.mov (.reg 9) (.reg 16)),
   .ordinary (.lit (.reg 10) 0)]

structure Awake (σ τ:State b f):Prop where
  saved:∀i,2≤i→i<7→index τ i=index σ (i+8)
  count:index τ 9=index σ 16
  zero:index τ 10=0
  kept:∀i,Small b i→(i<2 ∨ 10<i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem awaken (L:Lines b pc wakeUp prog) (pos:σ.pc.val=pc) (space:Small b 31):
    ∃ τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 7 ∧ τ.pc.val=pc+7 ∧ Awake σ τ:=by
  have p:Small b (pc+7):=L.cap
  let s0:=σ
  let s1:=Probe.set s0 2 (index s0 10)
  have p1:s1.pc.val=pc+1:=Probe.setpc pos (p.down (by omega))
  have e1:Native.Tick C I prog ⟨s0,H⟩ (.step ⟨s1,H⟩) 1:=
    L.issue (i:=0) (op:=.mov (.reg 2) (.reg 10)) (show 0<7 by decide) pos rfl rfl
  let s2:=Probe.set s1 3 (index s1 11)
  have p2:s2.pc.val=pc+2:=Probe.setpc p1 (p.down (by omega))
  have e2:Native.Tick C I prog ⟨s1,H⟩ (.step ⟨s2,H⟩) 1:=
    L.issue (i:=1) (op:=.mov (.reg 3) (.reg 11)) (show 1<7 by decide) p1 rfl rfl
  let s3:=Probe.set s2 4 (index s2 12)
  have p3:s3.pc.val=pc+3:=Probe.setpc p2 (p.down (by omega))
  have e3:Native.Tick C I prog ⟨s2,H⟩ (.step ⟨s3,H⟩) 1:=
    L.issue (i:=2) (op:=.mov (.reg 4) (.reg 12)) (show 2<7 by decide) p2 rfl rfl
  let s4:=Probe.set s3 5 (index s3 13)
  have p4:s4.pc.val=pc+4:=Probe.setpc p3 (p.down (by omega))
  have e4:Native.Tick C I prog ⟨s3,H⟩ (.step ⟨s4,H⟩) 1:=
    L.issue (i:=3) (op:=.mov (.reg 5) (.reg 13)) (show 3<7 by decide) p3 rfl rfl
  let s5:=Probe.set s4 6 (index s4 14)
  have p5:s5.pc.val=pc+5:=Probe.setpc p4 (p.down (by omega))
  have e5:Native.Tick C I prog ⟨s4,H⟩ (.step ⟨s5,H⟩) 1:=
    L.issue (i:=4) (op:=.mov (.reg 6) (.reg 14)) (show 4<7 by decide) p4 rfl rfl
  let s6:=Probe.set s5 9 (index s5 16)
  have p6:s6.pc.val=pc+6:=Probe.setpc p5 (p.down (by omega))
  have e6:Native.Tick C I prog ⟨s5,H⟩ (.step ⟨s6,H⟩) 1:=
    L.issue (i:=5) (op:=.mov (.reg 9) (.reg 16)) (show 5<7 by decide) p5 rfl rfl
  let s7:=Probe.set s6 10 0
  have p7:s7.pc.val=pc+7:=Probe.setpc p6 (p.down (by omega))
  have e7:Native.Tick C I prog ⟨s6,H⟩ (.step ⟨s7,H⟩) 1:=
    L.issue (i:=6) (op:=.lit (.reg 10) 0) (show 6<7 by decide) p6 rfl rfl
  have sm (i:Nat) (lt:i≤31):Small b i:=space.down lt
  have v2:index s7 2=index σ 10:=by
    unfold s7 s6 s5 s4 s3 s2 s1
    rw [Probe.set_index (i:=2) (j:=10) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=2) (j:=9) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=2) (j:=6) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=2) (j:=5) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=2) (j:=4) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=2) (j:=3) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_ok (inside _ 10)]
  have v3:index s7 3=index σ 11:=by
    unfold s7 s6 s5 s4 s3 s2 s1
    rw [Probe.set_index (i:=3) (j:=10) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=3) (j:=9) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=3) (j:=6) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=3) (j:=5) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=3) (j:=4) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_ok (inside _ 11),
      Probe.set_index (i:=11) (j:=2) (sm _ (by decide)) (sm _ (by decide)) (by decide)]
  have v4:index s7 4=index σ 12:=by
    unfold s7 s6 s5 s4 s3 s2 s1
    rw [Probe.set_index (i:=4) (j:=10) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=4) (j:=9) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=4) (j:=6) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=4) (j:=5) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_ok (inside _ 12),
      Probe.set_index (i:=12) (j:=3) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=12) (j:=2) (sm _ (by decide)) (sm _ (by decide)) (by decide)]
  have v5:index s7 5=index σ 13:=by
    unfold s7 s6 s5 s4 s3 s2 s1
    rw [Probe.set_index (i:=5) (j:=10) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=5) (j:=9) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=5) (j:=6) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_ok (inside _ 13),
      Probe.set_index (i:=13) (j:=4) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=13) (j:=3) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=13) (j:=2) (sm _ (by decide)) (sm _ (by decide)) (by decide)]
  have v6:index s7 6=index σ 14:=by
    unfold s7 s6 s5 s4 s3 s2 s1
    rw [Probe.set_index (i:=6) (j:=10) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=6) (j:=9) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_ok (inside _ 14),
      Probe.set_index (i:=14) (j:=5) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=14) (j:=4) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=14) (j:=3) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=14) (j:=2) (sm _ (by decide)) (sm _ (by decide)) (by decide)]
  have v9:index s7 9=index σ 16:=by
    unfold s7 s6 s5 s4 s3 s2 s1
    rw [Probe.set_index (i:=9) (j:=10) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_ok (inside _ 16),
      Probe.set_index (i:=16) (j:=6) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=16) (j:=5) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=16) (j:=4) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=16) (j:=3) (sm _ (by decide)) (sm _ (by decide)) (by decide),
      Probe.set_index (i:=16) (j:=2) (sm _ (by decide)) (sm _ (by decide)) (by decide)]
  have v10:index s7 10=0:=by
    unfold s7 s6 s5 s4 s3 s2 s1
    rw [Probe.set_ok small_zero]
  refine ⟨s7,.more e1 (.more e2 (.more e3 (.more e4 (.more e5 (.more e6 (.one e7)))))),p7,?_,v9,v10,?_,rfl,rfl⟩
  · intro i lo hi
    have:i=2∨i=3∨i=4∨i=5∨i=6:=by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact v2
    · exact v3
    · exact v4
    · exact v5
    exact v6
  intro i ok h
  unfold s7 s6 s5 s4 s3 s2 s1
  rw [Probe.set_index (j:=10) ok (sm _ (by decide)) (by omega),
      Probe.set_index (j:=9) ok (sm _ (by decide)) (by omega),
      Probe.set_index (j:=6) ok (sm _ (by decide)) (by omega),
      Probe.set_index (j:=5) ok (sm _ (by decide)) (by omega),
      Probe.set_index (j:=4) ok (sm _ (by decide)) (by omega),
      Probe.set_index (j:=3) ok (sm _ (by decide)) (by omega),
      Probe.set_index (j:=2) ok (sm _ (by decide)) (by omega)]

#print axioms awaken
end Reseat
end Repair
end WordRAM.FieldCPU

