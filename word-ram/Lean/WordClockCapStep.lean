import WordClockFeed
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock.Cap
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}


def refs := Virtual.args (.ptr 3) (.ptr 4) (.ptr 6) (.ptr 7)

def loop (pc stop:Nat) : List Code := [
  .ordinary (.le (.reg 5) (.reg 3) stop),
  .prepare refs,
  .branch Alias.digitRow Alias.compareGram (pc+4),
  .ordinary (.jump (pc+6)),
  .ordinary (.mov (.reg 6) (.reg 3)),
  .ordinary (.mov (.reg 7) (.reg 4)),
  .ordinary (.inc (.reg 3) (.reg 3)),
  .ordinary (.inc (.reg 4) (.reg 4)),
  .ordinary (.jump pc)]

structure Engine (sc:Scalars P) (u:Input F P) (H:File b) (mapping:Coord→Option Nat)
    (K m r w:Nat) (V:Store) (M:Nat→Int) : Prop where
  table : Virtual.Table H V M m r w K
  order : (WordRAM.order r w).filterMap mapping=(Ground u).reverse
  covers : ∀ c j,mapping c=some j → j∈Ground u
  size : Small b (8*K)
  room : Room b 8 1 16 w

structure Frame (σ τ:State b f) : Prop where
  keep:∀i,Small b i→i≠3→i≠4→i≠6→i≠7→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Frame.trans {υ:State b f} (s:Frame σ τ) (t:Frame τ υ) : Frame σ υ :=
  ⟨fun i h a e j k=>(t.keep i h a e j k).trans (s.keep i h a e j k),t.data.trans s.data,t.out.trans s.out⟩

theorem Frame.move (σ:State b f) (s:Small b i) (e:i=3 ∨ i=4 ∨ i=6 ∨ i=7) (j:Nat) :
    Frame σ (set σ i j) := ⟨fun _ h _ _ _ _=>Probe.set_index h s (by omega),rfl,rfl⟩

theorem Frame.changePc (σ:State b f) (j:Nat):Frame σ (go σ j):=
  ⟨fun _ _ _ _ _ _=>rfl,rfl,rfl⟩

def win (σ:State b f) (pc:Nat) :=
  let s:=set (go σ (pc+4)) 6 (index σ 3)
  set s 7 (index s 4)

theorem take (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc+4) :
    ∃τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 2 ∧ τ.pc.val=pc+6 ∧
      index τ 6=index σ 3 ∧ index τ 7=index σ 4 ∧
      index τ 3=index σ 3 ∧ index τ 4=index σ 4 ∧ Frame σ τ := by
  have cap:Small b (pc+9):=L.cap
  let s:=set σ 6 (index σ 3)
  let t:=set s 7 (index s 4)
  have p5:s.pc.val=pc+5:=setpc atPc (cap.down (by omega))
  have p6:t.pc.val=pc+6:=setpc p5 (cap.down (by omega))
  refine ⟨t,.more (L.issue (i:=4) (op:=.mov (.reg 6) (.reg 3)) (τ:=s)
    (show 4<9 by decide) atPc rfl rfl)
    (.one (L.issue (i:=5) (op:=.mov (.reg 7) (.reg 4)) (τ:=t)
    (show 5<9 by decide) p5 rfl rfl)),p6,?_,?_,?_,?_,?_⟩
  · rw [show t=set s 7 (index s 4) from rfl,Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)]
    exact set_ok (inside σ 3)
  · unfold t;rw [set_ok (inside s 4)]
    exact Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)
  · unfold t s;rw [Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide),
      Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)]
  · unfold t s;rw [Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide),
      Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)]
  exact (Frame.move σ (cap.down (by omega)) (.inr (.inr (.inl rfl))) _).trans
    (Frame.move s (cap.down (by omega)) (.inr (.inr (.inr rfl))) _)

theorem bump (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc+6)
    (one:Small b (index σ 3+1)) (two:Small b (index σ 4+1)) :
    ∃τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 3 ∧ τ.pc.val=pc ∧
      index τ 6=index σ 6 ∧ index τ 7=index σ 7 ∧
      index τ 3=index σ 3+1 ∧ index τ 4=index σ 4+1 ∧ Frame σ τ := by
  have cap:Small b (pc+9):=L.cap
  let s:=set σ 3 (index σ 3+1)
  let t:=set s 4 (index s 4+1)
  have p7:s.pc.val=pc+7:=setpc atPc (cap.down (by omega))
  have p8:t.pc.val=pc+8:=setpc p7 (cap.down (by omega))
  have s4:index s 4=index σ 4:=Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)
  refine ⟨go t pc,.more (L.issue (i:=6) (op:=.inc (.reg 3) (.reg 3)) (τ:=s)
    (show 6<9 by decide) atPc rfl rfl)
    (.more (L.issue (i:=7) (op:=.inc (.reg 4) (.reg 4)) (τ:=t)
    (show 7<9 by decide) p7 rfl rfl)
    (.one (L.issue (i:=8) (op:=.jump pc) (τ:=go t pc)
    (show 8<9 by decide) p8 rfl rfl))),idx_eq (cap.down (by omega)),?_,?_,?_,?_,?_⟩
  · change index t 6=_
    unfold t s;rw [Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide),
      Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)]
  · change index t 7=_
    unfold t s;rw [Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide),
      Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)]
  · change index t 3=_
    unfold t;rw [Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)]
    exact set_ok one
  · change index t 4=_
    unfold t;rw [s4,set_ok two]
  exact (Frame.move σ (cap.down (by omega)) (.inl rfl) _).trans
    ((Frame.move s (cap.down (by omega)) (.inr (.inl rfl)) _).trans (Frame.changePc t pc))

#print axioms bump
end Clock.Cap
end WordAudit

