import WordClockCapBest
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



variable {X Y:Lex P}


variable {amount:Nat→Lex P}


open WordClockMin (falling stable)


def setupAt (pc empty:Nat):List Code := [
  .ordinary (.le (.reg 5) (.reg 6) empty),
  .ordinary (.inc (.reg 3) (.reg 6)),
  .ordinary (.inc (.reg 4) (.reg 7)),
  .ordinary (.jump pc)]

structure View (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (σ:State b f) (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (name:Nat→Nat) : Prop where
  count:index σ 5=index σ 6+(queue x).length
  size:Small b (index σ 7+(queue x).length)
  values:∀t k,(queue x)[t]?=some k→
    Row sc u x σ mapping m V M name (index σ 6+t) (index σ 7+t) k

theorem goLive (L:Lines b start (setupAt pc done) prog) (atPc:σ.pc.val=start)
    (fin:Small b pc) (large:Small b 7)
    (view:View sc u x σ mapping m V M name)
    (on:queue x=j::xs) :
    ∃τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 4 ∧ τ.pc.val=pc ∧
    Runway sc u x τ mapping m V M name xs ∧ Frame σ τ := by
  have cap:Small b (start+4):=L.cap
  have room:=view.size
  have lim:=view.count
  rw [on,List.length_cons] at room lim
  have op:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,H⟩) 1:=by
    refine L.issue (i:=0) (op:=.le (.reg 5) (.reg 6) done) (show 0<4 by decide) atPc rfl ?_
    change Next.step (if index σ 5≤index σ 6 then _ else _)=_
    rw [ite_eq_right (by omega)]
  let s:=set (next σ) 3 (index σ 6+1)
  let t:=set s 4 (index s 7+1)
  have p1:(next σ).pc.val=start+1:=nextpc atPc (cap.down (by omega))
  have p2:s.pc.val=start+2:=setpc p1 (cap.down (by omega))
  have p3:t.pc.val=start+3:=setpc p2 (cap.down (by omega))
  have f:Frame σ (next σ):=⟨fun _ _ _ _ _ _=>rfl,rfl,rfl⟩
  have keep:=((f.trans (Frame.move (next σ) (large.down (by omega)) (.inl rfl) (index σ 6+1))).trans
    (Frame.move s (large.down (by omega)) (.inr (.inl rfl)) (index s 7+1))).trans (Frame.changePc t pc)
  refine ⟨go t pc,.more op (.more (L.issue (i:=1) (op:=.inc (.reg 3) (.reg 6)) (τ:=s)
    (show 1<4 by decide) p1 rfl rfl)
    (.more (L.issue (i:=2) (op:=.inc (.reg 4) (.reg 7)) (τ:=t)
    (show 2<4 by decide) p2 rfl rfl)
    (.one (L.issue (i:=3) (op:=.jump pc) (τ:=go t pc)
    (show 3<4 by decide) p3 rfl rfl)))),idx_eq fin,?_,keep⟩
  have k7:index s 7=index σ 7:=Probe.set_index large (large.down (by omega)) (by decide)
  have r7:index t 7=index σ 7:=(Probe.set_index large (large.down (by omega)) (by decide)).trans k7
  have r6:index t 6=index σ 6:=by
    unfold t s;rw [Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide),
      Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide)];rfl
  have r3:index t 3=index σ 6+1:=by
    unfold t;rw [Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide)]
    exact set_ok ((inside σ 5).down (by omega))
  have r4:index t 4=index σ 7+1:=by
    unfold t;rw [k7,set_ok (room.down (by omega))]
  constructor
  · rw [keep.keep 5 (large.down (by omega)) (by decide) (by decide) (by decide) (by decide)]
    change _=index t 3+xs.length
    omega
  · change Small _ (index t 4+xs.length)
    exact room.down (by omega)
  · change index t 6+1=index t 3;omega
  · change index t 7+1=index t 4;omega
  intro z v eq
  change Row _ _ _ _ _ _ _ _ _ (index t 6+z) (index t 7+z) v
  rw [r6,r7]
  exact (view.values z v eq).keep keep

theorem noCap (L:Lines b start (setupAt pc done) prog) (atPc:σ.pc.val=start)
    (fin:Small b done)
    (view:View sc u x σ mapping m V M name)
    (off:queue x=[]) :
    Run C I prog ⟨σ,H⟩ (.step ⟨go σ done,H⟩) 1 ∧
    (go σ done).pc.val=done ∧ first x=none := by
  refine ⟨.one (L.issue (i:=0) (op:=.le (.reg 5) (.reg 6) done) (show 0<4 by decide)
    atPc rfl ?_),idx_eq fin,(empty off).1⟩
  change Next.step (if index σ 5≤index σ 6 then _ else _)=_
  rw [view.count,off,List.length_nil,Nat.add_zero,ite_eq_left (Nat.le_refl _) ]

#print axioms goLive
#print axioms noCap
end Clock.Cap
end WordAudit

