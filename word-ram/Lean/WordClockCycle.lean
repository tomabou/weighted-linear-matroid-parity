import WordClockPop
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

namespace Clock.Cycle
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

open Cuts (Frame pop seek)
open WordClockJump (Good)
variable {color J:Nat→Nat} {win fail:Nat}


def loc (base p:Nat) := base+3*p

structure Array (σ:State b f) (base:Nat) (xs:List Nat) (color J name:Nat→Nat) : Prop where
  lo:7<base
  hi:Small b (loc base xs.length)
  cells:∀p i,xs[p]?=some i→
    index σ (loc base p)=color i ∧
    index σ (loc base p+1)=loc base (J p) ∧
    index σ (loc base p+2)=name i

theorem Array.keep (a:Array σ base xs color J name) (e:Frame σ τ) :
    Array τ base xs color J name := by
  refine ⟨a.lo,a.hi,?_⟩
  intro p i hit
  have :=a.lo
  have := (List.getElem?_eq_some_iff.mp hit).choose
  have room:=a.hi
  unfold loc at *
  rw [e.keep _ (room.down (by omega)) (by omega) (by omega),
      e.keep _ (room.down (by omega)) (by omega) (by omega),
      e.keep _ (room.down (by omega)) (by omega) (by omega)]
  exact a.cells _ _ hit

def code (pc win fail:Nat) : List Code := [
  .ordinary (.le (.reg 4) (.reg 6) fail),
  .ordinary (.le (.ptr 6) (.reg 5) (pc+3)),
  .ordinary (.jump (pc+7)),
  .ordinary (.le (.reg 5) (.ptr 6) (pc+5)),
  .ordinary (.jump (pc+7)),
  .ordinary (.inc (.reg 6) (.reg 6)),
  .ordinary (.mov (.reg 6) (.ptr 6)),
  .ordinary (.le (.reg 4) (.reg 6) fail),
  .ordinary (.inc (.reg 6) (.reg 6)),
  .ordinary (.inc (.reg 6) (.reg 6)),
  .ordinary (.mov (.reg 7) (.ptr 6)),
  .ordinary (.inc (.reg 6) (.reg 6)),
  .ordinary (.jump win)]

theorem leap (L:Lines b pc (code pc win fail) prog) (atPc:σ.pc.val=pc+5)
    (a:Array σ base xs color J name) (hit:xs[p]?=some i)
    (ptr:index σ 6=loc base p) :
    ∃t,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 2 ∧ t.pc.val=pc+7 ∧
      index t 6=loc base (J p) ∧ Frame σ t := by
  have cap:Small b (pc+13):=L.cap
  have lo:=a.lo
  have hi:=a.hi
  have := (List.getElem?_eq_some_iff.mp hit).choose
  have room:Small b (index σ 6+1):=by rw [ptr];exact hi.down (by unfold loc;omega)
  let s:=set σ 6 (index σ 6+1)
  have ms:Frame σ s:=Frame.move σ (by exact hi.down (by unfold loc;omega)) (.inl rfl) _
  have read:labelAt s (.ptr 6)=loc base (J p):=by
    rw [value,show index s 6=index σ 6+1 from set_ok room,ptr,((a.keep ms).cells _ _ hit).2.1]
  let t:=set s 6 (labelAt s (.ptr 6))
  have mt:Frame s t:=Frame.move s (hi.down (by unfold loc;omega)) (.inl rfl) _
  have p6:s.pc.val=pc+6:=setpc atPc (cap.down (by omega))
  have p7:t.pc.val=pc+7:=setpc p6 (cap.down (by omega))
  exact ⟨t,.more (L.issue (i:=5) (op:=.inc (.reg 6) (.reg 6)) (τ:=s)
    (show 5<13 by decide) atPc rfl rfl) (.one (L.issue (i:=6) (op:=.mov (.reg 6) (.ptr 6))
    (τ:=t) (show 6<13 by decide) p6 rfl rfl)),p7,
    (set_ok (show Small b (labelAt s (.ptr 6)) from (s.ix _).isLt)).trans read,ms.trans mt⟩

theorem take (L:Lines b pc (code pc win fail) prog) (atPc:σ.pc.val=pc+8) (fin:Small b win)
    (a:Array σ base xs color J name) (hit:xs[p]?=some i)
    (ptr:index σ 6=loc base p) :
    ∃t,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 5 ∧ t.pc.val=win ∧
      index t 6=loc base (p+1) ∧ index t 7=name i ∧ Frame σ t := by
  have cap:Small b (pc+13):=L.cap
  have lo:=a.lo
  have hi:=a.hi
  have := (List.getElem?_eq_some_iff.mp hit).choose
  have six:Small b 6:=hi.down (by unfold loc;omega)
  have seven:Small b 7:=hi.down (by unfold loc;omega)
  let s:=set σ 6 (index σ 6+1)
  have ms:Frame σ s:=Frame.move σ six (.inl rfl) _
  have s6:index s 6=loc base p+1:=by
    unfold s;rw [ptr,set_ok (hi.down (by unfold loc;omega))]
  let t:=set s 6 (index s 6+1)
  have mt:Frame s t:=Frame.move s six (.inl rfl) _
  have t6:index t 6=loc base p+2:=by
    unfold t;rw [s6,set_ok (hi.down (by unfold loc;omega))]
  have read:labelAt t (.ptr 6)=name i:=by
    rw [value,t6,((a.keep (ms.trans mt)).cells _ _ hit).2.2]
  let v:=set t 7 (labelAt t (.ptr 6))
  have mv:Frame t v:=Frame.move t seven (.inr rfl) _
  have v6:index v 6=loc base p+2:=by unfold v;rw [Probe.set_index six seven (by decide),t6]
  have v7:index v 7=name i:=(set_ok (show Small b (labelAt t (.ptr 6)) from (t.ix _).isLt)).trans read
  let y:=set v 6 (index v 6+1)
  have my:Frame v y:=Frame.move v six (.inl rfl) _
  have y6:index y 6=loc base (p+1):=by
    unfold y;rw [v6,set_ok (hi.down (by unfold loc;omega))];unfold loc;omega
  have y7:index y 7=name i:=by unfold y;rw [Probe.set_index seven six (by decide),v7]
  have p9:s.pc.val=pc+9:=setpc atPc (cap.down (by omega))
  have p10:t.pc.val=pc+10:=setpc p9 (cap.down (by omega))
  have p11:v.pc.val=pc+11:=setpc p10 (cap.down (by omega))
  have p12:y.pc.val=pc+12:=setpc p11 (cap.down (by omega))
  have e:=((ms.trans mt).trans mv).trans my
  refine ⟨go y win,?_,idx_eq fin,y6,y7,⟨e.keep,e.data,e.out⟩⟩
  exact .more (L.issue (i:=8) (op:=.inc (.reg 6) (.reg 6)) (τ:=s) (show 8<13 by decide) atPc rfl rfl)
    (.more (L.issue (i:=9) (op:=.inc (.reg 6) (.reg 6)) (τ:=t) (show 9<13 by decide) p9 rfl rfl)
    (.more (L.issue (i:=10) (op:=.mov (.reg 7) (.ptr 6)) (τ:=v) (show 10<13 by decide) p10 rfl rfl)
    (.more (L.issue (i:=11) (op:=.inc (.reg 6) (.reg 6)) (τ:=y) (show 11<13 by decide) p11 rfl rfl)
    (.one (L.issue (i:=12) (op:=.jump win) (show 12<13 by decide) p12 rfl rfl)))))

#print axioms take
#print axioms leap
end Clock.Cycle
end WordAudit
