import WordClockSortExact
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

namespace Clock.Cuts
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

def b₁ (up:Bool) : Adr := if up then .reg 4 else .reg 3
def b₂ (up:Bool) : Adr := if up then .reg 5 else .ptr 6
def b₃ (up:Bool) : Adr := if up then .reg 3 else .reg 4
def b₄ (up:Bool) : Adr := if up then .ptr 6 else .reg 5
def plan (up:Bool) := Virtual.args (b₁ up) (b₂ up) (b₃ up) (b₄ up)

def code (up:Bool) (pc stop:Nat) : List Code := [
  .ordinary (.mov (.reg 6) (.ptr 7)),
  .ordinary (.inc (.reg 7) (.reg 7)),
  .ordinary (.le (.ptr 7) (.reg 2) (pc+8)),
  .prepare (plan up),
  .branch Alias.digitRow Alias.compareGram (pc+6),
  .ordinary (.inc (.reg 7) (.reg 7)),
  .ordinary (.mov (.reg 7) (.ptr 7)),
  .ordinary (.jump pc),
  .ordinary (.mov (.reg 6) (.reg 6)),
  .ordinary (.jump stop)]

structure Desk (sc:Scalars P) (u:Input F P) (x:Sheet F P) (lane sideBit up:Bool) (test:Nat→Bool)
    (H:File b) (name:Nat→Nat) (mapping:Coord→Option Nat)
    (K m r w r₁ r₂ r₃:Nat) (V:Store) (M:Nat→Int) : Prop where
  table : Virtual.Table H V M m r w K
  order : (WordRAM.order r w).filterMap mapping=(Ground u).reverse
  covers : ∀ c j,mapping c=some j → j∈Ground u
  size : Small b (8*K)
  room : Room b 8 1 16 w
  rows : ∀ i∈raw x lane sideBit, ∃ X Y L R S T,
    Quote sc u x X L R ∧ Quote sc u x Y S T ∧
    Alarm.Label sc (Ground u) V M mapping m r₁ L ∧
    Alarm.Label sc (Ground u) V M mapping m (name i) R ∧
    Alarm.Label sc (Ground u) V M mapping m r₂ S ∧
    Alarm.Label sc (Ground u) V M mapping m r₃ T ∧
    test i = if up then decide (Y≤X) else decide (X≤Y)

def fork (σ:State b f) (pc:Nat) (takeRight:Prop) [Decidable takeRight] :=
  if takeRight then go σ (pc+6) else set (go σ (pc+5)) 7 (index σ 7+1)

theorem decideAt (L:Lines b pc (code up pc stop) prog) (atPc:σ.pc.val=pc+3)
    (eq:Desk sc u x lane sideBit up test H name mapping K m r w r₁ r₂ r₃ V M)
    (mi:i∈raw x lane sideBit) (li:labelAt σ (.ptr 6)=name i)
    (aa:index σ 3=r₁) (bb:index σ 4=r₂) (cc:index σ 5=r₃) :
    ∃Y t,Run C I prog ⟨σ,H⟩
      (.step ⟨fork σ pc (test i=true),Y⟩) t ∧
      Desk sc u x lane sideBit up test Y name mapping K m r w r₁ r₂ r₃ V M ∧
      t≤269+2427*r+209*w := by
  have cap:Small b (pc+10):=L.cap
  have pos:(next σ).pc.val=pc+4:=nextpc atPc (cap.down (by omega))
  have pos':(next (next σ)).pc.val=pc+5:=nextpc pos (cap.down (by omega))
  have fa:WordRAM.Native.fetch prog σ=.prepare (plan up):=by
    unfold WordRAM.Native.fetch;rw [atPc,L.line _ (show 3<10 by decide)];rfl
  have fb:WordRAM.Native.fetch prog (next σ)=.branch Alias.digitRow Alias.compareGram (pc+6):=by
    unfold WordRAM.Native.fetch;rw [pos,L.line _ (show 4<10 by decide)];rfl
  obtain ⟨X,Y,L₀,R₀,S,T,h,j,z₁,z₂,z₃,z₄,o⟩:=eq.rows i mi
  rw [←li] at z₂
  rw [←aa] at z₁
  rw [←bb] at z₃
  rw [←cc] at z₄
  have act:∃t,Run C I prog ⟨σ,H⟩
      (.step ⟨if test i then go (next σ) (pc+6) else next (next σ),setup σ H (plan up)⟩) t ∧
      t≤268+2427*r+209*w ∧ Virtual.Table (setup σ H (plan up)) V M m r w K := by
    cases up
    · simpa only [plan,b₁,b₂,b₃,b₄,o, Bool.false_eq_true,ite_false,decide_eq_true_eq] using h.aliased (C:=C) (I:=I) j
        eq.table (.reg 3) (.ptr 6) (.reg 4) (.reg 5) _ fa fb eq.order eq.covers z₁ z₂ z₃ z₄ eq.size eq.room
    simpa only [plan,b₁,b₂,b₃,b₄,o,ite_true,decide_eq_true_eq] using j.aliased (C:=C) (I:=I) h eq.table
      (.reg 4) (.reg 5) (.reg 3) (.ptr 6) _ fa fb eq.order eq.covers z₃ z₄ z₁ z₂ eq.size eq.room
  obtain ⟨t,act,fee,e⟩:=act
  let H' := setup σ H (plan up)
  have d:Desk sc u x lane sideBit up test H' name mapping K m r w r₁ r₂ r₃ V M :=
    ⟨e,eq.order,eq.covers,eq.size,eq.room,eq.rows⟩
  unfold fork
  split
  next yes =>
    rw [ite_eq_left yes] at act
    exact ⟨H',t,act,d,by omega⟩
  next no =>
    rw [ite_eq_right no] at act
    have a:=L.issue (C:=C) (I:=I) (H:=H') (i:=5) (op:=.inc (.reg 7) (.reg 7))
      (τ:=set (next (next σ)) 7 (index σ 7+1)) (show 5<10 by decide) pos' rfl rfl
    rw [show next (next σ)=go σ (pc+5) from stepEq pos' rfl rfl rfl] at a act
    exact ⟨H',_,act.append (.one a),d,by omega⟩

#print axioms decideAt
end Clock.Cuts
end WordAudit


