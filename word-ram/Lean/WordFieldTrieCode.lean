import WordAuditFreeze
namespace WordRAM.Native.Low32.Flat.Trie
open WordWide (lit)
open Ordinary Lean.Grind Freeze ParityCode
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [DecidableEq F] {b f i n d r j k l:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ υ:State b f} {code:List Code} {h:Mem b} {ρ:Env b}
open Probe (Lines set index set_ok set_index setpc nextpc)
variable {pc q cost P N a c t:Nat} {S U V:File b}
         {op:Code} {reg:Reg} {expr:Expr} {z:Int}

def twice : Expr := .add (.reg .inner) (.reg .inner)
def two : Expr := .add (.reg .labels) (.reg .labels)
def middle : Expr := .add twice (.mul (.reg .scale) (.reg .outer))

def route (pc : Nat) : List Code :=
  [.compute false .outer (.add (.reg .terms) (.reg .old)),
   .lit .inner 1,
   .branch middle .zero (pc+4),
   .branch .zero .zero (pc+6),
   .compute false .inner twice,
   .branch .zero .zero (pc+2),
   .compute false .outer (gap .outer .inner),
   .ordinary (.inc (.reg 24) (.reg 25)),
   .branch (gap .inner .labels) .zero (pc+16),
   .compute false .inner (.quot (.reg .inner) two),
   .ordinary (.mov (.reg 24) (.ptr 24)),
   .branch (gap .inner .outer) .zero (pc+13),
   .branch .zero .zero (pc+8),
   .compute false .outer (gap .outer .inner),
   .ordinary (.inc (.reg 24) (.reg 24)),
   .branch .zero .zero (pc+8),
   .ordinary (.mov (.reg 24) (.ptr 24))]

def Slot (pc a:Nat) (op:Code) : Prop := a<17 ∧ (route pc).getD a (.ordinary .abort)=op

def Trip (C:Codec F f) (I:InputROM b f) (code:List Code) (pc a t:Nat)
    (σ τ: State b f) (S U:File b) (cost:Nat) :=
  Run C I code ⟨go σ (pc+a),S⟩ (.step ⟨go τ (pc+t),U⟩) cost

theorem Trip.join (x:Trip C I code pc a c σ τ S U q)
    (y:Trip C I code pc c t τ υ U V cost) :
    Trip C I code pc a t σ υ S V (q+cost) := Run.append x y

theorem hit (layout:Lines b pc (route pc) code) (found:Slot pc a op) :
    fetch code (go σ (pc+a))=op ∧ next (go σ (pc+a))=go σ (pc+(a+1)) := by
  have lt:=found.1
  have sz:Small b (pc+17):=layout.cap
  have hh:(go σ (pc+a)).pc.val=pc+a:=idx_eq (sz.down (by omega))
  constructor
  · unfold fetch
    rw [hh,layout.line a lt,found.2]
  rw [next,hh,Nat.add_assoc]
  rfl

theorem putAt (layout:Lines b pc (route pc) code)
    (found:Slot pc a (.compute false reg expr)) (eval:Eval S.main S.env expr z cost) :
    Trip C I code pc a (a+1) σ σ S (setReg S reg z) (cost+2) := by
  obtain ⟨r,step⟩:=hit (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r,←step]
  exact .compute eval eval.fits

theorem literal (layout:Lines b pc (route pc) code)
    (found:Slot pc a (.lit reg z)) (fit:Fits b z) :
    Trip C I code pc a (a+1) σ σ S (setReg S reg z) 1 := by
  obtain ⟨r,step⟩:=hit (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r,←step]
  exact .lit _ fit

theorem take (layout:Lines b pc (route pc) code)
    (found:Slot pc a (.branch expr .zero (pc+c))) (eval:Eval S.main S.env expr z cost)
    (yes:z≤0) : Trip C I code pc a c σ σ S S (cost+1+4) := by
  obtain ⟨r,_⟩:=hit (σ:=σ) layout found
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+a)) (H:=S) (target:=pc+c) eval Eval.zero
  unfold chosen at ev
  rw [ite_eq_left (by omega)] at ev
  refine .one ?_
  unfold Tick
  rw [r]
  exact ev

theorem pass (layout:Lines b pc (route pc) code)
    (found:Slot pc a (.branch expr .zero (pc+c))) (eval:Eval S.main S.env expr z cost)
    (miss:0<z) : Trip C I code pc a (a+1) σ σ S S (cost+1+4) := by
  obtain ⟨r,step⟩:=hit (σ:=σ) layout found
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+a)) (H:=S) (target:=pc+c) eval Eval.zero
  unfold chosen at ev
  rw [ite_eq_right (by omega),step] at ev
  refine .one ?_
  unfold Tick
  rw [r]
  exact ev

theorem advanceAt (layout:Lines b pc (route pc) code)
    (found:Slot pc a (.ordinary (.inc (.reg 24) (.reg j)))) :
    Trip C I code pc a (a+1) σ (set σ 24 (index σ j+1)) S S 1 := by
  obtain ⟨r,step⟩:=hit (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r]
  have ev:=Do.core (C:=C) (I:=I) (σ:=go σ (pc+a)) (H:=S) (.inc (.reg 24) (.reg j))
  change Do C I (go σ (pc+a)) S _ (.step ⟨set (go σ (pc+a)) 24 (index σ j+1),S⟩) _ at ev
  have eq : set (go σ (pc+a)) 24 (index σ j+1) = go (set σ 24 (index σ j+1)) (pc+(a+1)) := by
    unfold Probe.set si
    rw [step]
    rfl
  rw [eq] at ev
  exact ev

theorem followAt (layout:Lines b pc (route pc) code)
    (found:Slot pc a (.ordinary (.mov (.reg 24) (.ptr 24)))) :
    Trip C I code pc a (a+1) σ (set σ 24 (index σ (index σ 24))) S S 1 := by
  obtain ⟨r,step⟩:=hit (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r]
  have ev:=Do.core (C:=C) (I:=I) (σ:=go σ (pc+a)) (H:=S) (.mov (.reg 24) (.ptr 24))
  change Do C I (go σ (pc+a)) S _ (.step ⟨set (go σ (pc+a)) 24 (labelAt σ (.ptr 24)),S⟩) _ at ev
  have ptr : labelAt σ (.ptr 24)=index σ (index σ 24):=by
    have h : idx b (index σ 24) = σ.ix (idx b 24):=Fin.ext (idx_eq (σ.ix (idx b 24)).isLt)
    change (σ.ix (σ.ix (idx b 24))).val=(σ.ix (idx b (index σ 24))).val
    rw [h]
  rw [ptr] at ev
  have eq : set (go σ (pc+a)) 24 (index σ (index σ 24)) = go (set σ 24 (index σ (index σ 24))) (pc+(a+1)) := by
    unfold Probe.set si
    rw [step]
    rfl
  rw [eq] at ev
  exact ev

#print axioms followAt
end WordRAM.Native.Low32.Flat.Trie
