import WordFieldBirthRules
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

def line : List (Expr × Expr) :=
  [(.reg .outer,.reg .labels),(.reg .inner,.reg .scale),(.reg .seen,.reg .scale),
   (.reg .terms,.reg .scale),(.reg .terms,.reg .scale)]
def emit : List Code := edit 1 line 1 1 ++ edit 2 splitRow 2 2
def charge (r w m : Nat) := 4288+Dynamic.fee r w m 5+Dynamic.fee r w (m+1) 1
structure Slots (H:File b) (i j k d:Nat) : Prop extends Locations H i j k where
  instant:atReg H.env .terms d

theorem feed (s:Slots H i j k d) (c:Low32.Const H.env) :
    Dynamic.Feed H line (recipe i j k d) := by
  have one:=readReg c.one (by decide) (by decide)
  have neg:=readReg c.neg (by decide) (by decide)
  have o:=readReg s.instant (by decide) (by decide)
  exact .cons (readReg s.first (by decide) (by decide)) one
    (.cons (readReg s.second (by decide) (by decide)) neg
      (.cons (readReg s.last (by decide) (by decide)) neg (.cons o neg (.cons o neg .nil))))
theorem update (h : Enabled T sc u a) (input : WordSize.Axis.Integers sc u W)
    (p : Rows sc u a x V M dec m i j k d)
    (cover : WordRoll.Covers dec (grand u)) (big : 2*maxPrice u W≤K)
    (front tail : List Code) (pc : Small b (front.length+45))
    (tab : TripleTable H V M m r w K)
    (cfg : Published H x.val m) (src : Slots H i j k d)
    (room : RoomFor b 5 1 K w 1 1) (room2 : RoomFor b 1 1 K w 2 2)
    (sm : Small b (m+2)) :
    ∃D q V' M',Run C I (front++emit++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+46))) q ∧ q≤charge r w m ∧
      TripleTable D V' M' (m+2) r w K ∧ Published D x.val (m+2) ∧
      Patched H D x.val m ∧
      Label sc (Ground u) V' M' dec (m+2) m (bias a x) ∧
      Label sc (Ground u) V' M' dec (m+2) (m+1) (half sc (bias a x)) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) := by
  obtain ⟨z,α,one,two,A,B⟩:=rules h input p cover big
  obtain ⟨U,q,t₁,e,s₁,c₁,f₁⟩:=mutate (C:=C) (I:=I) (σ:=σ) front (edit 2 splitRow 2 2++tail)
    (pc.down (by simp [line])) tab (d':=1) (by decide) cfg one room (sm.down (by omega))
    (by simp [recipe]) (feed src cfg.fixed)
  have len : (edit 1 line 1 1).length=31 := rfl
  obtain ⟨D,q',t₂,e',s₂,c₂,f₂⟩:=mutate (C:=C) (I:=I) (σ:=σ) (front++edit 1 line 1 1) tail
    (pc.down (by simp [len,splitRow])) s₁ (d':=2) (by decide) c₁ two room2 sm (by simp) (single c₁)
  rw [List.length_append,len] at t₂
  simp only [emit,List.append_assoc] at t₁ t₂ ⊢
  refine ⟨D,_,_,_,t₁.append t₂,?_,s₂,c₂,frame cfg sm f₁ f₂,A,B,?_⟩
  · change q≤2144+Dynamic.fee r w m 5 at e
    change q'≤2144+Dynamic.fee r w (m+1) 1 at e'
    unfold charge;omega
  intro l hl
  simp only [before _ _ (show l<m+1 by omega),before _ _ hl, and_self]

#print axioms update
end Rise
end Account
end Bias
end WordRAM.Native
