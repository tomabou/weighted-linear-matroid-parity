import WordBiasPublish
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
open WordClockMin (hgt)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
variable {K n d : Nat} {X Y : ParityPrice.Lex P} {α β : Nat→Int}
    {z t : Int} {v : Coord→Int} {D : File b}

def full : List (Expr × Expr) :=
  [(.reg .outer,.reg .labels),(.reg .inner,.reg .labels),(.reg .seen,.reg .scale)]

def splitRow : List (Expr × Expr) :=
  [(.add (.reg .hit) (.reg .scale),.reg .labels)]

def issue : List Code := edit 1 full 1 1 ++ edit 2 splitRow 2 2

def fee (r w m : Nat) := 4288+Dynamic.fee r w m 3+Dynamic.fee r w (m+1) 1

theorem readReg {R : Reg} (h : atReg H.env R z) (a : R≠.ti) (b : R≠.tj) :
    Dynamic.Exact H (.reg R) z :=
  fun _ t=>⟨1,var_read ((t.env R a b).trans h),by decide⟩

structure Locations (H : File b) (i j k : Nat) : Prop where
  first : atReg H.env .outer i
  second : atReg H.env .inner j
  last : atReg H.env .seen k

theorem base (s : Locations H i j k) (c : Low32.Const H.env) :
    Dynamic.Feed H full (legs i j k) := by
  have one:=readReg c.one (by decide) (by decide)
  exact .cons (readReg s.first (by decide) (by decide)) one
    (.cons (readReg s.second (by decide) (by decide)) one
      (.cons (readReg s.last (by decide) (by decide)) (readReg c.neg (by decide) (by decide)) .nil))

theorem single (p : Published H i (m+1)) : Dynamic.Feed H splitRow [(m,1)] := by
  refine .cons ?_ (readReg p.fixed.one (by decide) (by decide)) .nil
  intro D g
  have e : atReg D.env .hit (m+1:Nat) := (g.env .hit (by decide) (by decide)).trans p.dst
  have g' : atReg D.env .scale (-1) := (g.const p.fixed).neg
  refine ⟨3,?_,by decide⟩
  rw [show (m:Int)=↑(m+1:Nat)+ -1 by omega]
  exact .add (var_read e) (var_read g') (by rw [show ↑(m+1:Nat)+ (-1:Int)=(m:Int) by omega]
                                            exact nat_fits (p.dst.small.down (by omega)))

structure Patched (H D : File b) (n m : Nat) : Prop where
  first : get D.main .gram 13 (n+1) 1=m
  second : get D.main .gram 13 (n+1) 2=(m+1:Nat)
  other : ∀p,Small b p → ∀j,Small b j → ∀k,Small b k →
    p≠13 ∨ j≠n+1 ∨ (k≠1 ∧ k≠2) → get D.main .gram p j k=get H.main .gram p j k

theorem frame {B : File b} (p : Published H n m) (sm : Small b (m+2))
    (a : B.main .gram=(put H.main .gram 13 (n+1) 1 m) .gram)
    (e : D.main .gram=(put B.main .gram 13 (n+1) 2 (m+1:Nat)) .gram) :
    Patched H D n m := by
  have s:=p.fixed.space
  have st:=s.down (show 13≤66 by decide)
  have sn:=p.src.small
  have g : Small b (m+1):=sm.down (by omega)
  have o (p' j k : Nat) (sp : Small b p') (sj : Small b j) (sk : Small b k) :
      get D.main .gram p' j k =
      if p'=13 ∧ j=n+1 ∧ k=2 then ↑(m+1:Nat)
      else if p'=13 ∧ j=n+1 ∧ k=1 then ↑m
      else get H.main .gram p' j k := by
    unfold get;rw [e];simp [put,a,idx_eq sp,idx_eq sj,idx_eq sk]
    split;exact decode (by simpa using (nat_fits g))
    split;exact decode p.dst.fit
    rfl
  refine ⟨by rw [o _ _ _ st sn (s.down (by decide))];simp,
    by rw [o _ _ _ st sn (s.down (by decide))];simp,?_⟩
  intro y sy j sj k sk ne
  rw [o _ _ _ sy sj sk];split <;> omega

/-- Two actual Gram insertions; no new scalar, digit, quotient or pairwise
inner product is supplied by the caller. The second reads the first. -/
theorem update (h : Enabled T sc u a) (input : WordSize.Axis.Integers sc u W)
    (p : Supply sc u a x V M dec m i j k)
    (cover : WordRoll.Covers dec (grand u)) (big : 2*maxPrice u W≤K)
    (front tail : List Code) (pc : Small b (front.length+37))
    (tab : TripleTable H V M m r w K)
    (cfg : Published H x.val m) (src : Locations H i j k)
    (room : RoomFor b 3 1 K w 1 1) (room2 : RoomFor b 1 1 K w 2 2)
    (sm : Small b (m+2)) :
    ∃D q V' M',Run C I (front++issue++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+38))) q ∧ q≤fee r w m ∧
      TripleTable D V' M' (m+2) r w K ∧ Published D x.val (m+2) ∧
      Patched H D x.val m ∧
      Label sc (Ground u) V' M' dec (m+2) m (bias a x) ∧
      Label sc (Ground u) V' M' dec (m+2) (m+1) (half sc (bias a x)) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) := by
  obtain ⟨z,α,one,two,A,B⟩:=rules h input p cover big
  obtain ⟨U,q,t₁,e,s₁,c₁,f₁⟩:=mutate (C:=C) (I:=I) (σ:=σ) front (edit 2 splitRow 2 2++tail)
    (pc.down (by simp [full])) tab (d':=1) (by decide) cfg one room (sm.down (by omega))
    (by simp [legs]) (base src cfg.fixed)
  have len : (edit 1 full 1 1).length=23 := rfl
  obtain ⟨D,q',t₂,e',s₂,c₂,f₂⟩:=mutate (C:=C) (I:=I) (σ:=σ) (front++edit 1 full 1 1) tail
    (pc.down (by simp [len,splitRow])) s₁ (d':=2) (by decide) c₁ two room2 sm (by simp) (single c₁)
  rw [List.length_append,len] at t₂
  simp only [issue,List.append_assoc] at t₁ t₂ ⊢
  refine ⟨D,_,_,_,t₁.append t₂,?_,s₂,c₂,frame cfg sm f₁ f₂,A,B,?_⟩
  · change q≤2144+Dynamic.fee r w m 3 at e
    change q'≤2144+Dynamic.fee r w (m+1) 1 at e'
    unfold fee;omega
  intro l hl
  simp only [before _ _ (show l<m+1 by omega),before _ _ hl, and_self]

#print axioms update
end Bias
end WordRAM.Native
