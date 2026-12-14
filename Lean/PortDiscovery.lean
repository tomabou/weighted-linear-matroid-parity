import PortGrowthBridge

/-! The executable gate decision installs a genuine ordinary GrowthRun node. Tied endpoints are a same-parent collision, not an augmentation. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open ParityGrowth (frame ids source start)
open ParityGrowthRun (install fresh)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y : Ctrl F P} {i j r s k : Nat}

abbrev graph (u : Input F P) (x : Ctrl F P) :=
  ParityPricePlain.graph (labelsFor u) (table u x) (shifted u x).h (best x)

def reached (u : Input F P) (x : Ctrl F P) (r s : Nat) :=
  frame (labelsFor u) (roots u) (shifted u x).h (install start r s)

omit [DecidableEq F] in
theorem prospective (h : Ready sc u x) (even : u.m%2=0) (c : Contact u x r s) :
    fresh (labelsFor u) (roots u) (shifted u x).h start r s := by
  obtain ⟨_,p,q,_⟩ := point h.beginState even (i:=r) (j:=s) c.1
  have l := (shape h.beginState even (i:=r) (j:=s) c.1).2.2.2
  have size := totalColumns u even
  unfold fresh
  rw [frameCurrent even,namesRange,List.mem_range]
  exact ⟨p,q,by unfold span at size;omega⟩

theorem visible (h : Ready sc u x) (even : u.m%2=0) (c : Contact u x r s) :
    (graph u x).edge r s := by
  obtain ⟨row,col⟩ := h.beginState.ready.panel r s c.1
  have off := (point h.beginState even (i:=r) (j:=s) c.1).1
  exact (ParityPricePlain.crossing (labelsFor u) (i:=r) (j:=s) off).mpr ⟨.inl ⟨row,col,c.1⟩,c.2⟩

theorem installed (h : Ready sc u x) (even : u.m%2=0) (c : Contact u x r s) :
    ParityGrowth.Law (labelsFor u) (roots u) (shifted u x).h (graph u x) (install start r s) ∧
      (ParityGrowthRun.vacant (labelsFor u) (install start r s)).length <
        (ParityGrowthRun.vacant (labelsFor u) start).length := by
  have f := prospective h even c
  exact ⟨ParityGrowthRun.discover (ParityGrowth.initial _ _ _ _) f (visible h even c),
    ParityGrowthRun.descends f⟩

omit [DecidableEq F] in
theorem incoming (h : Ready sc u x) (even : u.m%2=0) (c : Contact u x r s) :
    (reached u x r s).role s = .minus := by
  have f := prospective h even c
  have inner := (ParityGrowthRun.idle f).1
  simp [reached,frame,inner,f.2.2,install]

def PairMerge (u : Input F P) (x : Ctrl F P) (r s k : Nat) :=
  ParityGuard.Strong (reached u x r s) r k ∧ (graph u x).edge r k ∧
  (install start r s).parent (k/2) = some r ∧ (install start r s).parent (r/2) = none

theorem doubled (h : Ready sc u x) (even : u.m%2=0) (c : Contact u x r s) (d : Contact u x r k)
    (same : k/2=s/2) (other : k≠s) :
    PairMerge u x r s k ∧ ¬ParityGuard.Closed (reached u x r s) (table u x).M := by
  have f := prospective h even c
  have neq : r/2 ≠ s/2 := ParityGrowthRun.otherLine f f.1
  have off : ParityGuard.Outside (reached u x r s) r k := by
    change r/2 ≠ k/2
    rw [same]; exact neq
  have sr : (reached u x r s).role r = .plus := ParityGrowthRun.stable f f.1
  have sk : (reached u x r s).role k = .plus := by
    unfold reached
    rw [ParityGrowth.plus,same]
    exact ⟨f.2.2,.inr (by simp [install,other])⟩
  exact ⟨⟨⟨off,sr,sk⟩,visible h even d,by simp [install,same],by simp [install,neq,start]⟩,
    fun closed => d.1 (closed r k off (.inl ⟨sr,sk⟩) d.2)⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq F] in
theorem lone (h : Ready sc u x) (even : u.m%2=0) (w : AtBest u x i j)
    (c : Contact u x (root u i) s)
    (only : ∀ b, b ≤ 1 → Firing u x i j b → 2*j+b=s) :
    ParityGuard.Closed (reached u x (root u i) s) (table u x).M := by
  intro a b _ converge tight
  apply Classical.byContradiction
  intro nz
  have ct : Contact u x a b := ⟨nz,tight⟩
  obtain ⟨rfl',key⟩ := contactUnique h even w ct
  subst a
  have m : b=2*j+b%2 := by omega
  have edge : Contact u x (root u i) (2*j+b%2) := by rwa [←m]
  have current := only _ (by omega) ((onPair h even w (b:=b%2) (by omega)).mp edge)
  have : b=s := m.trans current
  subst b
  have inner := incoming h even c
  unfold ParityGuard.Converging at converge
  rw [inner] at converge
  simp at converge

def DecodedGate (u : Input F P) (x : Ctrl F P) (i j : Nat) : Prop :=
  let r := root u i
  let s := 2*j+x.index 18
  x.index 18 ≤ 1 ∧ Contact u x r s ∧
    ((x.index 19 = 0 ∧ ParityGuard.Closed (reached u x r s) (table u x).M) ∨
      (x.index 19 = 1 ∧ x.index 18 = 0 ∧ PairMerge u x r s (2*j+1) ∧
        ¬ParityGuard.Closed (reached u x r s) (table u x).M))

theorem decoded (h : Ready sc u x) (even : u.m%2=0) (w : AtBest u x i j)
    (flags : Flags u x x i j) : DecodedGate u x i j := by
  simp only [DecodedGate]
  rcases flags with ⟨g,a,l,r⟩|⟨g,a,l,r⟩|⟨g,a,l,r⟩
  · rw [g]
    have c := (onPair h even w (b:=0) (by decide)).mpr l
    refine ⟨by decide,c,.inl ⟨a,lone h even w c ?_⟩⟩
    intro b hb f
    have : b≠1 := fun e => r (e ▸ f)
    omega
  · rw [g]
    have c := (onPair h even w (b:=1) (by decide)).mpr r
    refine ⟨by decide,c,.inl ⟨a,lone h even w c ?_⟩⟩
    intro b hb f
    have : b≠0 := fun e => l (e ▸ f)
    omega
  · rw [g]
    have c := (onPair h even w (b:=0) (by decide)).mpr l
    have d := (onPair h even w (b:=1) (by decide)).mpr r
    exact ⟨by decide,c,.inr ⟨a,rfl,doubled h even c d (by omega) (by omega)⟩⟩

#print axioms installed
#print axioms doubled
#print axioms decoded
end PortEvent
