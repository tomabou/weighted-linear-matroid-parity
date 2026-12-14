import PortChartBoundaryCofactor

/-! Price transport for one nonselected tight cell.  Every old
mask common to both endpoints stays constant over the entire chain,
including intermediate deleted coordinates. -/
namespace PortChart.Boundary
open Lean.Grind ParityRank ParityBridge ParityInsertAug ParityNonzero
set_option maxHeartbeats 3800000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M N : Nat→Nat→F} {X Y R C Z : List Nat}
  {x y i j r t : Nat}

open ParityBud ForestLine.CutShear
open ParityPivotDual (col diagonal)
open ParityTight (sep_symm)
variable {P : Type} [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {S : Nat→Nat→Bool} {q p u : Nat→P} {cs U V : List Nat}
  {a b k : Nat}

structure Exact (S : Nat→Nat→Bool) (q : Nat→P) (cs : List Nat) (p u : Nat→P)
    (x y a b : Nat) : Prop where
  left : sep S q cs x a = p x - u a
  middle : sep S q cs a b = u a + u b
  right : sep S q cs y b = p y - u b
  fixed : ∀ k∈cs,0<q k → S k x=S k y → S k a=S k x ∧ S k b=S k y

theorem exactOf (nn : ∀ k∈cs,0≤q k)
    (fee : sep S q cs x y=p x+p y)
    (left : sep S q cs x a≤p x-u a)
    (across : sep S q cs a b≤u a+u b)
    (right : sep S q cs y b≤p y-u b) :
    Exact S q cs p u x y a b := by
  have t:=triangle (S:=S) nn x a y
  have t':=triangle (S:=S) nn a b y
  have t₁:=triangle (S:=S) nn x b y
  have t₂:=triangle (S:=S) nn x a b
  have e:=sep_symm S q cs b y
  refine ⟨by grind only,by grind only,by grind only,?_⟩
  intro k mk pos same
  constructor
  · apply Classical.byContradiction
    intro bad
    have st:=strict nn mk pos same (d:=a) (fun h=>bad (h.trans same.symm))
    grind only
  · apply Classical.byContradiction
    intro bad
    have st:=strict nn mk pos same (d:=b) bad
    grind only

theorem Exact.rev (z : Exact S q cs p u x y a b) : Exact S q cs p u y x b a :=
  ⟨z.right,by rw [sep_symm,z.middle]; grind only,z.left,
    fun k mk pos same=>(z.fixed k mk pos same.symm).symm⟩

def moved (X Y : List Nat) (p : Nat→P) : Nat→P := col Y (col X p)

theorem lift (bas : Basis (column X M) X Y) (nx : X.Nodup)
    (prd : ∀L, Product X Y L M N) (nn : ∀k∈cs,0≤q k)
    (old : ParityCopyDual.Good M X U (sep S q cs) p)
    (active : ∀ i∈Y,i∉X → i∈U)
    (fe : ∀ i∈Y,∀ j∈X++U,j∉Y → N i j≠0 →
      sep S q cs i j ≤ -col X p i + col X p j)
    (mx : x∈X) (my : y∉X) (hy : y∈U) (edge : M x y≠0)
    (fee : sep S q cs x y=p x+p y)
    (missing : y∈Y → x∉Y → N y x=0) :
    ∃ a∈Y,∃ b∈X++U,b∉Y ∧ (a=x ∨ a∉X ∧ a≠y ∧ M x a≠0) ∧
      (b=y ∨ b∈X ∧ b≠x ∧ M b y≠0) ∧ N a b≠0 ∧
      Exact S q cs p (moved X Y p) x y a b := by
  obtain ⟨a,ma,b,nb,α,β,mid⟩:=step bas nx prd mx my edge missing
  have mb : b∈X++U := β.elim (fun e=>e ▸ List.mem_append_right _ hy)
    (fun h=>List.mem_append_left _ h.1)
  refine ⟨a,ma,b,mb,nb,α,β,mid,exactOf nn fee ?_ ?_ ?_⟩
  · unfold moved col
    rw [ite_eq_left ma]
    rcases α with rfl|⟨ax,_,nz⟩
    · rw [ite_eq_left mx,diagonal]
      grind only
    rw [ite_eq_right ax]
    have := old _ mx _ (active _ ma ax) nz
    grind only
  · have z:=fe _ ma _ mb nb mid
    unfold moved col
    rw [ite_eq_left ma,ite_eq_right nb]
    exact z
  · unfold moved col
    rw [ite_eq_right nb]
    rcases β with rfl|⟨xb,_,nz⟩
    · rw [ite_eq_right my,diagonal]
      grind only
    rw [ite_eq_left xb,sep_symm]
    have := old _ xb _ hy nz
    grind only

#print axioms exactOf
#print axioms Exact.rev
#print axioms lift
end PortChart.Boundary
