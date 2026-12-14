import PeelCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A refinement invariant for the two-bank program. Only r[0..26]
and a[lo..hi) are mapped to machine indices. Writes are checked, not
assumed to be harmless because the post-state is well formed. -/
namespace PeelImage
open Lean.Grind PeelCode StencilPivotWindow StencilPivotCursor StencilPort
  ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store eval)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {t : Table} {s : Store F} {N w D p q k i : Nat} {b : State}

def scope (s : Store F) (N p q : Nat) : Scope :=
  ⟨N,p,q,PortForcedMatch.lit (eval s)⟩
def begin (x : Tape F) : State := ⟨fun k => x.ix (22+k),x.ix⟩

structure Image (t : Table) (s : Store F) (N w D p q : Nat) (x y : Tape F)
    (b : State) : Prop where
  live : Buffer t s N w D y
  lower : key D N≤p
  upper : q≤y.ix (header t+1)
  reg : ∀ i, i<27 → y.ix (22+i)=b.r i
  data : ∀ i, p≤i → i<q → y.ix i=b.a i
  fixed : ∀ i, header t≤i → i<p ∨ q≤i → y.ix i=x.ix i
  field : ∀ i, 3≤i → y.mem i=x.mem i

section
omit [DecidableEq F]

theorem Image.init (live : Buffer t s N w D x) (low : key D N≤p) (high : q≤x.ix (header t+1)) :
    Image t s N w D p q x x (begin x) :=
  ⟨live,low,high,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Image.regWrite (u : Image t s N w D p q x y b) (h : k<27) (v : Nat) :
    Image t s N w D p q x (setI y (22+k) v) (b.set k v) := by
  have a := ceiling t
  have l := bounds u.live
  have g := u.lower
  have f (j : Nat) (hj : j≠22+k) : (setI y (22+k) v).ix j=y.ix j := if_neg hj
  refine ⟨keep u.live (fun _ _ => f _ (by omega)) (fun _ _ => rfl),g,?_,?_,
    fun _ _ _ => (f _ (by omega)).trans (u.data _ (by omega) (by omega)),
    fun _ hi hj => (f _ (by omega)).trans (u.fixed _ hi hj),u.field⟩
  · rw [f _ (by omega)];exact u.upper
  intro i hi
  simp [setI,put,u.reg i hi]

theorem Image.areaWrite (u : Image t s N w D p q x y b) (hp : p≤i) (hq : i<q) (v : Nat) :
    Image t s N w D p q x (setI y i v) (b.store i v) := by
  have a := ceiling t
  have l := bounds u.live
  have g := u.lower
  have up := u.upper
  have f (j : Nat) (hj : j≠i) : (setI y i v).ix j=y.ix j := if_neg hj
  refine ⟨keep u.live (fun _ _ => f _ (by omega)) (fun _ _ => rfl),g,?_,
    fun _ hj => (f _ (by omega)).trans (u.reg _ hj),?_,
    fun _ hi hj => (f _ (by omega)).trans (u.fixed _ hi hj),u.field⟩
  · rw [f _ (by omega)];exact up
  intro j hi hj
  simp [setI,put,u.data j hi hj]

theorem Image.read (u : Image t s N w D p q x y b) (g : StencilShearScalar.Preserve y z)
    (m : ∀ j, 3≤j → z.mem j=y.mem j) : Image t s N w D p q x z b := by
  have a := ceiling t
  have l := bounds u.live
  have low := u.lower
  have f (j : Nat) (h : 22≤j) := g.fixed j (Or.inr (Or.inr h))
  exact ⟨g.live u.live,low,by rw [f _ (by omega)];exact u.upper,
    fun _ hi => (f _ (by omega)).trans (u.reg _ hi),
    fun _ hi hj => (f _ (by omega)).trans (u.data _ hi hj),
    fun _ hi hj => (f _ (by omega)).trans (u.fixed _ hi hj),
    fun _ hi => (m _ hi).trans (u.field _ hi)⟩

end

open ParityCode (Inst)
def instr : PeelCode.Op → Inst
  | .set d v => .lit (.reg (22+d)) v
  | .mov d a => .mov (.reg (22+d)) (.reg (22+a))
  | .inc d => .inc (.reg (22+d)) (.reg (22+d))
  | .dec d => .dec (.reg (22+d)) (.reg (22+d))
  | .get d a => .mov (.reg (22+d)) (.ptr (22+a))
  | .save d a => .mov (.ptr (22+d)) (.reg (22+a))

def move (y : Tape F) : PeelCode.Op → Tape F
  | .set d v => setI y (22+d) v
  | .mov d a => setI y (22+d) (y.ix (22+a))
  | .inc d => setI y (22+d) (y.ix (22+d)+1)
  | .dec d => setI y (22+d) (y.ix (22+d)-1)
  | .get d a => setI y (22+d) (y.ix (y.ix (22+a)))
  | .save d a => setI y (y.ix (22+d)) (y.ix (22+a))

theorem Image.move (u : Image t s N w D p q x y b) {a : PeelCode.Op}
    (ok : a.ok=true) (safe : a.safe (scope s N p q) b) :
    Image t s N w D p q x (PeelImage.move y a) (exec b a) := by
  cases a <;> simp [PeelCode.Op.ok] at ok <;> simp only [PeelImage.move,exec]
  · exact u.regWrite ok _
  · rw [u.reg _ ok.2];exact u.regWrite ok.1 _
  · rw [u.reg _ ok];exact u.regWrite ok _
  · rw [u.reg _ ok];exact u.regWrite ok _
  · rw [u.reg _ ok.2,u.data _ safe.1 safe.2]
    exact u.regWrite ok.1 _
  · rw [u.reg _ ok.1,u.reg _ ok.2]
    exact u.areaWrite safe.1 safe.2 _

#print axioms Image.move
#print axioms Image.read
end PeelImage
