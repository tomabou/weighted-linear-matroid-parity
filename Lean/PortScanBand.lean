import PortScanProtected

/-! Persistent caller scratch between the full static footprint and
the first cursor-allocation address. Nothing in the dynamic region is
counted as spare space. -/
namespace PortScanArena
open ParityCode
open PortBill (physical)
open PortScanSort (levels)
open TensorBlocks (Table)

variable {n R L Q d : Nat} {F P : Type} {x y z : Ctrl F P} {t : Table} {u : Input F P}

def mark (n R : Nat) := R+256*physical n
def dynamic (n R : Nat) := R+512*physical n

def Stays (n R : Nat) (x y : Ctrl F P) :=
  ∀ i, mark n R≤i → i<dynamic n R → y.index i=x.index i

theorem Stays.refl (n R : Nat) (x : Ctrl F P) : Stays n R x x := fun _ _ _=>rfl

theorem Stays.trans (h : Stays n R x y) (g : Stays n R y z) : Stays n R x z :=
  fun i l r=>(g i l r).trans (h i l r)

theorem Stays.atLabel (h : Stays n R x y) (j : Nat) (hj : j<256*physical n) :
    y.index (mark n R+j) = x.index (mark n R+j) :=
  h _ (Nat.le_add_right _ _) (by unfold mark dynamic;omega)

theorem separated (hn : 0<n) (hl : L≤2*physical n) (hq : Q≤physical n*physical n) :
    R+static (physical n) L≤mark n R ∧ mark n R+256*physical n=dynamic n R ∧
    dynamic n R+L*(8*levels (physical n)+4*levels (physical n))+
      Q*(4*levels (physical n))+4*levels (physical n)≤limit n R := by
  have s := fixed (Nat.mul_pos (show 0<64 by decide) hn) hl
  have f := fit hn hl hq
  change static (physical n) L≤249*physical n at s
  unfold mark dynamic limit;omega

theorem location (n R : Nat) :
    R≤mark n R ∧ mark n R+256*physical n=dynamic n R ∧ dynamic n R≤limit n R :=
  ⟨Nat.le_add_right _ _,by unfold mark dynamic;omega,band n R⟩

theorem Guard.stays (f : Guard t u x y) (a : Arena t u R x) :
    Stays u.n R x y := by
  have := location u.n R
  intro i lo hi;exact f.data a _ (by omega) (by omega)

theorem Stays.ofExterior (f : PortRecordStart.Exterior t u R x y)
    (a : Arena t u R x) (wide : 128≤StencilPort.header t) : Stays u.n R x y := by
  have := order t u
  have := below t u
  have := a.above
  intro i lo hi
  unfold mark physical at lo
  unfold physical at *
  exact f.keep i (by omega) (.inr (by unfold PortRecordStart.roles;omega)) (by omega)

theorem Stays.write {A B : Nat} (left : A≤mark n R)
    (right : dynamic n R≤B)
    (same : ∀ i, A≤i → i<B → y.index i=x.index i) : Stays n R x y := by
  have := location n R
  intro i lo hi;exact same i (by omega) (by omega)

theorem Stays.packet (a : Arena t u R x) (wide : 128≤StencilPort.header t)
    {cutoff stop : Nat} (lo : dynamic u.n R≤cutoff)
    (same : ∀ i, i<50 ∨ 100≤i ∧ (i<cutoff ∨ stop≤i) → y.index i=x.index i) :
    Stays u.n R x y := by
  have := a.above
  have := below t u
  have := location u.n R
  intro i low high;exact same i (by omega)

#print axioms separated
#print axioms Guard.stays
#print axioms Stays.ofExterior
#print axioms Stays.packet
end PortScanArena

