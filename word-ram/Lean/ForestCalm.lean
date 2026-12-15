import ForestGuided

/-! Once a clipped parent-to-interior row has been erased,
a second strong contact is impossible at *any* current sender.
This includes newly activated candidates of reversed multi-port
blocks. The conclusion concerns the full post-edit roster; it
does not presuppose its injectivity or the uniqueness of its next
meeting. -/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack
  ParityExplore
variable {F P : Type} [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {s : Book P} {c : Cutout} {t d i j k r x y : Nat} {sc : Scalars P}
  {b : Units s.g Nat}

def Calm (s : Book P) {F : Type} [Field F] (M : Nat → Nat → F) :=
  ∀ i j, s.g.role i = .plus → s.g.role j = .plus →
    s.g.block i ≠ s.g.block j → s.g.h i + s.g.h j = 0 → ¬Touch M i j

theorem Catalogue.calm [Field F] {M : Nat → Nat → F} (h : s.Catalogue sc)
    (prev : b.prev = s.prev) (depth : b.depth = s.depth)
    (f : Fork b x y c) (different : s.g.block x ≠ s.g.block y)
    (touch : s.g.h x + s.g.h y = 0) (free : s.fresh t d)
    (gone : ∀ r, s.before c = some r → ∀ z, s.keep c z → ¬Touch M r z) :
    (s.fold c t d).Calm M := by
  have a := h.plan prev depth f free
  have u := h.rotate prev depth f touch free
  intro i j mi mj ne eq
  have sx := finish f.left
  have sy := finish f.right
  have mx := a.retained h sx
  have my := a.retained h sy
  have new := eq.trans touch.symm
  rw [←a.oldHeight (h.candidate sx),←a.oldHeight (h.candidate sy)] at new
  have cases' := f.outlets different
  rw [prev] at cases'
  rcases cases' with ⟨kx,ky⟩|⟨kx,p⟩|⟨ky,p⟩
  · have lx := (a.oldKey (h.candidate sx)).trans ((a.keyTest x).mpr kx)
    have ly := (a.oldKey (h.candidate sy)).trans ((a.keyTest y).mpr ky)
    apply u.sameUnit mi mj mx my ne (lx.trans ly.symm) new
    intro r pr z mz pz
    rw [lx] at pz pr
    have before : s.before c = some r := by simpa only [fold,ite_true] using pr
    have no := gone r before z ((a.atLeader h z).mp ⟨mz,pz⟩)
    exact ⟨fun e => no e.symm,no⟩
  · have out := (a.incoming y p).2.1
    have dxy : (s.fold c t d).g.block x ≠ (s.fold c t d).g.block y := by
      rw [a.oldKey (h.candidate sx),a.oldKey (h.candidate sy),
        (a.keyTest x).mpr kx,Ne,Eq.comm,a.keyTest]
      exact out
    have no := gone y p x (a.keptPlus h sx kx)
    rcases u.uniquePair mi mj mx my ne dxy new with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun e => no e.symm
    exact no
  have out := (a.incoming x p).2.1
  have dxy : (s.fold c t d).g.block x ≠ (s.fold c t d).g.block y := by
    rw [a.oldKey (h.candidate sx),a.oldKey (h.candidate sy),
      (a.keyTest y).mpr ky,Ne,a.keyTest]
    exact out
  have no := gone x p y (a.keptPlus h sy ky)
  rcases u.uniquePair mi mj mx my ne dxy new with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no
  exact fun e => no e.symm

#print axioms Catalogue.calm

end ForestLine.Executable.Book
