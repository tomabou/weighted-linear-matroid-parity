import PortChartExposureSweep
import PortChartIsolation

/-! Older cuts cannot acquire a newly named exterior port during a
fold. An inserted border can copy only an old contact to the
fold's stem or mouth, and their old blocks separate it from the cut. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityProjection
open ForestLine.Executable
open ForestLine (Touch)
open ParityInsert (create border external alpha)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600

variable {F : Type} [Field F] {M : Nat→Nat→F} {U : Nat→Bool}
  {r g t b i j : Nat}

def sources (M : Nat→Nat→F) (U : Nat→Bool) (r g i j : Nat) : Prop :=
  Touch M i j ∨ (U i=true ∧ Touch M i r) ∨ (U i=false ∧ Touch M i g)

theorem columnSource (it : i≠t) (ib : i≠b)
    (edge : Touch (create false U U M r g t b) i j) :
    sources M U r g i j := by
  rcases edge with left|right
  · simp only [create,Bool.false_eq_true,ite_false,border,ite_eq_right it] at left
    have seek (ne : external U M g i≠0) : sources M U r g i j := by
      unfold external at ne
      by_cases inU : U i=true
      · exact False.elim (ne (ite_eq_left inU))
      have out : U i=false := Bool.eq_false_iff.mpr inU
      exact .inr (.inr ⟨out,.inl (by simpa [external,out] using ne)⟩)
    split at left
    · exact seek left
    by_cases old : M i j=0
    · exact seek (fun no=>by rw [old,no] at left; exact left (by grind))
    exact .inl (.inl old)
  simp only [create,Bool.false_eq_true,ite_false,border,ite_eq_right ib] at right
  have seek (ne : alpha U M r g i≠0) : sources M U r g i j := by
    unfold alpha at ne
    by_cases inU : U i=true
    · refine .inr (.inl ⟨inU,.inr ?_⟩)
      intro zero
      rw [ite_eq_left inU,zero] at ne
      exact ne (by rw [Field.div_eq_mul_inv];grind)
    exact False.elim (ne (ite_eq_right inU))
  split at right
  · exact seek right
  by_cases old : M j i=0
  · exact seek (fun no=>by rw [old,no] at right; exact right (by grind))
  exact .inl (.inr old)

theorem borderSource (row : Bool) (it : i≠t) (ib : i≠b)
    (edge : Touch (create row U U M r g t b) i j) :
    sources M U r g i j := by
  cases row
  · exact columnSource it ib edge
  have turnHit : Touch (create false U U (turn M) r g b t) i j := by
    rcases edge with a|a
    · exact .inr (by rwa [←ParityInsert.transpose])
    exact .inl (by rwa [←ParityInsert.transpose])
  rcases columnSource ib it turnHit with a|⟨a,k⟩|⟨a,k⟩
  · exact .inl a.symm
  · exact .inr (.inl ⟨a,k.symm⟩)
  exact .inr (.inr ⟨a,k.symm⟩)

variable {P : Type} [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z : Frontline F P} {w : Books P}
  {a : Desk F P} {mark : Nat→Option Nat} {c : Cutout} {k x y : Nat}

theorem outsideByBlock (net : Network u a mark w) (mk : k∈w.cs)
    (inside : w.sets k i=true) (off : a.s.g.block i≠a.s.g.block j) :
    cabin w k j=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases cabin_iff.mp h with on|rb
  · exact off (net.loc.block k mk _ _ inside on)
  have kOn := (net.tipData mk).2
  have pair : a.s.g.block (w.tip k)=a.s.g.block (bud w k) := by
    have eq := net.inner k mk
    unfold Books.tip bud
    split <;> grind
  exact off ((net.loc.block k mk _ _ inside kOn).trans (pair.trans (congrArg a.s.g.block rb.symm)))

theorem folderOld (mk : k∈w.cs) :
    (w.folder a c t b).sets k=w.sets k ∧ (w.folder a c t b).link k=w.link k := by
  unfold Books.folder
  split
  · exact ⟨rfl,rfl⟩
  obtain ⟨link,sets,_⟩ := Books.atOld
    (w:=w) (k:=Desk.spare w.cs) (fun m=>Nat.lt_irrefl _ (Desk.spareGt m)) mk
  exact ⟨sets,link⟩

theorem oldCabin (mk : k∈w.cs) :
    cabin (w.folder a c t b) k=cabin w k := by
  obtain ⟨sets,link⟩ := folderOld (a:=a) (c:=c) (t:=t) (b:=b) mk
  funext i
  simp only [cabin,bud,sets,link]
  rfl

theorem clipSource (fresh : a.shelf.Fresh (a.tag c t b))
    (it : i∈a.shelf.axes) (stem : a.s.before c=some r)
    (edge : Touch (a.clip c t b).shelf.M i j) :
    sources a.shelf.M (a.tag c t b).inside r (a.tag c t b).gate i j := by
  obtain ⟨noT,noB⟩ := Shelf.freed fresh it
  let d := a.tag c t b
  have st : d.stem=some r := stem
  change Touch (a.shelf.applyClip d).M i j at edge
  rw [Shelf.applyClip,st] at edge
  dsimp only at edge
  split at edge
  · exact borderSource false noT noB edge
  exact borderSource true noB noT edge

theorem exposedFold (base : OpenPhase sc u s w)
    (fork : Fork base.base.armed.ready.live.family x y c)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) (mk : k∈w.cs)
    (inn : w.sets k i=true) (ex : exposed (s.desk.clip c t b).shelf (w.folder s.desk c t b) k i) :
    exposed s.desk.shelf w k i := by
  let a := s.desk
  let d := a.tag c t b
  let E := base.base.escrow
  let net := E.toNetwork
  have it := net.loc.scope _ mk _ inn
  obtain ⟨j,jout,hit⟩ := ex
  rw [oldCabin mk] at jout
  have quiet := base.base.armed.ready.live
  cases stem : a.s.before c with
  | none =>
    have h : d.stem=none := stem
    have same : (a.clip c t b).shelf=a.shelf := by
      change a.shelf.applyClip d=a.shelf
      rw [Shelf.applyClip,h]
    rw [same] at hit
    exact ⟨j,jout,hit⟩
  | some r =>
    obtain ⟨outside,gate,_⟩ := Book.opening quiet.book rfl fork stem
    rcases clipSource fresh it stem hit with old|⟨on,fromStem⟩|⟨off,fromGate⟩
    · exact ⟨j,jout,old⟩
    · have inside : a.s.g.block i∈c.keys a.s.g.block := (Shelf.inside fresh it).mp on
      exact ⟨r,outsideByBlock net mk inn (fun eq=>outside (eq ▸ inside)),fromStem⟩
    have neq : a.s.g.block i≠a.s.g.block d.gate := by
      intro eq
      exact Bool.false_ne_true (off.symm.trans ((Shelf.inside fresh it).mpr (eq.symm ▸ gate)))
    exact ⟨d.gate,outsideByBlock net mk inn neq,fromGate⟩

#print axioms borderSource
#print axioms exposedFold
end PortChart.Exit.Reopen.Gauge
