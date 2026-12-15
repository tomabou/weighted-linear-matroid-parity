import BoardPositionDirect
/-! Signed old-cut specialization of PortChartPositionCarry and
PortChartExposureFold. The input is the unsealed geometry common
to the normal path and to the forced contraction after reheading.
No forward-only side condition is needed at these older cuts. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityShieldPort ForestLine.Executable
open ForestLine (Touch)
open Heritage (Child)
open PortController (grand)
set_option maxHeartbeats 3100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w v : Books P}
  {i j k t b d y r x : Nat} {g g' : Tray F} {δ : Lex P}
  {routes : Nat→List Nat} {c : Cutout}

variable [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

open Spine (depths)

theorem signedExposedFold (net : Network u s.desk s.mark w)
    (book : s.desk.s.Catalogue sc) {units : ParityUnits.Units s.desk.s.g Nat}
    (prev : units.prev=s.desk.s.prev) (fork : Fork units x y c)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) (mk : k∈w.cs)
    (inn : w.sets k i=true) (ex : exposed (s.desk.clip c t b).shelf (w.folder s.desk c t b) k i) :
    exposed s.desk.shelf w k i := by
  let a := s.desk
  let d := a.tag c t b
  have it := net.loc.scope _ mk _ inn
  obtain ⟨j,jout,hit⟩ := ex
  rw [oldCabin mk] at jout
  cases stem : a.s.before c with
  | none =>
    have h : d.stem=none := stem
    have same : (a.clip c t b).shelf=a.shelf := by
      change a.shelf.applyClip d=a.shelf
      rw [Shelf.applyClip,h]
    rw [same] at hit
    exact ⟨j,jout,hit⟩
  | some r =>
    obtain ⟨outside,gate,_⟩ := Book.opening book prev fork stem
    rcases clipSource fresh it stem hit with old|⟨on,fromStem⟩|⟨off,fromGate⟩
    · exact ⟨j,jout,old⟩
    · have inside : a.s.g.block i∈c.keys a.s.g.block := (Shelf.inside fresh it).mp on
      exact ⟨r,outsideByBlock net mk inn (fun eq=>outside (eq ▸ inside)),fromStem⟩
    have neq : a.s.g.block i≠a.s.g.block d.gate := by
      intro eq
      exact Bool.false_ne_true (off.symm.trans ((Shelf.inside fresh it).mpr (eq.symm ▸ gate)))
    exact ⟨d.gate,outsideByBlock net mk inn neq,fromGate⟩


theorem PositionFrame.clip (even : u.m%2=0) (net : Network u s.desk s.mark w)
    (book : s.desk.s.Catalogue sc) {units : ParityUnits.Units s.desk.s.g Nat}
    (prev : units.prev=s.desk.s.prev) (fork : Fork units x y c)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) (mk : k∈w.cs) :
    PositionFrame u s.desk.shelf (s.desk.clip c t b).shelf w (w.folder s.desk c t b) k := by
  let v := w.folder s.desk c t b
  have shelfBasis : (s.desk.clip c t b).shelf.B=s.desk.shelf.B := (ForestLine.Executable.Shelf.basis (s:=s.desk.shelf) (d:=s.desk.tag c t b)).1
  have read (l : Nat) (ml : l∈w.cs) : v.sets l=w.sets l ∧ v.link l=w.link l := folderOld ml
  have tp (l : Nat) (ml : l∈w.cs) : tip v l=tip w l := by
    unfold tip
    rw [(read l ml).1,(read l ml).2]
  have bd (l : Nat) (ml : l∈w.cs) : bud v l=bud w l := by
    unfold bud
    rw [(read l ml).1,(read l ml).2]
  have budAxis (j : Nat) (mj : j∈w.cs) : bud w j∈s.desk.shelf.axes := by
    obtain ⟨a,b⟩ := net.axes mj
    unfold bud
    split
    · exact b
    exact a
  have price (i : Nat) (mi : i∈s.desk.shelf.axes) : v.p i=w.p i := by
    have eq : v.p=install w.p s.desk.s.g.h (s.desk.tag c t b) := by
      unfold v Books.folder
      split <;> rfl
    rw [eq]
    exact oldPrice fresh mi
  have dm : ¬ParityConnectGate.Below v.sets (Desk.spare w.cs) k ∨ v.cs=w.cs := by
    cases stem : s.desk.s.before c with
    | none =>
      refine .inr ?_
      change (w.folder s.desk c t b).cs=_
      rw [Books.folder,stem]
    | some r =>
      apply Or.inl
      intro sub
      have m := (bornData (w:=w) fresh stem).1
      have tIn : v.sets (Desk.spare w.cs) t=true := by rw [m];exact atTip _ _ _
      exact fresh.1 (net.loc.scope _ mk _ ((read k mk).1 ▸ sub _ tIn))
  have oldKey (l : Nat) (ml : l∈v.cs) (sub : ParityConnectGate.Below v.sets l k) : l∈w.cs := by
    rcases dm with no|same
    · rcases folderKeys (w:=w) (s:=s) (c:=c) (t:=t) (b:=b) with same|fresh
      · exact same ▸ ml
      have new : l∈Desk.spare w.cs::w.cs := fresh ▸ ml
      rcases List.mem_cons.mp new with h|h
      · subst l
        exact False.elim (no sub)
      exact h
    exact same ▸ ml
  have cf (j : Nat) : Child v j k ↔ Child w j k := by
    constructor
    · intro ch
      have old := oldKey j ch.key ch.below
      refine ⟨old,ch.ne,?_,?_⟩
      · intro i
        rw [←(read j old).1,←(read k mk).1]
        exact ch.below i
      intro l ml x y
      apply ch.direct l (retainedKeys ml)
      · intro i
        rw [(read j old).1,(read l ml).1]
        exact x i
      intro i
      rw [(read l ml).1,(read k mk).1]
      exact y i
    intro ch
    refine ⟨retainedKeys ch.key,ch.ne,?_,?_⟩
    · intro i
      rw [(read j ch.key).1,(read k mk).1]
      exact ch.below i
    intro l ml x sub
    have old := oldKey l ml sub
    apply ch.direct l old
    · intro i
      rw [←(read j ch.key).1,←(read l old).1]
      exact x i
    intro i
    rw [←(read l old).1,←(read k mk).1]
    exact sub i
  refine ⟨shelfBasis,(read k mk).1,cf,fun j ch=>(read j ((cf j).mp ch).key).1,?_,?_,?_,?_,?_⟩
  · rw [tp k mk]
    exact price _ (net.tipData mk).1
  · intro j ch
    have m := ((cf j).mp ch).key
    rw [bd j m]
    exact price _ (budAxis j m)
  · intro l h q
    apply price
    apply net.loc.scope _ mk
    have n := realBound even h.1.1
    have pair : ParityCode.pair l∈graph u := PortLaunch.fullPair even (by omega)
    have yes : w.sets k (2*l)=true := (read k mk).1 ▸ h.1.2
    cases q
    · exact (net.real _ mk _ pair).symm.trans yes
    exact yes
  · intro i h
    have on : w.sets k i=true := (read k mk).1 ▸ h
    unfold Gauge.start H ancestorPay ParityProgressWitness.height
    change v.p i-depths v i-(-(v.p (bud v k)-depths v (bud v k))-
      (depths v (bud v k)+depths v (bud v k)))=_
    rw [bd k mk,price _ (net.loc.scope _ mk _ on),price _ (budAxis k mk),folderDepth,folderDepth]
    rfl
  intro i h ex
  exact signedExposedFold net book prev fork fresh mk ((read k mk).1 ▸ h) ex

#print axioms signedExposedFold
#print axioms PositionFrame.clip
end PortChart.Exit.Reopen.Gauge
