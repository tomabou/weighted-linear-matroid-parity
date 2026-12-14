import LocalFinish
/-! All tight entrance edges of a one-line, child-free local parent follow from transferred endpoint minors. -/
namespace LocalOne
open LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {x y : Nat} {w : World}

structure Lonely (w : World) (H : Nat) : Prop where
  duo : ∀ i ∈ ends w.G, w.S H i = true → ∀ j ∈ ends w.G, w.S H j = true →
    j = i ∨ j = other i
  leaf : ∀ k ∈ w.keys, k ≠ H → ¬Below w.S k H

theorem outside (l : Limbs w H (children w H)) (u : Lonely w H) (i : Nat) :
    lookup w H i = none := by
  apply List.find?_eq_none.mpr
  intro k m
  exact False.elim (u.leaf k (l.known m) (l.proper _ m).1 (l.proper _ m).2)

theorem realTip (m : H ∈ w.keys) (h : x ∈ ends w.G) : x ≠ tip w H :=
  fun eq => (List.nodup_append.mp w.labels).2.2 _ h _ (slotEnd m (tipSlot w H)) eq

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  (v : Work s rs H empty) (u : Lonely s.w H)
include v

theorem exitTo (live : Waiting s H y) :
    ∃ i ∈ s.w.panel, s.w.S H i = true ∧ i ≠ y ∧ i ≠ tip s.w H ∧ tie s (tip s.w H) i := by
  obtain ⟨X,Y,l⟩ := live
  let fp := l.1.foot
  have t := (fp.stored _ fp.parent _ (tipSlot s.w H)).mpr (sides fp.parent).1
  obtain ⟨es,perm,orient,nz⟩ := ParityShieldDet.choose l.1.det
  have bal : price s.p.a (X++Y) = ParityShieldTerm.floorCost s.w.S s.p.q s.cs (X++Y) := by
    have g := l.1.gap
    unfold RebuildMove.cost ParityProgressShape.gap at g
    grind
  obtain ⟨tight,_⟩ := ParityShieldTerm.saturated v.active.valid.nonneg bal perm
    (fun e he => v.active.valid.dual _ _ (nz e he))
  obtain ⟨e,he,tipMem⟩ := ParityTight.ends_iff.mp (perm.mem_iff.mpr t)
  obtain ⟨a,b⟩ := orient _ he
  have te : tie s e.1 e.2 := ⟨.inl (nz _ he),tight _ he⟩
  have lift (i : Nat) (m : i ∈ X ++ Y) (edge : tie s (tip s.w H) i) :
      i ∈ s.w.panel ∧ s.w.S H i = true ∧ i ≠ y ∧ i ≠ tip s.w H ∧ tie s (tip s.w H) i := by
    refine ⟨fp.panel m,fp.inside _ (List.mem_cons_of_mem _ m),
      fun eq => (List.nodup_cons.mp fp.nd).1 (eq ▸ m),?_,edge⟩
    rintro rfl
    exact edge.1.elim (fun n => n (v.active.simple _)) (fun n => n (v.active.simple _))
  rcases tipMem with eq|eq
  · exact ⟨_,lift _ (List.mem_append_right _ b) (by rw [eq]; exact te)⟩
  exact ⟨_,lift _ (List.mem_append_left _ a) (by rw [eq]; exact LocalPick.reverse te)⟩

include u

theorem connection (m : x ∈ ends s.w.G) (t : s.w.S H x = true) :
    tie s (tip s.w H) x := by
  have l := layer v
  obtain ⟨n,f⟩ := opposite v.numbered m
  have live := (v.active.pending _ v.queued).2 _ n ((f _ l.root).trans t)
  obtain ⟨i,h,inside,ne,nt,edge⟩ := exitTo v live
  have r := lone l h inside (outside l u _) nt
  have eq := (u.duo _ m t _ r inside).resolve_right ne
  exact eq ▸ edge

variable [DecidableEq F] [DecidableEq P]

def gate (s : State F P) (H : Nat) := ((pick s H empty).getD (0,0)).2

theorem discovered :
    pick s H empty = some (tip s.w H,gate s H) ∧
    gate s H ∈ ends s.w.G ∧ s.w.S H (gate s H) = true := by
  have l := layer v
  cases p : pick s H empty with
  | none =>
    obtain ⟨i,m,t⟩ := v.active.occupied _ l.root
    obtain ⟨r,b,h,_⟩ := RebuildStart.initialHit v.active.valid l.lam
      ((v.active.pending _ v.queued).2 _ m t)
    have q : hit s H RebuildStart.blank RebuildStart.blank = none := quiet (d:=empty) p
    exact False.elim (by rw [q] at h; contradiction)
  | some pair =>
    obtain ⟨r,y⟩ := pair
    have e := found v.active.valid l v.scores p
    have x : role s.w H (children s.w H) RebuildStart.blank RebuildStart.blank r = 1 :=
      e.sender
    rw [RebuildStart.zeroRole] at x
    have eq : r = tip s.w H := by split at x <;> grind
    subst r
    have nt : y ≠ tip s.w H := by
      intro he
      have t := e.edge.1
      rw [he] at t
      exact t.elim (fun n => n (v.active.simple _)) (fun n => n (v.active.simple _))
    have r := lone l (inPanel v.active.valid e.edge).2 e.iy (outside l u _) nt
    rw [gate,p]
    exact ⟨rfl,r,e.iy⟩

def merge (cover : Known s H) : Entrance s rs H (line empty (gate s H)) := by
  have l := layer v
  have m := (discovered v u).2.1
  have t := (discovered v u).2.2
  exact ⟨fun _ => true,tip s.w H,gate s H,
    labelled v (lineMarked v.numbered l v.scores m (outside l u _)),
    cover,connection v u m t,by simp [LocalUnits.select,t,realTip l.root m],
    by simp [LocalUnits.select],(sides l.root).1⟩

theorem wraps (cover : Known s H) : Wrapped (merge v u cover) := by
  refine ⟨rfl,?_⟩
  intro i m t
  change LocalUnits.select s.w H (fun _ => true) i = true
  simp [LocalUnits.select,t,realTip (layer v).root m]

#print axioms outside
#print axioms realTip
#print axioms exitTo
#print axioms connection
#print axioms discovered
#print axioms wraps

end LocalOne
