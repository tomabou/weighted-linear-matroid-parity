import ForestExtension

/-!
Laminarity after simultaneous allocation of fresh endpoints, and
a bottom-up order containing all possible replacement keys. In the
normal case the surviving original gate is oriented by the actual
first pivot, not by the sign of a later cut price.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParityPriceMotion ParityConnectGate ParityPeelPass ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y i j k l : Nat}

variable (q : Post w)

theorem slotEmpty : ¬q.lines (slot u) := by
  intro a
  have h : slot u < slot u := List.mem_range.mp (q.reached _ a).1
  omega

theorem coverZone (m : k ∈ cuts u t) (a : q.zones k x = true) :
    q.zones (slot u) x = true ↔ q.lines k := by
  rw [q.zoneSingle m,ParityBare.cut,decide_eq_true_eq] at a
  rcases a with eq|rfl
  · have mem : x/2 ∈ ids u := eq.symm ▸ (List.mem_filter.mp m).1
    rw [q.zoneOld (Nat.le_of_lt (List.mem_range.mp mem)),q.inSlot,q.interiorReal mem,eq]
  change q.zones (slot u) (newTip u k) = true ↔ _
  rw [q.zoneTip (j:=k)]
  simp [Ne.symm (slots _ m)]

theorem nested : Laminar q.zones q.cs := by
  intro i si j sj
  rcases q.every.mp si with rfl|a <;> rcases q.every.mp sj with rfl|b
  · exact .inl (fun _ e => e)
  · by_cases h : q.lines j
    · exact .inr (.inl (fun _ e => (q.coverZone b e).mpr h))
    exact .inr (.inr (fun _ v => Bool.eq_false_iff.mpr (fun w => h ((q.coverZone b w).mp v))))
  · by_cases h : q.lines i
    · exact .inl (fun _ e => (q.coverZone a e).mpr h)
    exact .inr (.inr (fun _ v => Bool.eq_false_iff.mpr (fun w => h ((q.coverZone a v).mp w))))
  by_cases h : i=j
  · subst j; exact .inl (fun _ e => e)
  have ia : i < slot u := List.mem_range.mp (List.mem_filter.mp a).1
  have jb : j < slot u := List.mem_range.mp (List.mem_filter.mp b).1
  refine .inr (.inr ?_)
  rw [q.zoneSingle a, q.zoneSingle b]
  exact fun _ v => Bool.eq_false_iff.mpr (fun w =>
    h (ParityBare.apart (Nat.lt_succ_of_lt ia) (Nat.lt_succ_of_lt jb) v w))

theorem earlier (m : i ∈ cuts u t) (ne : i ≠ j) : ¬ Below q.zones j i := by
  intro b
  have h := q.zoneTip.mp (b (newTip u j) (q.zoneTip.mpr (.inl rfl)))
  exact h.elim ne (fun a => slots _ m a.1)

theorem bottomUp : (cuts u t ++ [slot u]).Pairwise (fun i j => ¬ Below q.zones j i) := by
  refine List.pairwise_append.mpr ⟨?_,by simp,?_⟩
  · exact List.Pairwise.imp_of_mem (fun hi _ ne => q.earlier hi ne) (nodup u t)
  intro i hi j hj
  obtain rfl := List.mem_singleton.mp hj
  exact q.earlier hi (slots _ hi)

theorem zoneTipOn (np : q.parent ≠ none) : q.zones (slot u) (tip u) = true :=
  (q.zoneOld (show tip u / 2 ≤ slot u by unfold tip slot; omega)).trans
    (q.inSlot.mpr (.inr ⟨np,rfl⟩))

theorem zoneBudOff : q.zones (slot u) (bud u) = false :=
  (q.zoneOld (show bud u / 2 ≤ slot u by unfold bud tip slot; omega)).trans
    (Bool.eq_false_iff.mpr (fun m => q.budOff (.inl (q.inSlot.mp m))))

noncomputable def newGate (k : Nat) : Gate Nat :=
  ⟨newTip u k,newBud u k,true,q.zones k,q.zoneTip.mpr (.inl rfl),
    Bool.eq_false_iff.mpr (fun h => by
      obtain ⟨rfl,m⟩ := q.zoneBud.mp h
      exact q.slotEmpty m)⟩

noncomputable def oldGate (np : q.parent ≠ none) : Gate Nat :=
  ⟨(q.pairAt (slot u)).1,(q.pairAt (slot u)).2,
    decide ((q.parent.map axis).getD 0 ∈ t.B),
    if (q.parent.map axis).getD 0 ∈ t.B then q.zones (slot u) else fun i => !q.zones (slot u) i,
    by rw [pairAt,ite_eq_left rfl,pack]; split <;> simp [q.zoneTipOn np,q.zoneBudOff],
    by rw [pairAt,ite_eq_left rfl,pack]; split <;> simp [q.zoneTipOn np,q.zoneBudOff]⟩

theorem newPorts (m : k ∈ q.cs) : Ports q.zones q.cs q.newGate k := by
  refine ⟨m,fun _ => Iff.rfl,?_⟩
  intro j _ ne
  change q.zones j (newTip u k) = q.zones j (newBud u k)
  apply Bool.eq_iff_iff.mpr
  simp [q.zoneTip,q.zoneBud,ne]

theorem oldPorts (np : q.parent ≠ none) :
    Ports q.zones q.cs (fun _ => q.oldGate np) (slot u) := by
  refine ⟨q.every.mpr (.inl rfl),?_,?_⟩
  · intro x
    by_cases h : (q.parent.map axis).getD 0 ∈ t.B <;> simp [ParityPeelPass.inside,oldGate,h]
  intro j m ne
  change q.zones j (q.pairAt (slot u)).1 = q.zones j (q.pairAt (slot u)).2
  have a := q.every.mp m |>.resolve_left ne
  have small : j < slot u := List.mem_range.mp (List.mem_filter.mp a).1
  rw [q.zoneSingle a,pairAt,ite_eq_left rfl,pack]
  split <;> simp only [ParityBare.cut,bud,tip] <;> apply decide_eq_decide.mpr <;> unfold slot at * <;> omega

theorem oldSecure (v : ParityPriceEvent.Valid u sc t) (np : q.parent ≠ none) :
    Secure q.table (q.oldGate np) := by
  obtain ⟨r,pr⟩ := Option.ne_none_iff_exists'.mp np
  have a := (q.insertPivot (xs:=[]) (ys:=[]) pr (by simp) (by simp)).nz
  have on (i : Nat) (ne : i ≠ bud u) (nz : Touch q.table (tip u) i) :
      q.zones (slot u) i = true := by
    have mem := ((q.border v np).2.1 i nz).resolve_left ne
    have sm : i/2 < slot u := List.mem_range.mp (q.reached _ mem).1
    rw [q.zoneOld (Nat.le_of_lt sm),q.inSlot]
    exact .inl mem
  refine ⟨a,?_⟩
  by_cases row : (q.parent.map axis).getD 0 ∈ t.B
  · simp only [oldGate,decide_eq_true row,↓reduceIte,ROk,pairAt,pack,ite_eq_left row]
    intro y hy ne
    exact Classical.byContradiction (fun nz => Bool.eq_false_iff.mp hy (on y ne (.inl nz)))
  simp only [oldGate,decide_eq_false row,Bool.false_eq_true,↓reduceIte,COk,pairAt,pack,ite_eq_right row]
  intro x hx ne
  apply Classical.byContradiction
  intro nz
  simp [on x ne (.inr nz)] at hx

theorem oldTight {s : Pulse P} (m : q.Market s) (np : q.parent ≠ none) :
    sep q.zones s.p q.cs (q.oldGate np).row (q.oldGate np).col =
      s.a (q.oldGate np).row + s.a (q.oldGate np).col := by
  have ports := q.oldPorts np
  have toll := (ParityClose.charge q.zones s.p q.cs (slot u)
    (q.oldGate np).row (q.oldGate np).col q.noDup
    (fun _ h => splitKey ports h)).1 ports.mem
  exact toll.trans (m.dummy _ (q.slotDs.mpr ⟨rfl,np⟩)).symm

#print axioms slotEmpty
#print axioms coverZone
#print axioms nested
#print axioms earlier
#print axioms bottomUp
#print axioms zoneTipOn
#print axioms zoneBudOff
#print axioms newPorts
#print axioms oldPorts
#print axioms oldSecure
#print axioms oldTight
end ForestLine.Post
