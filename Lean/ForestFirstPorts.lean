import ForestInside
import ForestPortLift
namespace ForestFirstPorts
open Lean.Grind ForestLine ParityCode ParityGrowth ParityGrowthSolve
  ParityGrowthLift ParitySenderTrack ParityBud ParityBR ParityBRUnique
  ForestPortCount ForestPortLift ParityPricePlain ParityPrice

/-! A walk with sending end i and last sender x is represented by
the list of its actual tree edges. No choices are made at this stage. -/

variable {i j a b r x y : Nat} {xs ys es fs : List Nat}

def send (e : List (Nat × Nat)) := e.map Prod.fst
def recv (e : List (Nat × Nat)) := e.map Prod.snd

theorem place (e : List (Nat × Nat)) : (ends e).Perm (send e ++ recv e) := by
  induction e with
  | nil => exact .nil
  | cons p e ih =>
    rcases p with ⟨x,y⟩
    change (x::y::ends e).Perm (x::(send e ++ y::recv e))
    exact .cons x ((List.Perm.cons y ih).trans List.perm_middle.symm)

theorem across (xs ys es fs : List Nat) :
    ((xs++es)++(ys++fs)).Perm ((xs++ys)++(es++fs)) := by
  rw [List.append_assoc,List.append_assoc,← List.append_assoc es,← List.append_assoc ys]
  exact .append_left _ (List.perm_append_comm.append_right _)

theorem double (x y : Nat) (e f : List (Nat × Nat)) :
    (ends ((x,y)::(e++f))).Perm
      (((send e ++ [x]) ++ (send f ++ [y])) ++ (recv e ++ recv f)) := by
  have q := place ((x,y)::(e++f))
  simp only [send,recv,List.map_cons,List.map_append] at q
  change (ends ((x,y)::(e++f))).Perm
      (((send e ++ [x]) ++ (send f ++ [y])) ++ (recv e ++ recv f))
  apply q.trans
  change (x::((send e ++ send f) ++ y::(recv e ++ recv f))).Perm _
  have h := ((List.perm_append_singleton x (send e)).append
    (List.perm_append_singleton y (send f))).append_right (recv e ++ recv f)
  apply List.Perm.trans _ h.symm
  rw [List.cons_append,List.cons_append,List.append_assoc]
  apply List.Perm.cons
  rw [List.append_assoc,List.cons_append]
  exact List.Perm.append_left _ List.perm_middle

theorem ofIds (h : (idsOf xs).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun m => no (List.mem_map_of_mem m),ih rest⟩

theorem inject (h : (idsOf xs).Nodup) (hx : i ∈ xs) (hy : j ∈ xs)
    (eq : i/2 = j/2) : i = j := by
  induction xs with
  | nil => contradiction
  | cons k xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp h
    change k/2 ∉ idsOf xs at no
    rcases List.mem_cons.mp hx with ei|hxi <;> rcases List.mem_cons.mp hy with ej|hyj
    · exact ei.trans ej.symm
    · subst i
      exact False.elim (no (List.mem_map.mpr ⟨j,hyj,eq.symm⟩))
    · subst j
      exact False.elim (no (List.mem_map.mpr ⟨i,hxi,eq⟩))
    exact ih rest hxi hyj

theorem idsAppend (xs ys : List Nat) : idsOf (xs++ys) = idsOf xs ++ idsOf ys :=
  List.map_append

theorem idsCons (i : Nat) (xs : List Nat) : idsOf (i::xs) = i/2::idsOf xs := rfl

theorem senderLast (H : (idsOf (xs++[x])).Nodup) : x ∉ xs := by
  have h := ofIds H
  exact fun m => (List.nodup_append.mp h).2.2 x m x List.mem_cons_self rfl

theorem idsSubset (h : xs ⊆ ys) : idsOf xs ⊆ idsOf ys := by
  rintro k hk
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  exact List.mem_map.mpr ⟨i,h hi,rfl⟩

theorem idMem (h : i ∈ xs) : i/2 ∈ idsOf xs := List.mem_map_of_mem h

theorem idOf (h : i/2 ∈ idsOf xs) : ∃ j ∈ xs, j/2 = i/2 := List.mem_map.mp h

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w}

def gate (z : Result P) (j : Nat) := z.forest.gate (j/2)

def strand (z : Result P) (i : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | a::as => (i,gate z a)::strand z a as

abbrev Way' (w : Certificate u sc t z) (i : Nat) (xs : List Nat) (x : Nat) :=
  Way (newUnits u sc w) i xs x

abbrev G (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  graph u t z.h z.time

abbrev plusAt (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) (i : Nat) :=
  (frame u t.B z.h z.forest).role i = .plus

/-- The vertices with a designated inlet are always ordinary lines. -/
def marked (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) (x : Nat) :=
    plusAt u t z x ∧ source t.B (x/2) = false ∧ gate z x / 2 = x/2 ∧ x ≠ gate z x

theorem marks (p : Way' w i xs x) :
    ∀ a ∈ xs, marked u t z a := by
  induction p with
  | last => simp
  | @next i a as x sa parent _ ih =>
    rw [saved u (t:=t) (z:=z) sa] at parent
    obtain ⟨_,no,hy,_⟩ := w.law.ok (a/2) i parent
    intro v hv
    rcases List.mem_cons.mp hv with e|m
    · subst v
      exact ⟨sa,no,hy,(((plus u t.B z.h z.forest a).mp sa).2.resolve_left
        (by rw [no]; decide)).2⟩
    exact ih _ m

theorem sendLine (p : Way' w i xs x) :
    send (strand z i xs) ++ [x] = i::xs := by
  induction p with
  | last => rfl
  | @next i a as x _ _ _ ih =>
    change i::(send (strand z a as) ++ [x]) = _
    rw [ih]

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem recvLine (z : Result P) (i : Nat) (xs : List Nat) :
    recv (strand z i xs) = xs.map (gate z) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih =>
    change gate z a::recv (strand z a as) = _
    rw [ih]; rfl

theorem edges (p : Way' w i xs x) :
    ∀ e ∈ strand z i xs, (G u t z).edge e.1 e.2 ∧ (G u t z).edge e.2 e.1 := by
  induction p with
  | last => simp [strand]
  | @next i a as x sa parent _ ih =>
    rw [saved u (t:=t) (z:=z) sa] at parent
    have E := (w.law.ok (a/2) i parent).2.2.2.1
    intro e he
    rw [strand] at he
    rcases List.mem_cons.mp he with eq|e'
    · subst e
      exact ⟨E,(oldAtlas u sc w).rev _ _ E⟩
    exact ih _ e'

theorem take (p : Way' w i (xs++a::ys) x) :
    Way' w i (xs++[a]) a ∧ Way' w a ys x := by
  induction xs generalizing i with
  | nil =>
    cases p with
    | next sa pa rest => exact ⟨.next sa pa (.last sa),rest⟩
  | cons b bs ih =>
    cases p with
    | next sb pb rest =>
      obtain ⟨l,r⟩ := ih rest
      exact ⟨.next sb pb l,r⟩

/-- Distinct lines, no line represented twice among senders. -/
def Sends (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) (S : List Nat) :=
    (idsOf S).Nodup ∧ ∀ i ∈ S, plusAt u t z i

/-- Inlets are designated gates of ordinary lines, never sources. -/
def Inlets (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) (R : List Nat) :=
    (idsOf R).Nodup ∧ ∀ i ∈ R, source t.B (i/2) = false ∧ ¬ plusAt u t z i

variable {S R : List Nat} {e f : List (Nat × Nat)}

omit [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]
  [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem inletsMarked (d : (idsOf xs).Nodup) (m : ∀ i ∈ xs, marked u t z i) :
    Inlets u t z (xs.map (gate z)) := by
  constructor
  · have h : idsOf (xs.map (gate z)) = idsOf xs := by
      unfold idsOf
      rw [List.map_map,List.map_inj_left]
      exact fun i hi => (m i hi).2.2.1
    rwa [h]
  intro i hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,ns,eq,_⟩ := m a ha
  refine ⟨by rwa [eq],?_⟩
  intro plusa
  have z' := ((plus u t.B z.h z.forest (gate z a)).mp plusa).2
  rw [eq,ns] at z'
  exact (z'.resolve_left (by decide)).2 rfl

theorem sendsWay (p : Way' w i xs x) (nd : (idsOf (i::xs)).Nodup) :
    Sends u t z (i::xs) := by
  refine ⟨nd,fun a ha => ?_⟩
  rcases List.mem_cons.mp ha with e|m
  · subst a
    have hi := ParitySenderTrack.start p
    exact hi
  exact (marks p _ m).1

theorem inletsWay (p : Way' w i xs x) (nd : (idsOf xs).Nodup) :
    Inlets u t z (recv (strand z i xs)) := by
  rw [recvLine]
  exact inletsMarked nd (marks p)

omit [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]
  [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem together (s : Sends u t z S) (r : Inlets u t z R) :
    (S++R).Nodup := by
  refine List.nodup_append.mpr ⟨ofIds s.1,ofIds r.1,?_⟩
  intro i hi j hj eq
  exact (r.2 j hj).2 (eq ▸ s.2 i hi)

omit [DecidableLE P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem narrow (s : Sends u t z S) (r : Inlets u t z R) :
    ∀ c, (G u t z).pos c → Few (fun i => i ∈ S++R ∧ c i) := by
  rintro _ ⟨k,hk,_,rfl⟩ i j ⟨hi,si⟩ ⟨hj,sj⟩
  have src : source t.B k = true := (ParityPriceMotion.enabled u t k hk).2
  have p : i/2 = k := of_decide_eq_true si
  have q : j/2 = k := of_decide_eq_true sj
  have mem : ∀ a ∈ S++R, a/2 = k → a ∈ S := by
    intro a ha hg
    apply (List.mem_append.mp ha).resolve_right
    intro no
    have f := (r.2 a no).1
    rw [hg,src] at f
    contradiction
  exact inject s.1 (mem _ hi p) (mem _ hj q) (p.trans q.symm)

variable (v : ParityPriceEvent.Valid u sc t)
include v in
omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem offLine (n : source t.B (r/2) = false) (E : (G u t z).edge i r) :
    i/2 ≠ r/2 := by
  intro eq
  have m : r/2 ∈ ParityPriceMotion.cuts u t := by
    rcases E.1 with ⟨_,_,nz⟩|⟨_,_,nz⟩
    · rw [← eq]; exact internal u sc v _ _ nz eq
    exact internal u sc v _ _ nz eq.symm
  exact Bool.false_ne_true (n.symm.trans (ParityPriceMotion.enabled _ _ _ m).2)

include v in
omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem noLoops (E : (G u t z).edge i j) : i ≠ j := by
  rcases E.1 with ⟨_,_,nz⟩|⟨_,_,nz⟩
  · exact (ParityPriceEvent.split u sc v _ _ nz).2.2
  exact Ne.symm (ParityPriceEvent.split u sc v _ _ nz).2.2

include v w in
theorem force (s : Sends u t z S) (r : Inlets u t z R) :
    ForestPortCount.inlet (G u t z) S R := by
  intro a ha i hi j hj ei ej
  have eqi := ((crossing u (offLine v (r.2 a ha).1 ei)).mp ei).2
  have eqj := ((crossing u (offLine v (r.2 a ha).1 ej)).mp ej).2
  have eq : z.h i = z.h j := by grind
  exact ParityUnits.unique_senders (oldUnits u sc w) i j (s.2 i hi) (s.2 j hj) eq

include v w in
theorem spare (s : Sends u t z S) :
    ForestPortCount.simple (G u t z) S := by
  have sep : ∀ a ∈ S, ∀ b ∈ S, (G u t z).edge a b → a/2 ≠ b/2 :=
    fun _ ha _ hb E eq => noLoops v E (inject s.1 ha hb eq)
  exact fun a ha b hb c hc d hd E E' => collision (oldAtlas u sc w)
    (s.2 a ha) (s.2 b hb) (s.2 c hc) (s.2 d hd)
    (sep _ ha _ hb E) (sep _ hc _ hd E') E E'

include v w in
theorem absent (s : Sends u t z S) (sx : plusAt u t z x) (sy : plusAt u t z y)
    (diff : x/2 ≠ y/2) (E : (G u t z).edge x y) (no : x ∉ S) :
    noPair (G u t z) S := by
  intro a ha b hb e'
  have ne : a/2 ≠ b/2 := fun eq => noLoops v e' (inject s.1 ha hb eq)
  rcases collision (oldAtlas u sc w) (s.2 a ha) (s.2 b hb)
      sx sy ne diff e' E with h|h
  · exact no (h.1 ▸ ha)
  exact no (h.2 ▸ hb)

include v w in
theorem certify (s : Sends u t z S) (r : Inlets u t z R)
    (cover : (ends e).Perm (S++R))
    (moves : ∀ p ∈ e, (G u t z).edge p.1 p.2 ∧ (G u t z).edge p.2 p.1)
    (shape : ForestPortCount.shape (G u t z) S R) :
    Unique (G u t z) (fun a => a ∈ S++R) := by
  have nd := together s r
  exact assemble (W:=[]) (.done _) nd cover moves (narrow s r) shape (force (w:=w) v s r)

/-- Only the last sender is removed; the remaining points have their
unique nonzero matching along the selected initial portion. -/
def domain (i : Nat) (xs : List Nat) (k : Nat) := k = i ∨ k/2 ∈ idsOf xs

theorem allPoints (p : Way' w i xs x) (k : Nat) :
    k ∈ (i::xs) ++ recv (strand z i xs) ↔ domain i xs k := by
  rw [recvLine,List.mem_append,List.mem_cons]
  refine ⟨?_,?_⟩
  · rintro ((e|h)|h)
    · exact .inl e
    · exact .inr (idMem h)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    right
    rw [(marks p _ ha).2.2.1]
    exact idMem ha
  · rintro (e|h)
    · exact .inl (.inl e)
    obtain ⟨a,ha,e⟩ := idOf h
    have g := (marks p _ ha).2.2
    have : k = a ∨ gate z a = k := by omega
    rcases this with rfl|eq
    · exact .inl (.inr ha)
    exact .inr (List.mem_map.mpr ⟨a,ha,eq⟩)

theorem ended (p : Way' w i xs x) : x ∈ i::xs := by
  rw [←sendLine p]
  exact List.mem_append_right _ List.mem_cons_self

theorem shortens (p : Way' w i ((xs++[a])++ys) x)
    (d : (idsOf (i::((xs++[a])++ys))).Nodup)
    (s : Way' w i (xs++[a]) a) : x ∉ send (strand z i (xs++[a])) := by
  have eq : i::((xs++[a])++ys) = send (strand z i (xs++[a])) ++ (a::ys) := by
    rw [List.append_cons (send _) a ys,sendLine s]; rfl
  have e : x ∈ a::ys := by
    have e' : Way' w i (xs++a::ys) x := by rw [List.append_cons]; exact p
    exact ended (take e').2
  have nd := ofIds d
  rw [eq] at nd
  exact fun bad => (List.nodup_append.mp nd).2.2 _ bad _ e rfl

theorem frontLabels (p : Way' w i xs x) (d : (idsOf (i::xs)).Nodup) :
    Sends u t z (send (strand z i xs)) := by
  obtain ⟨nd,all⟩ := sendsWay p d
  rw [←sendLine p,idsAppend] at nd
  rw [←sendLine p] at all
  exact ⟨(List.nodup_append.mp nd).1,fun _ h => all _ (List.mem_append_left _ h)⟩

theorem frontDomain (p : Way' w i xs x) (d : (idsOf (i::xs)).Nodup) :
    ∀ k, k ∈ send (strand z i xs) ++ recv (strand z i xs) ↔ domain i xs k ∧ k ≠ x := by
  have nd := together (sendsWay p d) (inletsWay p (List.nodup_cons.mp d).2)
  rw [← sendLine p] at nd
  have no : x ∉ send (strand z i xs) :=
    senderLast (by rw [sendLine p]; exact d)
  have no' : x ∉ recv (strand z i xs) :=
    fun bad => (List.nodup_append.mp nd).2.2 x (List.mem_append_right _ List.mem_cons_self) x bad rfl
  intro k
  rw [← allPoints p,←sendLine p]
  simp only [List.mem_append,List.mem_singleton]
  grind

include v in
theorem forwardMatch (p : Way' w i ((xs++[a])++ys) x)
    (d : (idsOf (i::((xs++[a])++ys))).Nodup)
    (sy : plusAt u t z y) (diff : x/2 ≠ y/2) (E : (G u t z).edge x y) :
    Unique (G u t z) (fun k => domain i (xs++[a]) k ∧ k ≠ a) := by
  have p' : Way' w i (xs++a::ys) x := by rw [List.append_cons]; exact p
  have s := (take p').1
  have h : (idsOf (i::(xs++[a]))).Nodup := by
    change (idsOf ((i::(xs++[a]))++ys)).Nodup at d
    rw [idsAppend] at d
    exact (List.nodup_append.mp d).1
  have sx := ParitySenderTrack.finish p
  have senders := frontLabels s h
  have recs := inletsWay s (List.nodup_cons.mp h).2
  have no := absent (w:=w) v senders sx sy diff E (shortens p d s)
  exact retype (frontDomain s h) (certify (w:=w) v senders recs (place _) (edges s)
    (.inl ⟨by simp [send,recv],no⟩))

#print axioms place
#print axioms across
#print axioms double
#print axioms ofIds
#print axioms inject
#print axioms idsAppend
#print axioms idsCons
#print axioms senderLast
#print axioms idsSubset
#print axioms idMem
#print axioms idOf
#print axioms marks
#print axioms sendLine
#print axioms recvLine
#print axioms edges
#print axioms take
#print axioms inletsMarked
#print axioms sendsWay
#print axioms inletsWay
#print axioms together
#print axioms narrow
#print axioms offLine
#print axioms noLoops
#print axioms force
#print axioms spare
#print axioms absent
#print axioms certify
#print axioms allPoints
#print axioms ended
#print axioms shortens
#print axioms frontLabels
#print axioms frontDomain
#print axioms forwardMatch
end ForestFirstPorts
