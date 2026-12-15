import ForestAfterPorts
import ForestPulse

/-!
Finite route selector indexed by the *actual* endpoint of an
ordinary line or of the source. A route is its support (stored
as root plus pairs indexed by old senders), not a traversal order.
No matching search, nondeterministic choice, or oracle is used.
-/
namespace ForestFirstPorts
open Lean.Grind ForestLine ParityCode ParityGrowth ParityGrowthSolve
  ParityGrowthLift ParitySenderTrack ParityBud ParityBR ParityBRUnique
  ForestPortCount ForestPortLift ParityPricePlain ParityPrice

variable {i j a b r x y : Nat} {xs ys es fs : List Nat}

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w}


variable (v : ParityPriceEvent.Valid u sc t)


variable {k : Nat}
def before (k a : Nat) := decide (a/2 ≠ k/2)

def pickOne (i j : Nat) (xs ys : List Nat) (k : Nat) : Nat × List Nat :=
  if k ∈ xs then (i,xs.takeWhile (before k) ++ [k])
  else (j,xs.dropWhile (before k) ++ ys)

theorem parse (h : k/2 ∈ idsOf xs) :
    ∃ l a r, xs = l ++ (a::r) ∧ a/2 = k/2 ∧
      xs.takeWhile (before k) = l ∧ xs.dropWhile (before k) = a::r := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases eq : a/2 = k/2
    · exact ⟨[],a,xs,rfl,eq,by simp [before,eq],by simp [before,eq]⟩
    rw [idsCons,List.mem_cons] at h
    obtain ⟨l,b,r,h,m,t,d⟩ := ih (h.resolve_left (Ne.symm eq))
    have e : before k a = true := decide_eq_true eq
    exact ⟨a::l,b,r,by rw [h]; rfl,m,by simp [e,t],by simp [e,d]⟩

include v in
theorem picked (p : Way' w i xs x) (s : Way' w j ys y) (same : i/2 = j/2)
    (d : (idsOf xs ++ idsOf ys).Nodup) (away : i/2 ∉ idsOf xs ++ idsOf ys)
    (diff : x/2 ≠ y/2) (E : (G u t z).edge x y) (hx : k/2 ∈ idsOf xs) :
    Recorded u t z i j xs ys k (pickOne i j xs ys k).1 (pickOne i j xs ys k).2 := by
  obtain ⟨left,a,right,eq',eq,takeEq,dropEq⟩ := parse hx
  have ha : a ∈ xs := by rw [eq']; simp
  have m := marks p _ ha
  subst xs
  have di : (idsOf (i::(left++a::right))).Nodup :=
    List.nodup_cons.mpr ⟨fun h => away (List.mem_append_left _ h),(List.nodup_append.mp d).1⟩
  have dj := permLeft (j:=j) d (by rwa [←same])
  have pair := m.2.2
  have cases : k = a ∨ k = gate z a := by omega
  rcases cases with e|e
  · subst k
    have sy := ParitySenderTrack.finish s
    rw [List.append_cons left a right] at di p
    have nd : (idsOf ((left++[a])++right)).Nodup := (List.nodup_cons.mp di).2
    rw [idsAppend (left++[a]) right] at nd
    rw [pickOne,ite_eq_left ha,takeEq]
    refine ⟨.inl rfl,(List.nodup_append.mp nd).1,?_,?_,
      forwardMatch v p di sy diff E⟩
    · rw [List.append_cons left a right]
      exact fun _ hm => List.mem_append_left _ (List.mem_append_left _ hm)
    exact .inr (idMem (List.mem_append_right _ List.mem_cons_self))
  · subst k
    have out : gate z a ∉ left++a::right :=
      fun b => pair.2 (inject (List.nodup_append.mp d).1 ha b pair.1.symm)
    rw [pickOne,ite_eq_right out,dropEq]
    have dp := (take p).2
    rw [List.append_assoc left (a::right) (j::ys),idsAppend left] at dj
    have suffix := (List.nodup_append.mp dj).2.1
    have nd := (List.nodup_append.mp d).1
    rw [idsAppend left] at nd d
    have trunc := (List.nodup_append.mp nd).2.1
    refine ⟨.inr rfl,?_,?_,?_,reverseMatch v dp s suffix m E⟩
    · rw [idsAppend]
      obtain ⟨_,r,h⟩ := List.nodup_append.mp d
      exact List.nodup_append.mpr ⟨trunc,r,fun _ l => h _ (List.mem_append_right _ l)⟩
    · intro b hb
      exact List.mem_append.mpr ((List.mem_append.mp hb).imp_left (List.mem_append_right _))
    right
    rw [pair.1]
    exact idMem (List.mem_append_left _ List.mem_cons_self)


def readPath (i j : Nat) (xs ys : List Nat) (k : Nat) : Nat × List Nat :=
  if k/2 ∈ idsOf xs then pickOne i j xs ys k
  else if k/2 ∈ idsOf ys then pickOne j i ys xs k
  else (k,[])

include v in
/-- Ordinary terminals yield either the forward prefix or the
opposite arm followed by the reversed suffix. Root terminals are
singletons, including the two exits of a source. -/
theorem pathRead (h : Chosen w q i j x y xs ys) (hk : q.lines (k/2)) :
    Recorded u t z i j xs ys k (readPath i j xs ys k).1 (readPath i j xs ys k).2 := by
  have dx : x/2 ≠ y/2 := by
    have ne : z.x/2 ≠ z.y/2 := by
      obtain ⟨⟨out,sx,sy⟩,_,_⟩ := ParitySenderScan.found _ _
        (ParityExplore.dis (ParityGrowthLift.valid u sc v w))
        (ParityGrowthLift.meet u sc v w)
      change (extendFrame u t z).block z.x ≠ (extendFrame u t z).block z.y at out
      rw [saved u (t:=t) (z:=z) sx,saved u (t:=t) (z:=z) sy] at out
      exact out
    rcases h.order with p|p
    · rwa [p.1,p.2]
    rw [p.1,p.2]; exact Ne.symm ne
  have E : (G u t z).edge x y := (crossing u dx).mpr ⟨h.meet,h.tight⟩
  unfold readPath
  by_cases l : k/2 ∈ idsOf xs
  · rw [ite_eq_left l]; exact picked v h.left h.right h.same h.unique h.away dx E l
  rw [ite_eq_right l]
  by_cases r : k/2 ∈ idsOf ys
  · rw [ite_eq_left r]
    have d := List.perm_append_comm.nodup h.unique
    have a : j/2 ∉ idsOf ys ++ idsOf xs := by
      rw [←h.same]; exact fun hh => h.away (List.mem_append.mpr (List.mem_append.mp hh).symm)
    have H := picked v h.right h.left h.same.symm d a (Ne.symm dx)
      ((oldAtlas u sc w).rev _ _ E) r
    exact H.flip
  · rw [ite_eq_right r]
    have same := h.same
    obtain ⟨ne,eq⟩ := (((h.lines _).mp hk).resolve_left l).resolve_left r
    exact sourceRoute (by omega)


def rootOf (u : Input F P) (i j r : Nat) : Nat :=
  if i = j then tip u else r

include v in
theorem placeRead (h : Chosen w q i j x y xs ys) (hk : q.lines (k/2)) :
    Placed q k (rootOf u i j (readPath i j xs ys k).1) (readPath i j xs ys k).2 := by
  have d := pathRead v h hk
  generalize readPath i j xs ys k = rp at d ⊢
  obtain ⟨r,ls⟩ := rp
  dsimp only at d ⊢
  have o := ordinary h d
  have U := actual h d
  have par := h.parent
  by_cases eq : i = j
  · subst j
    have eq' : r = i := d.root.elim id id
    subst r
    rw [ite_eq_left rfl] at par
    obtain ⟨a,pr,eq⟩ := Option.map_eq_some_iff.mp par
    change a.val = i at eq
    subst i
    have out : ¬q.lines (a.val/2) := by
      intro m
      have nope := h.away
      rcases (h.lines _).mp m with l|l|e
      · exact nope (List.mem_append_left _ l)
      · exact nope (List.mem_append_right _ l)
      exact e.1 rfl
    rw [rootOf,ite_eq_left rfl]
    refine ⟨.inr ⟨by simp [pr],rfl⟩,o,d.single,
      .inr (d.member.resolve_left (fun e => out (e ▸ hk))),?_⟩
    apply (flatten (holesFew o _ _)).mpr
    exact mapUnique (flipped a.val (tip u)) (domainCopy o out hk)
      (fun _ ma _ mb => edgesCopy v o pr out ma.1 mb.1) U
  rw [ite_eq_right eq] at par
  have re : r/2 = i/2 := d.root.elim (fun e => by rw [e]) (fun e => by rw [e,h.same])
  have inr : q.lines (r/2) := (h.lines _).mpr (.inr (.inr ⟨eq,re⟩))
  have yes : source t.B (r/2) = true := by rw [re]; exact h.src eq
  rw [rootOf,ite_eq_right eq]
  refine ⟨.inl ⟨Option.map_eq_none_iff.mp par,inr,yes⟩,o,d.single,d.member,?_⟩
  have sub : ∀ a, domain r ls a → q.lines (a/2) := by
    rintro a (rfl|m)
    · exact inr
    exact (o _ m).1
  apply (flatten (holesFew o _ _)).mpr
  exact mapUnique (f:=id) (fun _ => rfl) (fun _ => Iff.rfl)
    (fun a ma b mb _ => inner v q (sub a ma.1) (sub b mb.1)) U


open ForestLine.Executable

def choicePlan (u : Input F P) (c : Choice) (k : Nat) : Nat × List Nat :=
  let a := readPath c.i c.j c.xs c.ys k
  (rootOf u c.i c.j a.1,a.2)

def choiceRoute (u : Input F P) (c : Choice) (k : Nat) : List Nat :=
  route (choicePlan u c k).1 (choicePlan u c k).2

def routeAt (u : Input F P) (z : Result P) (k : Nat) : List Nat :=
  choiceRoute u (select u z) k

include v in
theorem exactChoice {c : Choice} (h : Matches c q) (hk : q.lines (k/2)) :
    Placed q k (choicePlan u c k).1 (choicePlan u c k).2 :=
  placeRead v h hk

theorem routeReady (run : ParityEncounter.run u sc = .merge t z) :
    ∃ w : Certificate u sc t z, ∃ q : Post w, ∃ s, Readout (select u z) q ∧
      q.Physical ∧ step u sc t z = some s ∧ Accurate q s ∧
      NextBlock q (fun x => x ∈ s.R) s.L ∧
      ∀ k, q.lines (k/2) →
        k ∈ routeAt u z k ∧
        ParitySenderPair.Port (q.after (fun x => x ∈ s.R) s.L s.time)
          (routeAt u z k) (routeAt u z k) k ∧
        Unique (ParityTight.plain (Touch q.table)) (holes (routeAt u z k) k) ∧
        ∀ W D, exactTrace q W (routeAt u z k) → routeAt u z k ⊆ W → D ⊆ W →
          (∀ i, holes (routeAt u z k) k i → i ∈ D) → (k ∈ D → q.node.live k) →
          Piece (q.after (fun x => x ∈ s.R) s.L s.time) W D (routeAt u z k) k := by
  have h := ParityEncounter.progress u sc
  rw [run] at h
  obtain ⟨w,q,s,r,p,e,a⟩ := Executable.actual run
  refine ⟨w,q,s,r,p,e,a,?_,?_⟩
  · have f := p.final.1
    rw [←a.output] at f
    exact nextBlock h.1.1 r.chosen f
  intro k hk
  have M := exactChoice h.1.1 r.chosen hk
  exact ⟨M.point,newPort M a.fired.positive (fun _ hi _ => hi),
    unrestricted h.1.1 r.chosen.ready M,fun _ _ => newPiece h.1.1 M a.fired.positive r.chosen.ready⟩


#print axioms parse
#print axioms picked
#print axioms pathRead
#print axioms placeRead
#print axioms exactChoice
#print axioms routeReady
end ForestFirstPorts
