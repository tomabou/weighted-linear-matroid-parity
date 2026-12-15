import ForestFirstPorts
import ForestDual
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

theorem backLabels (p : Way' w a xs x) (s : Way' w j ys y)
    (d : (idsOf ((a::xs) ++ (j::ys))).Nodup) :
    Sends u t z ((a::xs)++(j::ys)) ∧
    Inlets u t z (recv (strand z a xs) ++ recv (strand z j ys)) := by
  have h := d
  rw [idsAppend,idsCons,idsCons,List.nodup_append] at h
  constructor
  · refine ⟨d,?_⟩
    intro i hi
    rcases List.mem_append.mp hi with m|m
    · exact (sendsWay p h.1).2 _ m
    exact (sendsWay s h.2.1).2 _ m
  rw [recvLine,recvLine,←List.map_append]
  apply inletsMarked
  · rw [idsAppend]
    exact List.nodup_append.mpr ⟨(List.nodup_cons.mp h.1).2,(List.nodup_cons.mp h.2.1).2,
      fun _ hx _ hy => h.2.2 _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy)⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (marks p i) (marks s i)

theorem backDomain (p : Way' w a xs x) (s : Way' w j ys y)
    (d : (idsOf ((a::xs) ++ (j::ys))).Nodup) (ma : marked u t z a) :
    ∀ k, k ∈ ((a::xs)++(j::ys)) ++ (recv (strand z a xs) ++ recv (strand z j ys)) ↔
      domain j ((a::xs)++ys) k ∧ k ≠ gate z a := by
  intro k
  rw [← (across (a::xs) (j::ys) (recv (strand z a xs)) (recv (strand z j ys))).mem_iff,
    List.mem_append,allPoints p,allPoints s]
  have ha : a/2 ∉ idsOf xs ++ j/2::idsOf ys := by
    rw [idsAppend,idsCons,idsCons,List.cons_append,List.nodup_cons] at d
    exact d.1
  obtain ⟨_,_,eg,ne⟩ := ma
  have eq : k/2 = a/2 ↔ k = a ∨ k = gate z a := by omega
  simp only [domain,idsAppend,idsCons,List.mem_cons,List.mem_append] at *
  grind

include v in
theorem reverseMatch (p : Way' w a xs x) (s : Way' w j ys y)
    (d : (idsOf ((a::xs) ++ (j::ys))).Nodup) (ma : marked u t z a)
    (E : (G u t z).edge x y) :
    Unique (G u t z) (fun k => domain j ((a::xs)++ys) k ∧ k ≠ gate z a) := by
  obtain ⟨senders,recs⟩ := backLabels p s d
  have cover := double x y (strand z a xs) (strand z j ys)
  rw [sendLine p,sendLine s] at cover
  apply retype (backDomain p s d ma)
  apply certify (w:=w) v senders recs cover
  · intro e he
    rcases List.mem_cons.mp he with eq|h
    · subst e
      exact ⟨E,(oldAtlas u sc w).rev _ _ E⟩
    exact (List.mem_append.mp h).elim (edges p e) (edges s e)
  right
  refine ⟨?_,spare (w:=w) v senders⟩
  simp only [List.length_append,List.length_cons,recvLine,List.length_map]
  omega

structure Recorded (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P)
    (i j : Nat) (xs ys : List Nat) (k r : Nat) (ls : List Nat) : Prop where
  root : r = i ∨ r = j
  single : (idsOf ls).Nodup
  inside : ls ⊆ xs++ys
  member : domain r ls k
  unique : Unique (G u t z) (fun v => domain r ls v ∧ v ≠ k)

variable {k : Nat} {ls : List Nat}

omit [DecidableLE P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Recorded.flip (h : Recorded u t z i j xs ys k r ls) :
    Recorded u t z j i ys xs k r ls :=
  ⟨h.root.symm,h.single,fun _ hm => List.mem_append.mpr (List.mem_append.mp (h.inside hm)).symm,
    h.member,h.unique⟩

omit [DecidableLE P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem sourceRoute (o : k = i ∨ k = j) : Recorded u t z i j xs ys k k [] := by
  refine ⟨o,.nil,List.nil_subset _,.inl rfl,?_⟩
  have none : ∀ v, domain k [] v ∧ v ≠ k → False := by
    simp [domain,idsOf]
  exact ⟨id,⟨fun _ h => (none _ h).elim,fun _ h => (none _ h).elim,
    fun _ h => (none _ h).elim,fun _ h => (none _ h).elim,
    fun _ _ _ _ h _ => (none _ h.1).elim⟩,fun _ _ _ h => (none _ h).elim⟩

theorem permLeft (d : (idsOf xs ++ idsOf ys).Nodup) (away : j/2 ∉ idsOf xs ++ idsOf ys) :
    (idsOf (xs ++ (j::ys))).Nodup := by
  rw [idsAppend,idsCons]
  exact List.perm_middle.symm.nodup (List.nodup_cons.mpr ⟨away,d⟩)

include v in
theorem armTarget (p : Way' w i xs x) (s : Way' w j ys y) (same : i/2 = j/2)
    (d : (idsOf xs ++ idsOf ys).Nodup) (away : i/2 ∉ idsOf xs ++ idsOf ys)
    (diff : x/2 ≠ y/2) (E : (G u t z).edge x y) (hx : k/2 ∈ idsOf xs) :
    ∃ r ls, Recorded u t z i j xs ys k r ls := by
  obtain ⟨a,ha,eq⟩ := idOf hx
  have m := marks p _ ha
  obtain ⟨left,right,eq'⟩ := List.mem_iff_append.mp ha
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
    refine ⟨i,left++[a],.inl rfl,(List.nodup_append.mp nd).1,?_,?_,
      forwardMatch v p di sy diff E⟩
    · rw [List.append_cons left a right]
      exact fun _ hm => List.mem_append_left _ (List.mem_append_left _ hm)
    exact .inr (idMem (List.mem_append_right _ List.mem_cons_self))
  · subst k
    have dp := (take p).2
    rw [List.append_assoc left (a::right) (j::ys),idsAppend left] at dj
    have suffix := (List.nodup_append.mp dj).2.1
    have nd := (List.nodup_append.mp d).1
    rw [idsAppend left] at nd d
    have trunc := (List.nodup_append.mp nd).2.1
    refine ⟨j,(a::right)++ys,.inr rfl,?_,?_,?_,reverseMatch v dp s suffix m E⟩
    · rw [idsAppend]
      obtain ⟨_,r,h⟩ := List.nodup_append.mp d
      exact List.nodup_append.mpr ⟨trunc,r,fun _ l => h _ (List.mem_append_right _ l)⟩
    · intro b hb
      exact List.mem_append.mpr ((List.mem_append.mp hb).imp_left (List.mem_append_right _))
    right
    rw [pair.1]
    exact idMem (List.mem_append_left _ List.mem_cons_self)

include v in
/-- Ordinary terminals yield either the forward prefix or the
opposite arm followed by the reversed suffix. Root terminals are
singletons, including the two exits of a source. -/
theorem recordAll (h : Chosen w q i j x y xs ys) (hk : q.lines (k/2)) :
    ∃ r ls, Recorded u t z i j xs ys k r ls := by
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
  rcases (h.lines _).mp hk with l|r|⟨ne,eq⟩
  · exact armTarget v h.left h.right h.same h.unique h.away dx E l
  · have d := List.perm_append_comm.nodup h.unique
    have a : j/2 ∉ idsOf ys ++ idsOf xs := by
      rw [←h.same]; exact fun hh => h.away (List.mem_append.mpr (List.mem_append.mp hh).symm)
    obtain ⟨r,ls,H⟩ := armTarget v h.right h.left h.same.symm d a (Ne.symm dx)
      ((oldAtlas u sc w).rev _ _ E) r
    exact ⟨r,ls,H.flip⟩
  · have same := h.same
    exact ⟨k,[],sourceRoute (by omega)⟩

section Transfer
variable {V : Type} {A B : V → V → Prop} {p q' : V → Prop}
  {f m : V → V}

def via (f m : V → V) (i : V) := f (m (f i))

theorem mapMatch (inv : ∀ i, f (f i) = i) (support : ∀ i, p i → q' (f i))
    (back : ∀ i, q' i → p (f i))
    (edge : ∀ i, p i → ∀ j, p j → i ≠ j → A i j → B (f i) (f j))
    (M : Match (ParityTight.plain A) p m) :
    Match (ParityTight.plain B) q' (via f m) := by
  refine ⟨fun i h => support _ (M.maps _ (back i h)),?_,?_,?_,?_⟩
  · intro i hi
    rw [via,via,inv,M.inv _ (back i hi),inv]
  · intro i hi e
    apply M.non _ (back i hi)
    have t := congrArg f e
    rwa [via,inv] at t
  · intro i hi
    have t := edge _ (back i hi) _ (M.maps _ (back i hi)) (M.non _ (back i hi)) (M.edge _ (back i hi))
    rw [inv] at t
    exact t
  exact fun _ h => False.elim h

theorem mapUnique (inv : ∀ i, f (f i) = i) (support : ∀ i, p i ↔ q' (f i))
    (edge : ∀ i, p i → ∀ j, p j → i ≠ j → (A i j ↔ B (f i) (f j)))
    (U : Unique (ParityTight.plain A) p) :
    Unique (ParityTight.plain B) q' := by
  obtain ⟨m,M,e⟩ := U
  have forth : ∀ i, p i → q' (f i) := fun _ => (support _).mp
  have back : ∀ i, q' i → p (f i) := by
    intro i hi
    apply (support _).mpr
    rwa [inv]
  refine ⟨_,mapMatch inv forth back (fun i hi j hj ne => (edge i hi j hj ne).mp) M,?_⟩
  intro n N i hi
  have rev : Match (ParityTight.plain A) p (via f n) := by
    apply mapMatch inv back forth _ N
    intro a ha b hb ne E
    apply (edge _ (back _ ha) _ (back _ hb) (by
      intro bad
      have eq := congrArg f bad
      rw [inv,inv] at eq
      exact ne eq)).mpr
    rwa [inv,inv]
  have eq := congrArg f (e _ rev _ (back i hi))
  rw [via,inv,inv] at eq
  exact eq

def flipPoint [DecidableEq V] (a b i : V) :=
  if i = a then b else if i = b then a else i

theorem flipped [DecidableEq V] (a b : V) : ∀ i, flipPoint a b (flipPoint a b i) = i := by
  intro i
  unfold flipPoint
  grind
end Transfer

theorem flatten {V : Type} {H : Graph V} {p : V → Prop}
    (h : ∀ c, H.pos c → Few (fun x => p x ∧ c x)) :
    Unique H p ↔ Unique (ParityTight.plain H.edge) p := by
  have trim {m : V → V} (M : Match H p m) :
      Match (ParityTight.plain H.edge) p m :=
    ⟨M.maps,M.inv,M.non,M.edge,fun _ no => False.elim no⟩
  have grow {m : V → V} (M : Match (ParityTight.plain H.edge) p m) :
      Match H p m := ⟨M.maps,M.inv,M.non,M.edge,fun c hc i j hi hj =>
        h c hc i j ⟨hi.1,hi.2.1⟩ ⟨hj.1,hj.2.1⟩⟩
  constructor
  · rintro ⟨m,M,t⟩
    exact ⟨m,trim M,fun _ N => t _ (grow N)⟩
  rintro ⟨m,M,t⟩
  exact ⟨m,grow M,fun _ N => t _ (trim N)⟩

def RouteAll (q : Post w) (ls : List Nat) :=
  ∀ j ∈ idsOf ls, q.lines j ∧ source t.B j = false

theorem ordinary (h : Chosen w q i j x y xs ys)
    (d : Recorded u t z i j xs ys k r ls) : RouteAll q ls := by
  intro m hm
  obtain ⟨a,ha,e⟩ := List.mem_map.mp hm
  change a/2 = m at e
  subst m
  rcases List.mem_append.mp (d.inside ha) with l|l
  · exact ⟨(h.lines _).mpr (.inl (idMem l)), (marks h.left _ l).2.1⟩
  exact ⟨(h.lines _).mpr (.inr (.inl (idMem l))), (marks h.right _ l).2.1⟩

theorem fewDomain (o : RouteAll q ls) (r : Nat) :
    ∀ c, q.graph.pos c → Few (fun i => domain r ls i ∧ c i) := by
  rintro _ ⟨a,ha,_,rfl⟩
  have src : source t.B a = true := (ParityPriceMotion.enabled _ _ _ ha).2
  have only : ∀ x, domain r ls x ∧ ParityPriceMotion.S a x = true → x = r := by
    rintro x ⟨m,sx⟩
    exact m.resolve_right (fun bad => Bool.false_ne_true
      ((o _ bad).2.symm.trans (show source t.B (x/2) = true from by
         rw [show x/2 = a from of_decide_eq_true sx,src])))
  exact fun _ _ h h' => (only _ h).trans (only _ h').symm

theorem holesFew (o : RouteAll q ls) (r k : Nat) :
    ∀ c, q.graph.pos c → Few (fun i => (domain r ls i ∧ i ≠ k) ∧ c i) :=
  fun c hc i j hi hj => fewDomain o r c hc i j ⟨hi.1.1,hi.2⟩ ⟨hj.1.1,hj.2⟩

theorem actual (h : Chosen w q i j x y xs ys) (d : Recorded u t z i j xs ys k r ls) :
    Unique (ParityTight.plain (G u t z).edge) (fun a => domain r ls a ∧ a ≠ k) :=
  (flatten (H:=G u t z) (p:=fun a => domain r ls a ∧ a ≠ k)
    (holesFew (ordinary h d) r k)).mp d.unique

include v in
omit [DecidableEq F] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem support {x y : Nat} :
    ParityNonzero.edge t.M t.B t.N x y ↔ Touch t.M x y := by
  exact ⟨fun m => m.imp (fun h => h.2.2) (fun h => h.2.2),
    fun m => m.imp (fun h => ⟨(v.panel _ _ h).1,(v.panel _ _ h).2,h⟩)
      (fun h => ⟨(v.panel _ _ h).1,(v.panel _ _ h).2,h⟩)⟩

include v in
theorem inner {x y : Nat} (q : Post w) (hx : q.lines (x/2)) (hy : q.lines (y/2)) :
    (G u t z).edge x y ↔ q.graph.edge x y := by
  change (ParityNonzero.edge t.M t.B t.N x y ∧ _) ↔
    (Touch q.table x y ∧ charge u t z x y = q.signed x + q.signed y)
  rw [support v,Touch,Touch,q.internal hx hy,q.internal hy hx,
    q.oldPrice (q.reached _ hx).1,q.oldPrice (q.reached _ hy).1]

include v in
theorem copied {r : Axis u t z} (pr : q.parent = some r) (outside : ¬ q.lines (r.val/2))
    (hy : q.lines (y/2)) :
    (G u t z).edge r.val y ↔ q.graph.edge (tip u) y := by
  have diff : r.val/2 ≠ y/2 := fun e => outside (e.symm ▸ hy)
  have diff' : tip u / 2 ≠ y/2 :=
    fun e => (fresh (u:=u) (k:=tip u) (e.symm ▸ (q.reached _ hy).1)).1 rfl
  rw [G,crossing u diff,support v]
  change (Touch t.M r.val y ∧ _) ↔
    (Touch q.table (tip u) y ∧ charge u t z (tip u) y = q.signed (tip u) + q.signed y)
  rw [q.tipCopy v pr hy,separated diff',Post.signed,Post.signed,q.tipHeight pr,
    q.oldHeight (q.reached _ hy).1]
  grind

theorem symmG (w : Certificate u sc t z) :
    (G u t z).edge x y ↔ (G u t z).edge y x :=
  ⟨(oldAtlas u sc w).rev _ _,(oldAtlas u sc w).rev _ _⟩

theorem symmPost (q : Post w) :
    q.graph.edge x y ↔ q.graph.edge y x := by
  change (Touch q.table x y ∧ charge u t z x y = q.signed x + q.signed y) ↔
    (Touch q.table y x ∧ charge u t z y x = q.signed y + q.signed x)
  unfold charge
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
  exact and_congr or_comm Iff.rfl

theorem keepPoint (o : RouteAll q ls) (out : ¬q.lines (r/2)) (m : a/2 ∈ idsOf ls) :
    flipPoint r (tip u) a = a := by
  have h := (o _ m).1
  have e : a ≠ r := fun eq => out (eq ▸ h)
  simp only [flipPoint,ite_eq_right e,ite_eq_right (fresh (q.reached _ h).1).1]

theorem domainCopy (o : RouteAll q ls) (out : ¬q.lines (r/2)) (hk : q.lines (k/2)) :
    ∀ a, (domain r ls a ∧ a ≠ k) ↔
      (domain (tip u) ls (flipPoint r (tip u) a) ∧ flipPoint r (tip u) a ≠ k) := by
  have char : ∀ a, domain r ls a ↔ domain (tip u) ls (flipPoint r (tip u) a) := by
    intro a
    constructor
    · rintro (e|m)
      · subst a; exact .inl (ite_eq_left rfl)
      rw [keepPoint o out m]
      exact .inr m
    rintro (e|m)
    · left
      have eq := congrArg (flipPoint r (tip u)) e
      rw [flipped] at eq
      rw [eq,flipPoint]
      grind
    right
    have eq := keepPoint o out m
    rw [flipped] at eq
    exact eq.symm ▸ m
  have same : flipPoint r (tip u) k = k := by
    have e : k ≠ r := fun eq => out (eq ▸ hk)
    simp only [flipPoint,ite_eq_right e,ite_eq_right (fresh (q.reached _ hk).1).1]
  intro a
  rw [char]
  refine and_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro rfl; exact same
  · intro e
    have h := congrArg (flipPoint r (tip u)) e
    rwa [flipped,same] at h

include v in
theorem edgesCopy (o : RouteAll q ls) {r : Axis u t z}
    (pr : q.parent = some r) (outside : ¬q.lines (r.val/2))
    (ha : domain r.val ls a) (hb : domain r.val ls b) (ne : a ≠ b) :
    (G u t z).edge a b ↔
      q.graph.edge (flipPoint r.val (tip u) a) (flipPoint r.val (tip u) b) := by
  rcases ha with h|h <;> rcases hb with l|l
  · exact False.elim (ne (h.trans l.symm))
  · subst a
    rw [keepPoint o outside l,show flipPoint r.val (tip u) r.val = tip u from ite_eq_left rfl]
    exact copied v pr outside (o _ l).1
  · subst b
    rw [keepPoint o outside h,show flipPoint r.val (tip u) r.val = tip u from ite_eq_left rfl,
      symmG w,symmPost q]
    exact copied v pr outside (o _ h).1
  rw [keepPoint o outside h,keepPoint o outside l]
  exact inner v q (o _ h).1 (o _ l).1

def anchor (q : Post w) (r : Nat) :=
  (q.parent = none ∧ q.lines (r/2) ∧ source t.B (r/2) = true) ∨
  (q.parent ≠ none ∧ r = tip u)

structure Placed (q : Post w) (k r : Nat) (ls : List Nat) : Prop where
  origin : anchor q r
  normal : RouteAll q ls
  single : (idsOf ls).Nodup
  member : domain r ls k
  unique : Unique q.graph (fun a => domain r ls a ∧ a ≠ k)

include v in
theorem placed (h : Chosen w q i j x y xs ys) (hk : q.lines (k/2)) :
    ∃ r ls, Placed q k r ls := by
  obtain ⟨r,ls,d⟩ := recordAll v h hk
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
    refine ⟨tip u,ls,.inr ⟨by simp [pr],rfl⟩,o,d.single,
      .inr (d.member.resolve_left (fun e => out (e ▸ hk))),?_⟩
    apply (flatten (holesFew o _ _)).mpr
    exact mapUnique (flipped a.val (tip u)) (domainCopy o out hk)
      (fun _ ma _ mb => edgesCopy v o pr out ma.1 mb.1) U
  rw [ite_eq_right eq] at par
  have re : r/2 = i/2 := d.root.elim (fun e => by rw [e]) (fun e => by rw [e,h.same])
  have inr : q.lines (r/2) := (h.lines _).mpr (.inr (.inr ⟨eq,re⟩))
  have yes : source t.B (r/2) = true := by rw [re]; exact h.src eq
  refine ⟨r,ls,.inl ⟨Option.map_eq_none_iff.mp par,inr,yes⟩,o,d.single,d.member,?_⟩
  have sub : ∀ a, domain r ls a → q.lines (a/2) := by
    rintro a (rfl|m)
    · exact inr
    exact (o _ m).1
  apply (flatten (holesFew o _ _)).mpr
  exact mapUnique (f:=id) (fun _ => rfl) (fun _ => Iff.rfl)
    (fun a ma b mb _ => inner v q (sub a ma.1) (sub b mb.1)) U

def ports (ls : List Nat) := ends ((idsOf ls).map ParityCode.pair)
def route (r : Nat) (ls : List Nat) := r :: ports ls

theorem portMem (ls : List Nat) (i : Nat) : i ∈ ports ls ↔ i/2 ∈ idsOf ls := by
  induction ls with
  | nil => simp [ports,idsOf,ends]
  | cons a as ih =>
    change i ∈ 2*(a/2)::(2*(a/2)+1)::ports as ↔ i/2 ∈ a/2 :: idsOf as
    simp only [List.mem_cons,ih]
    rw [← _root_.or_assoc]
    exact or_congr (by omega) Iff.rfl

theorem routeMem (r : Nat) (ls : List Nat) (i : Nat) :
    i ∈ route r ls ↔ domain r ls i := by
  rw [route,domain,List.mem_cons,portMem]

theorem portSize (ls : List Nat) : (ports ls).length = 2*ls.length := by
  induction ls with
  | nil => rfl
  | cons a as ih =>
    change (ports as).length+1+1 = 2*(as.length+1)
    omega

theorem portSimple (nd : (idsOf ls).Nodup) : (ports ls).Nodup := by
  induction ls with
  | nil => exact .nil
  | cons a as ih =>
    rw [idsCons,List.nodup_cons] at nd
    change (2*(a/2)::(2*(a/2)+1)::ports as).Nodup
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons,portMem,portMem]
    rw [show 2*(a/2)/2 = a/2 by omega,show (2*(a/2)+1)/2 = a/2 by omega]
    exact ⟨fun m => nd.1 (m.resolve_left (by omega)),nd.1,ih nd.2⟩

theorem Placed.nd (m : Placed q k r ls) : (route r ls).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,portSimple m.single⟩
  intro bad
  obtain ⟨inr,no⟩ := m.normal _ ((portMem _ _).mp bad)
  rcases m.origin with h|h
  · exact Bool.false_ne_true (no.symm.trans h.2.2)
  exact (fresh (q.reached _ inr).1).1 h.2

theorem Placed.point (m : Placed q k r ls) : k ∈ route r ls := (routeMem _ _ _).mpr m.member

theorem Placed.trace (m : Placed q k r ls) :
    ∀ c, q.graph.pos c → Few (fun i => i ∈ route r ls ∧ c i) :=
  fun c hc i j hi hj => fewDomain m.normal r c hc i j
    ⟨(routeMem _ _ _).mp hi.1,hi.2⟩ ⟨(routeMem _ _ _).mp hj.1,hj.2⟩

theorem Placed.port (m : Placed q k r ls) :
    ParitySenderPair.Port q.graph (route r ls) (route r ls) k := by
  refine ⟨m.nd,?_,retype (p:=fun a => domain r ls a ∧ a ≠ k)
      (fun a => and_congr (routeMem _ _ a).symm Iff.rfl) m.unique,
    fun _ _ _ _ _ _ hy _ => hy,?_⟩
  · rw [route,List.length_cons,portSize]
    omega
  intro c hc ck
  refine ⟨[k],by simp,rfl,fun i => ⟨?_,?_⟩⟩
  · rintro h
    rw [List.mem_singleton.mp h]
    exact ⟨m.point,ck⟩
  exact fun h => List.mem_singleton.mpr (m.trace c hc i k h ⟨m.point,ck⟩)

include v in
theorem unrestricted (ok : Prepared q) (m : Placed q k r ls) :
    Unique (ParityTight.plain (Touch q.table)) (holes (route r ls) k) := by
  have e : holes (route r ls) k = (fun i => i ∈ (route r ls).erase k) := by
    funext i
    exact propext (m.nd.mem_erase_iff.trans and_comm).symm
  have M := m.port.child.unique
  rw [e] at M ⊢
  exact ParityTight.unique (q.dual v ok) (m.nd.erase _) M

/-- All real points in the new region, even the hidden gate, receive a
BR4 witness.  This is a statement about every run with a merge at its
first encounter. Both normal orientations and source roots are covered. -/
theorem fromInput (run : ParityEncounter.run u sc = .merge t z) :
    ∃ w : Certificate u sc t z, ∃ q : Post w,
      (∃ i j x y xs ys, Chosen w q i j x y xs ys) ∧
      ∀ k, q.lines (k/2) → ∃ r ls,
        Placed q k r ls ∧ k ∈ route r ls ∧
        ParitySenderPair.Port q.graph (route r ls) (route r ls) k ∧
        Unique (ParityTight.plain (Touch q.table)) (holes (route r ls) k) := by
  have H := ParityEncounter.progress u sc
  rw [run] at H
  have v := H.1.1
  obtain ⟨q,i,j,x,y,xs,ys,h⟩ := chosen v H.1.2.2.2 H.2
  refine ⟨_,q,⟨_,_,_,_,_,_,h⟩,?_⟩
  intro k hk
  obtain ⟨r,ls,m⟩ := placed v h hk
  exact ⟨r,ls,m,m.point,m.port,unrestricted v h.ready m⟩

#print axioms backLabels
#print axioms backDomain
#print axioms reverseMatch
#print axioms Recorded.flip
#print axioms sourceRoute
#print axioms permLeft
#print axioms armTarget
#print axioms recordAll
#print axioms mapMatch
#print axioms mapUnique
#print axioms flipped
#print axioms flatten
#print axioms ordinary
#print axioms fewDomain
#print axioms holesFew
#print axioms actual
#print axioms support
#print axioms inner
#print axioms copied
#print axioms symmG
#print axioms symmPost
#print axioms keepPoint
#print axioms domainCopy
#print axioms edgesCopy
#print axioms placed
#print axioms portMem
#print axioms routeMem
#print axioms portSize
#print axioms portSimple
#print axioms Placed.nd
#print axioms Placed.point
#print axioms Placed.trace
#print axioms Placed.port
#print axioms unrestricted
#print axioms fromInput
end ForestFirstPorts
