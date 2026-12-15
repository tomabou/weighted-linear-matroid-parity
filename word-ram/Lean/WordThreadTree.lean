import WordThreadLoop

/-! A concrete in-order encoding. For n sorted sender labels there are
n pairs of child pointers, generated solely from n and two base addresses.
The labels are zipped into the fixed five-word template, and n+1 identical
zero sentinels follow. No externally chosen tree, hit, or child is needed. -/
namespace WordRAM.Native.Consult.Array
open Ordinary Probe Threaded Mixed WordFredman
open RollCode (Tape)
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {F : Type} {X : Tape F} {b f m nodes leaves d n off i j : Nat}
    {xs ys : List Cell} {as bs : List Nat} {ρ : State b f}

def root (nodes leaves off n : Nat) :=
  if n=0 then leaves+off else nodes+5*(off+n/2)

/-- Right half is the yes child: a negative pivot means continue right. -/
def links (nodes leaves off n : Nat) : Nat × Nat :=
  let h := n/2
  (root nodes leaves (off+h+1) (n-h-1),root nodes leaves off h)

def pointers (nodes leaves : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | d+1,off,n =>
    if n=0 then [] else
    let h := n/2
    pointers nodes leaves d off h ++
      links nodes leaves off n :: pointers nodes leaves d (off+h+1) (n-h-1)

def row (z link : Nat × Nat) := [1,z.1,z.2,link.1,link.2]

def fill (xs tags : List (Nat × Nat)) := (List.zipWith row xs tags).flatten

def image (nodes leaves d off : Nat) (xs : List Cell) :=
  fill xs (pointers nodes leaves d off xs.length)

theorem count (fit : n<2^d) :
    (pointers nodes leaves d off n).length=n := by
  induction d generalizing off n with
  | zero =>
    have : n=0 := by rw [Nat.pow_zero] at fit;omega
    simp [pointers,this]
  | succ d ih =>
    rw [Nat.pow_succ] at fit
    rw [pointers]
    split
    · simp_all only [List.length_nil]
    simp only [List.length_append,List.length_cons]
    rw [ih (by omega),ih (by omega)]
    omega

theorem words (fit : xs.length<2^d) : (image nodes leaves d off xs).length=5*xs.length := by
  have aux (ys tags : List Cell) (e : ys.length=tags.length) : (fill ys tags).length=5*ys.length := by
    induction ys generalizing tags with
    | nil => simp [fill]
    | cons x ys ih =>
      cases tags with
      | nil => simp at e
      | cons t ts =>
        have q := ih ts (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using e)
        change (row x t ++ fill ys ts).length = _
        rw [List.length_append,q,List.length_cons]
        have : (row x t).length=5 := rfl
        omega
  exact aux _ _ (count fit).symm

def Holds (X : Tape F) (base : Nat) (values : List Nat) :=
  ∀ i z, values[i]?=some z → X.ix (base+i)=z

theorem halves (q : Holds X i (as++bs)) :
    Holds X i as ∧ Holds X (i+as.length) bs := by
  constructor
  · intro k z e
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
    exact q k z (by rw [List.getElem?_append_left lt];exact e)
  intro k z e
  rw [Nat.add_assoc]
  exact q (as.length+k) z (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];exact e)

theorem split (fit : xs.length<2^(d+1)) {z : Cell} (e : xs.drop (xs.length/2)=z::ys) :
    let h := xs.length/2
    image nodes leaves (d+1) off xs =
      image nodes leaves d off (xs.take h) ++
      (row z (links nodes leaves off xs.length) ++ image nodes leaves d (off+h+1) ys) := by
  let h := xs.length/2
  have left : (xs.take h).length=h := by rw [List.length_take];unfold h;omega
  have right : xs.length-h-1=ys.length := by
    have num := congrArg List.length e
    rw [List.length_cons,List.length_drop] at num
    unfold h;omega
  have full : xs.take h ++ z::ys=xs := by rw [←e];exact List.take_append_drop _ _
  have len := congrArg List.length full
  rw [List.length_append,List.length_cons,left] at len
  rw [Nat.pow_succ] at fit
  have size : h<2^d := by unfold h;omega
  change image nodes leaves (d+1) off xs = image nodes leaves d off (xs.take h) ++ _
  unfold image fill
  rw [pointers,ite_eq_right (show xs.length≠0 by omega)]
  change (List.zipWith row xs (pointers nodes leaves d off h ++ links nodes leaves off xs.length ::
    pointers nodes leaves d (off+h+1) (xs.length-h-1))).flatten = _
  conv => lhs;arg 1;arg 2;rw [←full]
  rw [List.zipWith_append (left.trans (count size).symm), List.flatten_append,
    left,right]
  rfl

theorem wired (fit : xs.length<2^d) (low : 28≤nodes) (first : 28≤leaves)
    (cap : Small b (nodes+5*(off+xs.length))) (lim : Small b (leaves+(off+xs.length)))
    (labels : ∀ z∈xs, z.1<m ∧ z.2<m)
    (null : ∀ l, off≤l → l≤off+xs.length → X.ix (leaves+l)=0)
    (arr : Holds X (nodes+5*off) (image nodes leaves d off xs))
    (high : ∀ l, 28≤l → Small b l → index ρ l=X.ix l) :
    Wired ρ leaves m (root nodes leaves off xs.length) (grow d off xs) := by
  induction d generalizing off xs with
  | zero =>
    have eq : xs=[] := List.length_eq_zero_iff.mp (by rw [Nat.pow_zero] at fit;omega)
    subst xs
    refine .stop (by omega) lim ?_
    rw [high (leaves+off) (by omega) lim,null _ (by omega) (by omega)]
  | succ d ih =>
    let h := xs.length/2
    let left := xs.take h
    have len : left.length=h := by unfold left h;rw [List.length_take];omega
    have eq : left++xs.drop h=xs := List.take_append_drop _ _
    rw [grow]
    cases e : xs.drop h with
    | nil =>
      rw [e] at eq
      have eqL := congrArg List.length eq
      rw [List.length_append,List.length_nil,len] at eqL
      have empty : xs=[] := List.length_eq_zero_iff.mp (by unfold h at eqL;omega)
      rw [empty]
      have ok := lim.down (show leaves+off≤leaves+(off+xs.length) by omega)
      refine .stop (by omega) ok ?_
      rw [high _ (by omega) ok,null _ (by omega) (by omega)]
    | cons z ys =>
      rw [e] at eq
      have eqL := congrArg List.length eq
      rw [List.length_append,List.length_cons,len] at eqL
      rw [split fit e] at arr
      rw [Nat.pow_succ] at fit
      have lfit : left.length < 2^d := by unfold h at len;omega
      have rfit : ys.length < 2^d := by unfold h at eqL;omega
      obtain ⟨al,other⟩ := halves arr
      obtain ⟨mid,ar⟩ := halves other
      let idx := nodes+5*(off+h)
      have sl : (image nodes leaves d off left).length=5*h := (words lfit).trans (by rw [len])
      have pivot : Holds X idx (row z (links nodes leaves off xs.length)) := by
        rw [show idx=nodes+5*off+(image nodes leaves d off left).length by unfold idx;omega]
        exact mid
      have nr : Holds X (nodes+5*(off+h+1)) (image nodes leaves d (off+h+1) ys) := by
        have sz : (row z (links nodes leaves off xs.length)).length=5 := rfl
        rw [show nodes+5*(off+h+1)=nodes+5*off+(image nodes leaves d off left).length+
          (row z (links nodes leaves off xs.length)).length by omega]
        exact ar
      have on (z') (l : z'∈left++z::ys) := labels _ (by rw [←eq];exact l)
      have label := on z (by simp)
      have tail := ih rfit (cap.down (by omega)) (lim.down (by omega))
        (fun z' l => on z' (by simp [l])) (fun l a b => null _ (by omega) (by omega)) nr
      have pref := ih lfit (cap.down (by omega)) (lim.down (by omega))
        (fun z' l => on z' (by simp [l])) (fun l a b => null _ (by omega) (by omega)) al
      have low' : 28≤idx := by unfold idx;omega
      have room := cap.down (show idx+4≤nodes+5*(off+xs.length) by unfold idx;omega)
      have get (j : Nat) (hj : j≤4) (v) (e : (row z (links nodes leaves off xs.length))[j]?=some v) :
          index ρ (idx+j)=v := (high _ (by omega) (room.down (by omega))).trans (pivot j v e)
      rw [root,ite_eq_right (show xs.length ≠ 0 by omega)]
      refine .node ?_ label.1 label.2 tail pref
      refine ⟨by omega,room,?_,get 1 (by decide) _ rfl,get 2 (by decide) _ rfl,?_,?_⟩
      · exact (get 0 (by decide) 1 rfl).symm ▸ (by decide : (1:Nat)≠0)
      · have eqr : xs.length-h-1=ys.length := by omega
        have step := get 3 (by decide) (root nodes leaves (off+h+1) (xs.length-h-1)) rfl
        rw [eqr] at step;exact step
      have step := get 4 (by decide) (root nodes leaves off h) rfl
      rw [len] at pref
      rw [len]
      exact step

def region (nodes d : Nat) (xs : List Cell) :=
  image nodes (nodes+5*xs.length) d 0 xs ++ List.replicate (xs.length+1) 0

def treeRoot (nodes n : Nat) := root nodes (nodes+5*n) 0 n

def put (X : Tape F) (nodes d : Nat) (xs : List Cell) : Tape F :=
  {X with ix := fun i =>
    if i=28 then treeRoot nodes xs.length
    else if i<nodes then X.ix i
    else (region nodes d xs)[i-nodes]?.getD (X.ix i)}

theorem length (fit : xs.length<2^d) : (region nodes d xs).length=6*xs.length+1 := by
  rw [region,List.length_append,List.length_replicate,words fit];omega

theorem write (lo : 29≤nodes) : Holds (put X nodes d xs) nodes (region nodes d xs) := by
  intro i z e
  simp only [put,ite_eq_right (show nodes+i≠28 by omega),
    ite_eq_right (show ¬nodes+i<nodes by omega),Nat.add_sub_cancel_left,e,Option.getD_some]

theorem outside (fit : xs.length<2^d) (ne : i≠28)
    (safe : i<nodes ∨ nodes+6*xs.length<i) : (put X nodes d xs).ix i=X.ix i := by
  simp only [put,ite_eq_right ne]
  split
  · rfl
  have out : (region nodes d xs).length≤i-nodes := by rw [length fit];omega
  rw [List.getElem?_eq_none out];rfl

theorem from_words (fit : xs.length<2^d) (lo : 29≤nodes) (cap : Small b (nodes+6*xs.length))
    (labels : ∀ z∈xs, z.1<m ∧ z.2<m) (rt : X.ix 28=treeRoot nodes xs.length)
    (packed : Holds X nodes (region nodes d xs)) :
    LoadedTree X b f (nodes+5*xs.length) m (grow d 0 xs) := by
  obtain ⟨data,ls⟩ := halves packed
  rw [words fit] at ls
  intro ρ high
  rw [rt]
  refine wired fit (by omega) (by omega) (cap.down (by omega)) (cap.down (by omega))
    labels ?_ data high
  intro l _ hl
  exact ls l 0 (by rw [List.getElem?_replicate,ite_eq_left (by omega)])

theorem built (fit : xs.length<2^d) (lo : 29≤nodes) (cap : Small b (nodes+6*xs.length))
    (labels : ∀ z∈xs, z.1<m ∧ z.2<m) :
    LoadedTree (put X nodes d xs) b f (nodes+5*xs.length) m (grow d 0 xs) :=
  from_words fit lo cap labels rfl (write lo)

theorem targets (fit : n<2^d) (p : Cell) (mem : p∈pointers nodes leaves d off n) :
    p.1 ≤ max (nodes+5*(off+n)) (leaves+(off+n)) ∧
    p.2 ≤ max (nodes+5*(off+n)) (leaves+(off+n)) := by
  induction d generalizing n off with
  | zero => simp [pointers] at mem
  | succ d ih =>
    rw [Nat.pow_succ] at fit
    rw [pointers] at mem
    split at mem
    · contradiction
    rcases List.mem_append.mp mem with l|r
    · have := ih (by omega) l;omega
    rcases List.mem_cons.mp r with e|r
    · rw [e]
      simp only [links,root]
      split <;> split <;> omega
    have := ih (by omega) r;omega

#print axioms wired
#print axioms built
#print axioms targets
#print axioms outside
end WordRAM.Native.Consult.Array
