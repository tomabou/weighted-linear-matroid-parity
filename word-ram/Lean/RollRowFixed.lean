import RollRowFull
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An unconditional input image (no representation premise), plus the
fixed-program quantifiers for the ordinary compact row-major ABI. A
legal matrix value function may be arbitrary outside its logical grid.
-/
namespace RollRowFixed
open Lean.Grind TensorBlocks TensorAVZ RollKernel RollRowFull RollCode ParityCode

variable {F : Type} {sh : Shape} {q e D : Nat}

def flat (start m u l : Nat) (v : Data F) (old : Nat → F) (i : Nat) :=
  let s := start + m*u
  if i<start then old i
  else if i<s then v (false,(i-start)/u,(i-start)%u)
  else if i<s+u*l then v (true,(i-s)/l,(i-s)%l)
  else old i

def frame (N m u l start : Nat) (v : Data F) (x : Tape F) : Tape F :=
  ⟨fun i => if i=0 then start else if i=1 then N else if i=2 then start+m*u+u*l
    else if i=3 then start+m*u else if i=4 then m else if i=5 then u
    else if i=6 then l else x.ix i,flat start m u l v x.mem⟩

theorem unpair {i j u : Nat} (hj : j<u) : ((i*u+j)/u,(i*u+j)%u) = (i,j) := by
  have pos : 0<u := by omega
  rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj,Nat.add_zero]

theorem ready (t : Table) (N m u l : Nat) (v : Data F) (x : Tape F) {start : Nat}
    (ok : RollRoute.reserve t≤start) :
    RollRowSetup.Entry t N m u l v (frame N m u l start v x) := by
  have low := RollRowRoute.floor t
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,Nat.le_refl _,?_,?_⟩
  · change _≤start+m*u+u*l;omega
  · exact Nat.le_trans low ok
  · change 2≤start+m*u;omega
  · change start+m*u≤start+m*u+u*l;omega
  · intro i hi j hj
    have slot := RollLayer.address hi hj
    change flat start m u l v x.mem (start+i*u+j)=_
    rw [flat,if_neg (by omega),if_pos (by omega)]
    rw [Nat.add_assoc start,Nat.add_sub_cancel_left,unpair hj]
  intro i hi j hj
  have slot := RollLayer.address hi hj
  change flat start m u l v x.mem (start+m*u+i*l+j)=_
  rw [flat,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  rw [Nat.add_assoc (start+m*u),Nat.add_sub_cancel_left,unpair hj]

theorem local_data (N m u l start : Nat) (x : Tape F) {v w : Data F}
    (same : ∀ z, TensorKernel.domain m u l z → v z=w z) :
    frame N m u l start v x = frame N m u l start w x := by
  have eq : flat start m u l v x.mem = flat start m u l w x.mem := by
    funext i
    simp only [flat]
    split
    · rfl
    split
    · next lt =>
        have lim : i-start<u*m := by rw [Nat.mul_comm];omega
        apply same
        exact grid_mem.mpr ⟨Nat.div_lt_of_lt_mul lim,Nat.mod_lt _ (by
          apply Nat.lt_of_not_ge;intro bad;have h : u=0 := by omega
          rw [h,Nat.zero_mul] at lim;omega)⟩
    split
    · next lt =>
        have lim : i-(start+m*u)<l*u := by rw [Nat.mul_comm l];omega
        apply same
        exact grid_mem.mpr ⟨Nat.div_lt_of_lt_mul lim,Nat.mod_lt _ (by
          apply Nat.lt_of_not_ge;intro bad;have h : l=0 := by omega
          rw [h,Nat.zero_mul] at lim;omega)⟩
    rfl
  unfold frame
  rw [eq]

/-- One actual fixed instruction list for every size and characteristic.
The table, cost constant and entire body are fixed before n. The output
pointer, actual leading dimension, memory liveness and logical product
are specified in RollRowFull.Output. -/
def Uniform (sh : Shape) (q e D : Nat) : Prop :=
  ∃ (a : Recipe sh q e) (C : Nat), 0<C ∧
    ∀ origin : Nat, ∃ body : Program,
      ∀ n m u l : Nat, 0<n → m≤D*n → u≤middle sh (D*n) → l≤D*n →
      ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
        (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P)
        (front back : Program) (x : Tape F) (start : Nat) (v : Data F),
        front.length = origin → RollRoute.reserve a.tab ≤ start →
        let w := frame (D*n) m u l start v x
        ∃ y j, ParityRectRun.Segment (code (front ++ body ++ back) sc input)
          (pack ctrl w origin) (pack ctrl y (origin+body.length)) j ∧
          j^q ≤ C^q*n^e ∧ Output a (D*n) m u l v w y

theorem byRecipe (a : Recipe sh q e) (hd : 0<D) : Uniform sh q e D := by
  have pos : 0<coeff a D :=
    Nat.mul_pos (by unfold factor;omega) (Nat.pow_pos (Nat.mul_pos hd (by have := a.tab.wide;omega)))
  refine ⟨a,coeff a D,pos,fun origin => ⟨program a origin,?_⟩⟩
  intro n m u l hn hm hu hl F P _ _ _ _ _ sc input ctrl front back x start v hfront lo
  subst origin
  obtain ⟨y,j,seg,le,out⟩ := segment a (Nat.mul_pos hd hn) hm hu hl sc input ctrl front back
    (ready a.tab (D*n) m u l v x lo)
  exact ⟨y,j,by simpa only [program,RollCode.length] using seg,
    Nat.le_trans (Nat.pow_le_pow_left le _) (RollRowFull.rate a hd hn),out⟩

#print axioms unpair
#print axioms ready
#print axioms local_data
#print axioms byRecipe
end RollRowFixed
