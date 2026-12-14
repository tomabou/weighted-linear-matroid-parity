import ParityCopies
import PortForcedMatch

/-! A projected edge of an enlarged support matching cannot jump
between distinct old matched pairs.  We use multiplicity-preserving
balance on each fibre, *not* injectivity of the source of gate copies. -/
namespace PortChart.Copies
open Lean.Grind ParityNonzero ParityCopies ParityAcyclic
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M : Nat→Nat→F} {R C T : List Nat}
  {m f g : Nat→Nat} {i j k x y : Nat}

theorem paired (nd : (R++C).Nodup) (h : Pair M R C m) : C.Perm (R.map m) := by
  obtain ⟨nr,nc,_⟩:=List.nodup_append.mp nd
  have inj : (R.map m).Nodup := PortForcedMatch.nodup_image nr (fun x hx y hy e=>
    ((h.row x hx).2.1.symm.trans (congrArg m e)).trans (h.row y hy).2.1)
  have left : R.map m ⊆ C := by
    intro a ha
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp ha
    exact (h.row r hr).1
  have right : C ⊆ R.map m := by
    intro a ha
    exact List.mem_map.mpr ⟨_,(h.col a ha).1,(h.col a ha).2⟩
  exact full inj left (FiveScanCost.capacity nc right)

def bits (L : List Nat) (P : Nat→Bool) := (L.map (fun i=>if P i then 1 else 0 : Nat→Nat)).sum

theorem subBits {P Q : Nat→Bool} (le : ∀i∈R,P i=true → Q i=true) :
    bits R P≤bits R Q := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons i r ih =>
    have h := ih (fun j m=>le j (List.mem_cons_of_mem i m))
    have e := le i List.mem_cons_self
    unfold bits at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    cases a : P i <;> cases b : Q i <;> simp [a,b] at e ⊢ <;> omega

theorem equalSum {X Y : List Nat} (p : X.Perm Y) : X.sum=Y.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem saturated {P Q : Nat→Bool} (le : ∀i∈R,P i=true → Q i=true)
    (perm : (R.map P).Perm (R.map Q)) (m : i∈R) (yes : Q i=true) : P i=true := by
  have eq := equalSum (perm.map (fun b=>if b then 1 else 0 : Bool→Nat))
  rw [List.map_map,List.map_map] at eq
  have old : bits R P=bits R Q := eq
  have a : ∀ S, bits R S=(if S i then 1 else 0)+bits (R.erase i) S := by
    intro S
    unfold bits
    rw [equalSum ((List.perm_cons_erase m).map _),List.map_cons,List.sum_cons]
  rw [a,a Q,yes] at old
  have sub := subBits (P:=P) (Q:=Q) (R:=R.erase i)
    (fun j mj=>le j (List.mem_of_mem_erase mj))
  cases e : P i
  · simp [e] at old
    omega
  rfl

theorem lock (nd : (R++C).Nodup) (h : Pair M R C f)
    (P Q : Nat→Bool) (bal : (R.map P).Perm (C.map Q))
    (le : ∀i∈R,P i=true → Q (f i)=true) (m : i∈R) :
    P i=true ↔ Q (f i)=true := by
  have e := bal.trans ((paired nd h).map Q)
  rw [List.map_map] at e
  exact ⟨le _ m,saturated le e m⟩

theorem swapOne {P U Q V : Nat→Bool} (nr : R.Nodup) (nt : T.Nodup)
    (xR : x∈R) (jT : j∈T)
    (a : ∀y∈R,y≠x → P y=Q y) (b : ∀k∈T,k≠j → U k=V k)
    (e : P x=V j) (l : U j=Q x) :
    (R.map P++T.map U).Perm (R.map Q++T.map V) := by
  refine (((List.perm_cons_erase xR).map P).append ((List.perm_cons_erase jT).map U)).trans ?_
  refine List.Perm.trans ?_ (((List.perm_cons_erase xR).map Q).append
    ((List.perm_cons_erase jT).map V)).symm
  simp only [List.map_cons,List.cons_append]
  have aa : (R.erase x).map P=(R.erase x).map Q := List.map_congr_left (fun y hy=>
    a y (List.mem_of_mem_erase hy) (nr.mem_erase_iff.mp hy).1)
  have bb : (T.erase j).map U=(T.erase j).map V := List.map_congr_left (fun k hk=>
    b k (List.mem_of_mem_erase hk) (nt.mem_erase_iff.mp hk).1)
  rw [aa,bb,e,l]
  exact (List.perm_middle.cons _).trans
    ((List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons _))

variable (c : ParityCopies.Copies M R C T m)

def rows := R++T.map c.row

structure Labelled (c : ParityCopies.Copies M R C T m) (back : Nat→Nat) : Prop where
  nd : (rows c++(C++T)).Nodup
  left : ∀j∈T,back (c.row j)=j

theorem labelled (d : (rows c++(C++T)).Nodup) : ∃ b,Labelled c b := by
  have nd : (T.map c.row).Nodup := (List.nodup_append.mp (List.nodup_append.mp d).1).2.1
  let b : Nat→Nat := fun x=>(T.find? (fun j=>decide (c.row j=x))).getD 0
  refine ⟨b,d,?_⟩
  intro j hj
  have mem : c.row j∈T.map c.row := List.mem_map.mpr ⟨_,hj,rfl⟩
  unfold b
  cases e : T.find? (fun k=>decide (c.row k=c.row j)) with
  | none =>
    have h := List.find?_eq_none.mp e j hj
    simp at h
  | some k =>
    have hit := List.find?_some e
    change decide (c.row k=c.row j)=true at hit
    exact ParityAcyclic.inj nd (List.mem_of_find?_eq_some e) hj (_root_.of_decide_eq_true hit)

def srcR (back : Nat→Nat) (i : Nat) := if i∈R then i else c.src (back i)
def srcC (j : Nat) := if j∈T then c.src j else m j

#print axioms paired
#print axioms subBits
#print axioms saturated
#print axioms lock
#print axioms swapOne
#print axioms labelled
end PortChart.Copies
