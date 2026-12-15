import PortChartContactRestart
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Local physical names are a finite bijection, not a global change
of history. A swap at each live name compresses an ordered list of old
IDs to an interval. Every ID has a deterministic decoder. -/
namespace PortChart.Exit.Compact

structure Alias where
  put : Nat → Nat
  get : Nat → Nat
  decode : ∀ i, get (put i)=i
  encode : ∀ i, put (get i)=i

namespace Alias
variable {i j n : Nat} {L K : List Nat}

def id : Alias := ⟨fun x=>x,fun x=>x,fun _=>rfl,fun _=>rfl⟩

def flip (a b i : Nat) := if i=a then b else if i=b then a else i

theorem twice (a b i : Nat) : flip a b (flip a b i)=i := by unfold flip;grind

def act (a b : Nat) (f : Alias) : Alias where
  put i := flip a b (f.put i)
  get i := f.get (flip a b i)
  decode i := by rw [twice,f.decode]
  encode i := by rw [f.encode,twice]

def compact : Nat → List Nat → Alias
  | _,[] => id
  | n,i::xs =>
    let f := compact (n+1) xs
    act (f.put i) n f

theorem put_eq (f : Alias) : f.put i=f.put j ↔ i=j :=
  ⟨fun e=>(f.decode i).symm.trans ((congrArg f.get e).trans (f.decode j)),congrArg _⟩

theorem get_eq (f : Alias) : f.get i=f.get j ↔ i=j :=
  ⟨fun e=>(f.encode i).symm.trans ((congrArg f.put e).trans (f.encode j)),congrArg _⟩

theorem mem (f : Alias) : f.put i∈L.map f.put ↔ i∈L := by
  rw [List.mem_map];simp [f.put_eq]

theorem inverse (f : Alias) : j∈L.map f.put ↔ f.get j∈L := by
  simpa only [f.encode] using (f.mem (i:=f.get j) (L:=L))

theorem back (f : Alias) (L : List Nat) : (L.map f.put).map f.get=L := by
  rw [List.map_map]
  simp [Function.comp_def,f.decode]

theorem nodup (f : Alias) : (L.map f.put).Nodup ↔ L.Nodup := by
  induction L with
  | nil => exact iff_of_true (by simp) (by simp)
  | cons _ _ ih => rw [List.map_cons,List.nodup_cons,List.nodup_cons,ih,f.mem]

theorem ordered (n : Nat) (nd : L.Nodup) :
    L.map (compact n L).put=List.range' n L.length := by
  induction L generalizing n with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨away,sub⟩:=List.nodup_cons.mp nd
    let f:=compact (n+1) L
    have eq : L.map f.put=List.range' (n+1) L.length := ih (n+1) sub
    have same : L.map (compact n (i::L)).put=L.map f.put := by
      apply List.map_inj_left.mpr
      intro j m
      have ne : f.put j≠f.put i := fun e=>away ((f.put_eq.mp e) ▸ m)
      have gj : f.put j∈L.map f.put := f.mem.mpr m
      rw [eq,List.mem_range'] at gj
      obtain ⟨a,_,e⟩:=gj
      have lo : f.put j≠n := by rw [e,Nat.one_mul];omega
      change flip (f.put i) n (f.put j)=f.put j
      simp [flip,ne,lo]
    rw [List.map_cons,same,eq,List.length_cons,List.range'_succ]
    change flip (f.put i) n (f.put i)::_=_
    simp [flip]

theorem first (nd : L.Nodup) : L.map (compact 0 L).put=List.range L.length := by
  rw [ordered 0 nd,List.range_eq_range']

theorem short (nd : L.Nodup) : (compact 0 L).put i<L.length ↔ i∈L := by
  rw [←List.mem_range,←first nd,mem]

theorem rank (nd : L.Nodup) (m : i∈L) :
    (compact n L).put i=n+L.idxOf i := by
  generalize eq : compact n L=f
  have h : L.map f.put=List.range' n L.length := by rw [←eq]; exact ordered n nd
  clear eq
  induction L generalizing n with
  | nil => simp at m
  | cons j L ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at h
    by_cases a : i=j
    · subst j;simpa using h.1
    have b := ih (List.nodup_cons.mp nd).2 ((List.mem_cons.mp m).resolve_left a) h.2
    simp only [List.idxOf_cons,cond_eq_ite,beq_iff_eq,if_neg (Ne.symm a)]
    omega

end Alias

#print axioms Alias.rank
#print axioms Alias.ordered
end PortChart.Exit.Compact
