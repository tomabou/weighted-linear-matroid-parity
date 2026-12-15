import WordRollContact
namespace WordRoll.Buckets
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordTree (Masks Ordered)
variable {S : Masks} {support : List Nat} {r l t : Nat} {tip : Nat→Nat}

/-- Zero names no chamber. Positive values are one plus a compact chamber address. -/
def owner (S : Masks) (axis : Nat) : Nat→Nat
  | 0 => 0
  | j+1 => if S j axis then j+1 else owner S axis j

def bucket (S : Masks) (n : Nat) (support : List Nat) (k : Nat) :=
  support.filter (fun l=>decide (owner S (2*l) n=k+1))

theorem limit (S : Masks) (i n : Nat) : owner S i n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ j ih => unfold owner;split <;>omega

theorem hit (eq : owner S i n=k+1) : k<n ∧ S k i=true := by
  induction n with
  | zero=>rw [owner] at eq;omega
  | succ n ih =>
    rw [owner] at eq
    split at eq
    next on => obtain rfl:=Nat.succ.inj eq;exact ⟨Nat.lt_succ_self _,on⟩
    next => exact ⟨Nat.lt_succ_of_lt (ih eq).1,(ih eq).2⟩

theorem closed (S : Masks) (k : Nat) (support : List Nat) :
    bucket S (k+1) support k=support.filter fun l=>S k (2*l) := by
  apply List.filter_congr
  intro j _
  have := limit S (2*j) k
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,owner]
  cases e:S k (2*j) <;>simp [show owner S (2*j) k≠k+1 by omega]

theorem lift (ord : Ordered S (List.range n)) (inside : ∀k<n,S k (tip k)=true)
    (lt : k<n) (yes : S k i=true) : owner S i k=owner S (tip k) k := by
  have agree (j : Nat) (hj : j<k) : S j i=S j (tip k) := by
    have a:=List.pairwise_iff_getElem.mp ord j k (by simp;omega) (by simp;omega) hj
    rw [List.getElem_range,List.getElem_range] at a
    exact a _ _ yes (inside _ lt)
  suffices ∀t≤k,owner S i t=owner S (tip k) t from this k (Nat.le_refl _)
  intro t;induction t with
  | zero=>intros;rfl
  | succ t ih=>intro h;rw [owner,owner,agree t h,ih (by omega)]

theorem route (ord : Ordered S (List.range n)) (inside : ∀k<n,S k (tip k)=true)
    (lt : k<n) (mj : j<k) (support : List Nat) :
    (bucket S (k+1) support j ++
      (if owner S (tip k) k=j+1 then bucket S (k+1) support k else [])).Perm
        (bucket S k support j) := by
  rw [closed]
  have e : bucket S (k+1) support j =
      (bucket S k support j).filter fun l=> ! S k (2*l) := by
    unfold bucket;rw [List.filter_filter]
    apply List.filter_congr;intro l _
    rw [owner]
    cases p:S k (2*l) <;>simp [show k≠j by omega]
  have f : (if owner S (tip k) k=j+1 then support.filter (fun l=>S k (2*l)) else [])=
      (bucket S k support j).filter fun l=> S k (2*l) := by
    unfold bucket;rw [List.filter_filter]
    split
    next eq =>
      apply List.filter_congr;intro l _
      cases p:S k (2*l) with
      | false=>rfl
      | true=>rw [lift ord inside lt p,eq];simp
    next ne =>
      symm;apply List.filter_eq_nil_iff.mpr
      intro l _
      rw [Bool.and_eq_true,decide_eq_true_eq]
      exact fun h=>ne ((lift ord inside lt h.1).symm.trans h.2)
  rw [e,f]
  exact (List.perm_append_comm).trans (List.filter_append_perm _ _)

def load (H : Harvest F P) (_u : Input F P) (t : Nat) :=
  (List.range t).filter fun l=>turns H (2*l)

theorem issue (S : Masks) (H : Harvest F P) (u : Input F P) (n l k : Nat) :
    bucket S n (load H u (l+1)) k = bucket S n (load H u l) k ++
      (if turns H (2*l) && decide (owner S (2*l) n=k+1) then [l] else []) := by
  unfold bucket load;rw [List.range_succ,List.filter_append,List.filter_append]
  cases h:turns H (2*l) <;>simp [h,List.filter_cons]

def line (H : Harvest F P) (u : Input F P) (n t k : Nat) := bucket (accounts H u).sets n (load H u t) k

theorem sample (a : H.Restart sc u routes) (k : Nat) :
    line H u (k+1) (grand u) k=bits H u k := by
  rw [line,closed,←projectionActual a,start,projection]
  rfl

theorem covered (a : H.Restart sc u routes) (t₀ : t≤grand u) :
    (line H u n t k).Nodup ∧ line H u n t k ⊆ bits H u k := by
  refine ⟨List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range),?_⟩
  rw [←projectionActual a,start,projection]
  intro l hl
  obtain ⟨p,q⟩ := List.mem_filter.mp hl
  obtain ⟨mi,hit₀⟩ := List.mem_filter.mp p
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp mi) t₀),hit₀⟩,(hit (of_decide_eq_true q)).2⟩

theorem step (re : Reach T sc u (after c)) (lt : k<(after c).book.cs.length)
    (mj : j<k) :
    let Y:=(contactAt c).x.harvest
    let addr:=owner (after c).book.sets (Reopen.tip (after c).book k) k
    (line Y u (k+1) (grand u) j ++
      (if addr=j+1 then line Y u (k+1) (grand u) k else [])).Perm
      (line Y u k (grand u) j) := by
  have st:=re.authorized.1.state.mounted
  have doc : Docket (after c).book := Slice.docket st.st st.stock.cab
  have ord := WordTree.ordered doc.shape
  have order := (renew c).1
  rw [order] at ord
  exact route ord (tip:=Reopen.tip (after c).book) (fun i hi=>
    (doc.both (show i∈(after c).book.cs by rw [order,List.mem_range];exact hi)).1) lt mj _

#print axioms step
end WordRoll.Buckets
