import WordGaugeScatter
/-! A concrete linear payload for the header, activation bitmap and
read-order directory. No pair lookups or matrix contents are encoded. -/
namespace WordRAM.Native.Pane
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p : Nat} {s : Frontline F P} {name : Nat→Nat} {X Y : Tape F}
  {S : FiveStore.Store F}

namespace Scatter
open StencilCode
variable {xs : List Nat} {f : Nat→Nat}
def clear (D N : Nat) : Nat→Jobs
  | 0=>[]
  | k+1=>clear D N k ++ [(address D N k+2,N+1)]
def packet (D N j : Nat) (r : Row) : Jobs :=
  let h:=address D N r.slot
  [(order D N j,h),(key D N r.logical,h),(h+2,r.slot),(h+1,r.side),(h,r.block)]
def queue (D N : Nat) : Nat→List Row→Jobs
  | _,[]=>[]
  | j,r::rs=>queue D N (j+1) rs ++ packet D N j r

def payload (s : Frontline F P) (name : Nat→Nat) (D N : Nat) :=
  clear D N N ++ queue D N 0 (s.desk.shelf.axes.map (records s name))
theorem clears (f : Nat→Nat) (k : Nat) :
    runIx f (clear D N k)=wipe D N f k := by
  induction k with
  | zero=>rfl
  | succ k ih =>
    rw [clear,join,ih]
    rfl

theorem rows (f : Nat→Nat) (rs : List Row) :
    runIx f (queue D N j rs)=write D N f j rs := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih =>
    rw [queue,join,ih]
    rfl

theorem exactWords (s : Frontline F P) (name : Nat→Nat) (D N : Nat) (X : Tape F) :
    runIx X.ix (payload s name D N)=(draw D N s name X).ix := by
  rw [payload,join,clears,rows];rfl

theorem lengths (s : Frontline F P) (name : Nat→Nat) (D N : Nat) :
    (payload s name D N).length=N+5*s.desk.shelf.axes.length := by
  have a (k : Nat) : (clear D N k).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [clear,List.length_append,ih];rfl
  have e (j : Nat) (rs : List Row) : (queue D N j rs).length=5*rs.length := by
    induction rs generalizing j with
    | nil=>rfl
    | cons r rs ih =>
      rw [queue,List.length_append,ih,List.length_cons]
      have eq : (packet D N j r).length=5:=rfl
      omega
  rw [payload,List.length_append,a,e,List.length_map]

theorem clean (l : k≤N) : Solid (D+11*N) (D+16*N) (clear D N k) := by
  induction k with
  | zero=>exact fun _ h=>nomatch h
  | succ k ih =>
    intro q mq
    rw [clear,List.mem_append,List.mem_singleton] at mq
    rcases mq with m|rfl
    · exact ih (by omega) q m
    unfold address;simp only;omega

theorem placed (fit : fits name N xs) (len : j+xs.length≤N) :
    Solid (D+11*N) (D+16*N) (queue D N j (xs.map (records s name))) := by
  induction xs generalizing j with
  | nil=>exact fun _ h=>nomatch h
  | cons i xs ih=>
    intro q mq
    rw [List.map_cons,queue,List.mem_append] at mq
    rw [List.length_cons] at len
    rcases mq with m|m
    · exact ih (fun i h=>fit i (List.mem_cons_of_mem _ h)) (j:=j+1) (by omega) q m
    have e:=fit _ (List.mem_cons_self ..)
    simp only [packet,records,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> simp only [address,key,order] <;> omega

theorem emits (model : WordField.Indexed s name t) (fit : t≤N)
    (bound : ∀i∈s.desk.shelf.axes,i<N) (len : s.desk.shelf.axes.length≤N)
    (lo : 42≤D+11*N) (hi : D+16*N≤n) (cap : Small b n)
    (afterPane : D+16*N≤X.ix 10)
    (src : Ink X (X.ix 10) (payload s name D N))
    (stop : X.ix 11=X.ix 10+2*(N+5*s.desk.shelf.axes.length)) :
    ∃Y,Runs paint X Y (7*(N+5*s.desk.shelf.axes.length)+1) ∧ Y.mem=X.mem ∧
      (∀i,reserved i → (i<D+11*N ∨ D+16*N≤i) → Y.ix i=X.ix i) ∧ Directory b n D N Y s name := by
  have data:=direct (X:=X) model fit bound len lo hi cap
  have valid : Solid (D+11*N) (D+16*N) (payload s name D N) := by
    intro q mq
    rcases List.mem_append.mp mq with mc|mp
    · exact clean (Nat.le_refl _) q mc
    exact placed (s:=s) (name:=name) (j:=0) (xs:=s.desk.shelf.axes)
      (fun i m=>⟨bound i m,Nat.lt_of_lt_of_le (model.lt _ m) fit⟩) (by omega) q mp
  obtain ⟨Y,e,m,save⟩:=paintRun (by omega) afterPane (by omega) valid src (by rw [lengths,stop])
  rw [lengths] at e
  rw [exactWords] at save
  have q:=data.1
  have high (i : Nat) (hi : 42≤i) : Y.ix i=(draw D N s name X).ix i :=
    save i (by unfold reserved;omega)
  refine ⟨Y,e,m,fun i v off=>(save i v).trans (data.2 _ off),lo,hi,cap,?_,?_,?_,?_⟩
  · intro i mi
    have h:=q.hdr i mi
    have base : 42≤address D N (name i):=by unfold address;omega
    exact ⟨h.base,h.endAt,h.cap,(high _ base).trans h.block,by rw [high _ (by omega)];exact h.row,
      (high _ (by omega)).trans h.label,h.limit⟩
  · intro z l off
    exact (high _ (by unfold address;omega)).trans (q.absent z l off)
  · intro i mi
    exact (high _ (by unfold key;omega)).trans (q.ptr i mi)
  intro j i mj
  exact (high _ (by unfold order;omega)).trans (q.list j i mj)

#print axioms emits
end Scatter
end WordRAM.Native.Pane
