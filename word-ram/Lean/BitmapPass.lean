import BitmapPulse
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One side of the two-bitmap compactor. The output cursor never
overtakes the unread part of the input, even if it starts equal. -/
namespace BitmapPass
open Lean.Grind StencilCode BitmapPulse PortBitmap
open RollCode (Tape)
open PeelArray (Block)

variable {F : Type} [Field F] [DecidableEq F] {x : Tape F} {p q i n : Nat} {R : List Nat}

def slice (R : List Nat) (i n : Nat) :=
  (List.range' i n).filter (fun j => decide (j∈R))

theorem cons (R : List Nat) (i n : Nat) :
    slice R i (n+1)=if i∈R then i::slice R (i+1) n else slice R (i+1) n := by
  simp [slice,List.range'_succ,List.filter_cons]

theorem size (R : List Nat) (i n : Nat) :
    (slice R i (n+1)).length=bit R i+(slice R (i+1) n).length := by
  rw [cons];unfold bit;split <;> simp [Nat.add_comm]

theorem cap (N : Nat) (R : List Nat) : (order N R).length≤N := by
  unfold order
  simpa using List.length_filter_le (fun i => decide (i∈R)) (List.range N)

def loop := Cmd.loop 16 1 step
def lane := .atom (.set 16 0) ;;ₜ .atom (.set 17 0) ;;ₜ loop

structure Output (x y : Tape F) (p q n : Nat) (L : List Nat) : Prop where
  read : y.ix 10=p+n
  write : y.ix 26=q+L.length
  fixed : ∀ k, kept k → k<q ∨ q+L.length≤k → y.ix k=x.ix k
  mem : y.mem=x.mem
  block : Block y.ix q L

set_option maxHeartbeats 900000 in
theorem go (low : 27≤q) (behind : q≤p) (read : x.ix 10=p) (write : x.ix 26=q)
    (start : x.ix 16=i) (stop : x.ix 1=i+n) (zero : x.ix 17=0)
    (mark : ∀ j, j<n → (x.ix (p+j)≠0 ↔ i+j∈R)) :
    ∃ y, Runs loop x y (n*11+1) ∧ Output x y p q n (slice R i n) := by
  induction n generalizing x p q i with
  | zero => exact ⟨x,⟨_,.stop (by omega),by decide⟩,read,write,fun _ _ _ => rfl,rfl,trivial⟩
  | succ n ih =>
    have small := BitmapPulse.small R i
    obtain ⟨z,⟨j,g,l⟩,m⟩ := BitmapPulse.run low read write start zero
      (mark 0 (by omega))
    have flag : ∀ k, k<n → (z.ix (p+1+k)≠0 ↔ i+1+k∈R) := by
      intro k hk
      rw [m.fixed _ (high (by omega)) (.inr (by omega)),
        show p+1+k=p+(k+1) by omega,show i+1+k=i+(k+1) by omega]
      exact mark _ (by omega)
    obtain ⟨y,⟨v,t,f⟩,o⟩ := ih (x:=z) (p:=p+1) (q:=q+bit R i) (i:=i+1)
      (by omega) (by omega) m.read m.write m.index
      (by rw [m.fixed _ (by unfold kept;decide) (.inl (by omega))];omega) m.zero flag
    refine ⟨y,⟨_,.again (by omega) g t,by omega⟩,
      by rw [o.read];omega,by rw [o.write,size];omega,?_,o.mem.trans m.mem,?_⟩
    · intro k hk bound
      rw [size] at bound
      exact (o.fixed _ hk (by omega)).trans (m.fixed _ hk (by omega))
    rw [cons]
    by_cases yes : i∈R
    · have one : bit R i=1 := if_pos yes
      rw [if_pos yes]
      have found := o.block
      rw [one] at found
      exact ⟨(o.fixed _ (high low) (.inl (by omega))).trans (m.value one),found⟩
    have no : bit R i=0 := if_neg yes
    rw [if_neg yes]
    simpa only [no,Nat.add_zero] using o.block

theorem run (low : 27≤q) (behind : q≤p) (read : x.ix 10=p) (write : x.ix 26=q)
    (stop : x.ix 1=n) (mark : ∀ j, j<n → (x.ix (p+j)≠0 ↔ j∈R)) :
    ∃ y, Runs lane x y (n*11+3) ∧ Output x y p q n (order n R) := by
  let a := act x (.set 16 0)
  let b := act a (.set 17 0)
  have f (k : Nat) (h : kept k) : b.ix k=x.ix k := by
    simp [b,a,act,RollCode.setI,ParityMachine.put,h.2.1,h.2.2.1]
  obtain ⟨y,g,r⟩ := go (x:=b) (i:=0) (R:=R) (n:=n) low behind read write rfl
    (by rw [Nat.zero_add];exact stop) rfl
    (fun j hj => by rw [f _ (high (by omega)),Nat.zero_add];exact mark j hj)
  have ord : order n R=slice R 0 n := by rw [order,List.range_eq_range'];rfl
  rw [ord]
  exact ⟨y,(((Runs.atom x (.set 16 0))).seq ((Runs.atom a (.set 17 0)).seq g)).mono (by omega),
    r.read,r.write,fun _ h b => (r.fixed _ h b).trans (f _ h),r.mem,r.block⟩

#print axioms go
#print axioms run
end BitmapPass
