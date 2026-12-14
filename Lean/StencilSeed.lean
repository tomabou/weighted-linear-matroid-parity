import StencilStartup
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Set the physical header and the two ownership-bank pointers, with
room for all three N-word arrays: raw handles, left owners, right owners.
The 9N-word node directory starts immediately afterwards. -/
namespace StencilSeed
open Lean.Grind StencilCode StencilStartup StencilPort ParityMachine
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Mat)
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {d n w N A : Nat} {t : Table} {M : Mat F}

structure SetUp (d N w : Nat) (x y : Tape F) : Prop where
  head : StencilOwners.Header y d N (d+8+N) (d+8+N+N)
  width : y.ix (d+7)=w
  base : y.ix 9=x.ix 9
  limit : y.ix 21=x.ix 21
  mem : y.mem=x.mem
  high : ∀ i, d+8≤i → y.ix i=x.ix i

theorem run (lo : 22≤d) (physical : x.ix 0=N) (logical : x.ix 1=w) :
    ∃ y, Runs (seed d) x y (8*N+8) ∧ SetUp d N w x y := by
  let z := after x (placements d)
  have fix (i : Nat) (h : i≠d ∧ i≠d+7 ∧ i≠d+4) : z.ix i=x.ix i := by
    simp [z,placements,after,act,setI,put,h.1,h.2.1,h.2.2]
  have dim : z.ix d=N := by
    simp only [z,placements,after,act,setI,put,if_true];grind
  have wd : z.ix (d+7)=w := by
    simp only [z,placements,after,act,setI,put,if_true];grind
  have atZero : z.ix 0=N := (fix 0 (by omega)).trans physical
  obtain ⟨a,f,r⟩ := StencilBump.run (show d+4≠7 by omega) (by decide : 0≠7) (by omega) atZero
  have left : a.ix (d+4)=d+8+N := by rw [r.value];simp [z,placements,after,act,setI,put]
  let b := act a (.mov (d+5) (d+4))
  have stable (i : Nat) (h : i≠d+5) : b.ix i=a.ix i := by simp [b,act,setI,put,h]
  have atZero2 : b.ix 0=N := (stable 0 (by omega)).trans ((r.fixed _ (by omega) (by omega)).trans atZero)
  obtain ⟨y,g,s⟩ := StencilBump.run (show d+5≠7 by omega) (by decide : 0≠7) (by omega) atZero2
  have kept (i : Nat) (h : i≠7 ∧ i≠d+4 ∧ i≠d+5) : y.ix i=z.ix i :=
    (s.fixed _ h.1 h.2.2).trans ((stable _ h.2.2).trans (r.fixed _ h.1 h.2.1))
  have same (i : Nat) (h : i≠7 ∧ (i<d ∨ d+8≤i)) : y.ix i=x.ix i :=
    (kept _ (by omega)).trans (fix i (by omega))
  refine ⟨y,((((straight x (placements d)).seq f).seq (Runs.atom a (.mov (d+5) (d+4)))).seq g).mono ?_,
    ⟨lo,by omega,Nat.le_refl _,(kept _ (by omega)).trans dim,?_,?_⟩,
    (kept _ (by omega)).trans wd,same _ (by omega),same _ (by omega),s.mem.trans r.mem,
    fun _ hi => same _ (by omega)⟩
  · simp [placements,StencilBump.fee];omega
  · rw [s.fixed _ (by omega) (by omega),stable _ (by omega),left]
  rw [s.value]
  simp [b,act,setI,put,left]

structure Placed (t : Table) (N w A : Nat) (M : Mat F) (x : Tape F) : Prop where
  head : StencilOwners.Header x (header t) N (header t+8+N) (header t+8+N+N)
  width : x.ix (header t+7)=w
  base : x.ix 9=A
  limit : x.ix 21=A+N*N
  reserve : RollRoute.reserve t≤A
  room : header t+8+12*N≤A
  data : ∀ i, i<N → ∀ j, j<N → x.mem (A+i*N+j)=M i j

theorem enter (c : Chart t n A M x) :
    ∃ y, Runs (StencilWidth.cmd ;;ₜ seed (header t)) x y (44*n+(8*(64*n)+8)) ∧
      Placed t (64*n) (FiveBound.width n) A M y ∧ y.mem=x.mem ∧
      ∀ i, header t+8≤i → y.ix i=x.ix i := by
  have lo := (headroom t).1
  obtain ⟨z,e,w,mem,keep⟩ := StencilWidth.run c.positive c.logical
  obtain ⟨y,g,r⟩ := run lo ((keep _ (by unfold StencilWidth.outside;decide)).trans c.physical) w
  have eq := r.mem.trans mem
  refine ⟨y,e.seq g,⟨r.head,r.width,?_,?_,c.reserve,c.room,by rw [eq];exact c.data⟩,
    eq,fun i hi => (r.high _ hi).trans (keep i (by unfold StencilWidth.outside;omega))⟩
  · rw [r.base,keep _ (by unfold StencilWidth.outside;decide),c.base]
  rw [r.limit,keep _ (by unfold StencilWidth.outside;decide),c.limit]

#print axioms run
#print axioms enter
end StencilSeed
