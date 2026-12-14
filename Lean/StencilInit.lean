import StencilFresh
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Complete startup after construction of the dense chart. All runtime
state following the chart is built by code: minimal width, allocation,
empty factors, selector banks, every stride link and every label handle.
The caller may reserve the index gap after the 9N descriptor words and
before A. Field inputs [2,A) and the chart itself are not changed here.
-/
namespace StencilInit
open Lean.Grind StencilCode StencilStartup StencilPort StencilRankLayout
  StencilIndexState StencilIndexLive
open RollCode (Tape pack)
open TensorBlocks (Table)
open FiveStore (Mat initial)
open FiveBound (width width_le width_pos)
variable {F P : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {n A : Nat} {t : Table} {M : Mat F}

structure Output (t : Table) (n A : Nat) (M : Mat F) (x y : Tape F) : Prop where
  live : Live t (initial M) (64*n) (width n) y
  indexed : Indexed t (64*n) (width n) (directory t n) y
  ptr : directory t n=y.ix (header t+5)+64*n
  base : y.ix (header t+1)=A
  free : ∀ k, directory t n+64*n*9≤k → k<A → y.ix k=x.ix k
  mem : ∀ i, 2≤i → i<A+64*n*(64*n) → y.mem i=x.mem i

theorem charged (hn : 0<n) :
    44*n+(8*(64*n)+8)+(StencilRefresh.cost (64*n) (width n)+1)+256*(64*n)^2≤fee n := by
  have pos : 0<64*n := by omega
  have wide : width n≤64*n := by have := width_le hn;omega
  have h := StencilRefresh.charged pos wide
  have grow : 64*n≤(64*n)^2 := Nat.le_self_pow (by decide) _
  unfold fee;omega

theorem run (c : Chart t n A M x) :
    ∃ y, Runs (cmd t) x y (fee n) ∧ Output t n A M x y := by
  obtain ⟨z,e,g,m,h⟩ := StencilSeed.enter c
  obtain ⟨u,f,v⟩ := StencilFresh.run (width_pos c.positive)
    (by have := width_le c.positive;omega : width n≤64*n) g
  obtain ⟨y,k,live,r⟩ := StencilInstall.run v.live v.space
  have base := v.base
  have d := v.space.ptr
  refine ⟨y,((e.seq f).seq k).mono (charged c.positive),live,r.indexed,
    by rw [r.kept.fixed _ (by unfold keptAt;omega)];exact d,
    by rw [r.kept.fixed _ (by unfold keptAt;omega),base],?_,?_⟩
  · intro i l a
    unfold directory at l
    rw [r.free _ (by unfold StencilFresh.D;omega) (by omega),
      v.high _ (by unfold StencilFresh.D;omega),h _ (by omega)]
  intro i lo hi
  rw [r.mem,v.mem i lo hi,m]

variable [IntModule P] [LE P] [DecidableLE P]
theorem segment (c : Chart t n A M x)
    (sc : ParityCode.Scalars P) (u : ParityCode.Input F P) (ctrl : ParityCode.Ctrl F P)
    (front back : ParityCode.Program) :
    ∃ y j, ParityRectRun.Segment
      (ParityCode.code (front++emit (cmd t) front.length++back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (cmd t))) j ∧
      j≤fee n ∧ Output t n A M x y := by
  obtain ⟨y,e,h⟩ := run c
  obtain ⟨j,g,l⟩ := bounded sc u e ctrl front back
  exact ⟨y,j,g,l,h⟩

#print axioms charged
#print axioms run
#print axioms segment
end StencilInit
