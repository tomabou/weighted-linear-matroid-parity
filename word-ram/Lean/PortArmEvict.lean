import PortArmRetire
import StencilPivotFetch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A fixed-code WHILE loop retires both sides of every actual donor.
The cursor is stored beyond all descriptor words, so even a reset
between the two edits cannot perturb the next label. -/
namespace PortChart.Exit.Sweeper
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store eval dense width)
open FiveStoreBudget (tick)
open StencilRelink (Buffer Frame)
open StencilShearLoop (Args fee cmd)
open RollCode (Tape)
open TensorBlocks (Table)
open PortOwnership (Owned Rules)
open ForestLine.Executable (Desk Frontline Shelf Book Cutout)
open ForestLine (Touch)
open ParityProjection (perform turn)
variable {F P : Type} {i j r d : Nat} {s z : Frontline F P}
  {a : Desk F P} {store post : Store F} {t : Table} {N b D : Nat} {x : Tape F}
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
namespace Evict
open StencilCode
open StencilPivotFetch (Ready seek prepare consume)
open StencilPivotCursor
open StencilPivotQueue (Queue)
open StencilQuiet (Hold Fixed)
open RollKernel (Recipe)
open RollCode (setI)
open ParityMachine (put)
variable {l w r₁ r₂ : Nat} {ds : List Nat} {mid : Store F} {y : Tape F}
  {sh : TensorAVZ.Shape} {q e : Nat}
variable [Field F] [DecidableEq F]

def pairs (ds : List Nat) := ds.map (fun d=>(d,d))

def body (a : Recipe sh q e) :=
  ((((.atom (.get 20 11) ;;ₜ StencilEdit.cmd a (.retire false)) ;;ₜ StencilPivotFetch.seek a.tab)
    ;;ₜ StencilPivotFetch.cmd) ;;ₜ .atom (.mov 20 22)) ;;ₜ
    (StencilEdit.cmd a (.retire true) ;;ₜ StencilPivotFetch.seek a.tab)

def calls (a : Recipe sh q e) (N w ds j : Nat) :=
  ds*((2*StencilEdit.factor a.tab+50)*(N*w))+j*(StencilRepeat.fee a N+256*N^2)

theorem one (a : Recipe sh q e) (hu : w≤TensorAVZ.middle sh N)
    (room : N≤64*w*w) (ready : Ready a.tab store N w D x (pairs (d::ds))) (hd : d<N)
    (row : tick w store (.retireRow d)=some (mid,r₁))
    (col : tick w mid (.retireCol d)=some (post,r₂)) :
    ∃ y, StencilCode.Runs (body a) x y
      (StencilEdit.fee a N w r₁+StencilEdit.fee a N w r₂+2*StencilPivotFetch.fee N+7) ∧
      Ready a.tab post N w D y (pairs ds) ∧ StencilPivotCursor.Stable a.tab N D x y := by
  let u := StencilCode.act x (.get 20 11)
  have h₀ : Hold x u := by
    refine ⟨?_,fun _ _ _=>rfl⟩
    intro i m
    unfold StencilQuiet.Fixed at m
    simp [u,StencilCode.act,RollCode.setI,put,show i≠20 by omega]
  have key : u.ix 20=d := by
    change x.ix (x.ix 11)=d
    rw [ready.head]
    exact ready.queue.data.1
  obtain ⟨bu,p₀⟩ := StencilShearOne.low ready.buffer h₀
  obtain ⟨v,s₁,j₁,ev,h₁,bv,p₁⟩ := StencilEdit.run a hu room bu (.retire false key hd)
  have eq : (s₁,j₁)=(mid,r₁) := Option.some.inj (ev.symm.trans row)
  cases eq
  obtain ⟨z,h₂,bz,p₂⟩ := prepare bv (ready.queue.hold (p₀.trans p₁))
  obtain ⟨o,h₃,bo,qo,src,_,p₃⟩ := consume (xs:=pairs ds) (d:=d) (r:=d) bz
  let u' := StencilCode.act o (.mov 20 22)
  have h₄ : Hold o u' := by
    refine ⟨?_,fun _ _ _=>rfl⟩
    intro i m
    unfold StencilQuiet.Fixed at m
    simp [u',StencilCode.act,RollCode.setI,put,show i≠20 by omega]
  have key' : u'.ix 20=d := src
  obtain ⟨bu',p₄⟩ := StencilShearOne.low bo h₄
  obtain ⟨v',s₂,j₂,ev',h₅,bv',p₅⟩ := StencilEdit.run a hu room bu' (.retire true key' hd)
  have eq' : (s₂,j₂)=(post,r₂) := Option.some.inj (ev'.symm.trans col)
  cases eq'
  obtain ⟨y,h₆,by',p₆⟩ := prepare bv' (qo.hold (p₄.trans p₅))
  have left := ((((StencilCode.Runs.atom x (.get 20 11)).seq h₁).seq h₂).seq h₃).seq (StencilCode.Runs.atom o (.mov 20 22))
  exact ⟨y,(left.seq (h₅.seq h₆)).mono (by omega),by',
    ((StencilPivotCursor.Stable.frame ((p₀.trans p₁).trans p₂)).trans p₃).trans
      (.frame ((p₄.trans p₅).trans p₆))⟩

def cycle (a : Recipe sh q e) := StencilCode.Cmd.loop 11 12 (body a)
def issue (a : Recipe sh q e) := StencilPivotFetch.seek a.tab ;;ₜ cycle a

theorem many (a : Recipe sh q e) (hu : w≤TensorAVZ.middle sh N)
    (room : N≤64*w*w) (ready : Ready a.tab store N w D x (pairs ds))
    (bound : ∀ i∈ds,i<N) (h : Trace w store ds post j) :
    ∃ y, StencilCode.Runs (cycle a) x y (calls a N w ds.length j+1) ∧
      Ready a.tab post N w D y [] ∧ StencilPivotCursor.Stable a.tab N D x y := by
  induction h generalizing x with
  | stop =>
    exact ⟨x,⟨_,.stop (StencilPivotFetch.empty ready),by simp [calls]⟩,ready,.refl _ _ _ _⟩
  | @next s mid z out d r₁ r₂ k ds row col tail ih =>
    obtain ⟨u,⟨l,p,lo⟩,next,f⟩ := one a hu room ready (bound _ List.mem_cons_self) row col
    obtain ⟨y,⟨m,q,hi⟩,done,g⟩ := ih next (fun i h=>bound i (List.mem_cons_of_mem _ h))
    have enter := StencilPivotFetch.more (d:=d) (r:=d) (xs:=pairs ds) ready
    refine ⟨y,⟨_,.again enter p q,?_⟩,done,f.trans g⟩
    have le := Nat.le_mul_of_pos_right N ready.buffer.live.positive
    have hn := Nat.lt_of_lt_of_le ready.buffer.live.positive ready.buffer.live.narrow
    unfold calls at hi ⊢
    unfold StencilEdit.fee StencilPivotFetch.fee at lo
    rw [List.length_cons,Nat.succ_mul,Nat.add_mul (2*StencilEdit.factor _),
      Nat.mul_assoc 2,Nat.add_mul (r₁+r₂),Nat.add_mul r₁]
    rw [Nat.add_mul (2*StencilEdit.factor _),Nat.mul_assoc 2] at hi
    omega

theorem execute (a : Recipe sh q e) (hu : w≤TensorAVZ.middle sh N)
    (room : N≤64*w*w) (b : Buffer a.tab store N w D x)
    (input : Queue a.tab N D x (pairs ds)) (bound : ∀ i∈ds,i<N)
    (h : Trace w store ds post j) :
    ∃ y, StencilCode.Runs (issue a) x y
      (StencilPivotFetch.fee N+(calls a N w ds.length j+1)) ∧
      Buffer a.tab post N w D y ∧ StencilPivotCursor.Stable a.tab N D x y := by
  obtain ⟨u,p,r,f⟩ := prepare b input
  obtain ⟨y,q,done,g⟩ := many a hu room r bound h
  exact ⟨y,p.seq q,done.buffer,(StencilPivotCursor.Stable.frame f).trans g⟩

#print axioms one
#print axioms many
#print axioms execute
end Evict
end PortChart.Exit.Sweeper
