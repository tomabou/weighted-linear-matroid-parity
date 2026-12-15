import WordGiftWalk

namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

def predKey : Expr := .load .gram (lit 8) (lit 4) (.reg .tj)
def updated : Expr :=
  .test (.add predKey (.mul (.reg .scale) (.reg .terms)))
    (.reg .tj) (.load .gram (lit 8) .zero predKey)
def body (r : Reg) := Expr.test (.reg .ti) (.add (.reg r) (.reg .labels)) updated
def above (r : Reg) := Expr.fold .ti .tj (.add (.reg .terms) (.reg .labels)) (body r)

theorem evolved (v : A₀.LiveState sc) (hp : A₀.s.g.role i=.plus)
    (inside : ∀j∈A₀.shelf.axes,j<N)
    (live : Relay.Live Y N A₀.s) (tr : tracks Y 0 N (number A₀))
    (s : Const ρ) (len : atReg ρ .terms N)
    (seed : atReg ρ .tj (A₀.s.g.block i+1:Nat)) :
    ∃q,Eval Y ρ updated (A₀.s.g.block (up A₀ i)+1:Nat) q ∧ q≤84 :=by
  have p : Eval Y ρ predKey (get Y .gram 8 4 (A₀.s.g.block i+1)) 28:=
    .load (s.literal _ (by decide)) (s.literal _ (by decide)) (var_read seed)
  rw [live.toTable.read (live.room _ hp)] at p
  change Eval Y ρ predKey (Relay.parent Y (A₀.s.g.block i)) 28 at p
  rw [live.valid _ hp] at p
  have l:=len.small
  have cn:=Eval.mul (h:=Y) (var_read s.neg) (var_read len) (by unfold Fits;unfold Small at l;omega)
  unfold updated up
  cases e:A₀.s.prev (A₀.s.g.block i) with
  | none=>
    rw [e,Option.getD_none] at p
    have diff:=Eval.add p cn (by unfold Fits;unfold Small at l;omega)
    rw [show (N:Int)+(-1)*(N:Int)=0 by omega] at diff
    exact ⟨_,.yes diff (var_read seed),by decide⟩
  | some r=>
    rw [e,Option.getD_some] at p
    have mr:=v.live (v.family.parent _ _ hp e).1
    have lt:=inside _ mr
    have diff:=Eval.add p cn (by unfold Fits;unfold Small at l;omega)
    have next : Eval Y ρ (.load .gram (lit 8) .zero predKey) (get Y .gram 8 0 r) 47:=
      .load (s.literal _ (by decide)) zero_read p
    rw [tr _ lt,number,ite_eq_left mr] at next
    exact ⟨_,.no diff (by omega) next,by decide⟩

theorem ancestor (v : A₀.LiveState sc) (hp : A₀.s.g.role i=.plus)
    (inside : ∀j∈A₀.shelf.axes,j<N)
    (live : Relay.Live Y N A₀.s) (tr : tracks Y 0 N (number A₀))
    (s : Const ρ) (len : atReg ρ .terms N) (space : Small b (N+1))
    (other : B₀=.inner ∨ B₀=.outer)
    (seed : atReg ρ B₀ (A₀.s.g.block i)) :
    ∃q,Eval Y ρ (above B₀) (A₀.ancestorAt i+1:Nat) q ∧ q≤90*N+14 ∧
      Small b (A₀.ancestorAt i+1) :=by
  have iter (j : Nat) (hj : j≤N) :
      ∃q,Iter Y ρ .ti .tj (body B₀) (j+1) (A₀.s.g.block (climb A₀ i j)+1:Nat) q ∧ q≤90*j+9:=by
    induction j with
    | zero=>
      let e:=bind2 ρ .ti .tj 0 0
      have first : atReg e B₀ (A₀.s.g.block i):=by rcases other with rfl|rfl <;> exact seed
      have k:=Eval.add (h:=Y) (var_read first) (var_read (show atReg e .labels 1 from s.one))
        (by have:=live.room _ hp;unfold Fits;unfold Small at this;omega)
      rw [show (A₀.s.g.block i:Int)+1=((A₀.s.g.block i+1:Nat):Int) by omega] at k
      have z : atReg e .ti 0:=by unfold atReg e bind2 WordRAM.bind;simp [decode (s.fits (z:=0) (by decide))]
      exact ⟨_,.step .start small_zero (s.fits (by decide)) (.yes (var_read z) k),by decide⟩
    | succ j ih=>
      obtain ⟨p,a,le⟩:=ih (by omega)
      have good:=progress v hp j
      let z:=A₀.s.g.block (climb A₀ i j)+1
      let e:=bind2 ρ .ti .tj (j+1) z
      have fit:=nat_fits (live.room _ good)
      have old : atReg e .tj z:=decode fit
      have sj:=space.down (show j+1≤N+1 by omega)
      have idx : atReg e .ti (j+1:Nat):=decode (nat_fits sj)
      have newS : Const e:=⟨s.one,s.neg,s.space⟩
      obtain ⟨u,x,cost⟩:=evolved v good inside live tr newS len old
      exact ⟨_,.step a sj fit (.no (var_read idx) (by omega) x),by omega⟩
  obtain ⟨q,x,le⟩:=iter N (Nat.le_refl _)
  have start:=Eval.add (h:=Y) (var_read len) (var_read s.one) (by unfold Fits;unfold Small at space;omega)
  rw [show (N:Int)+1=((N+1:Nat):Int) by omega] at start
  rw [←enough v hp inside]
  exact ⟨_,.fold start x,by omega,live.room _ (progress v hp N)⟩

#print axioms ancestor
end WordRAM.Native.Consult.Cross
