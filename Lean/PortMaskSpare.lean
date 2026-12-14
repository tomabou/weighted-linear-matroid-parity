import PortMaskReady
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Compute Desk.vacant directly from the physical active roster.
The selected bits are included, so this scan is valid after classification. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}

structure Highest (L : List Nat) (i r : Nat) : Prop where
  bound : r≤i
  high : ∀j∈L,j<i → j<r
  on : r=0 ∨ ∃j∈L,r=j+1

theorem spareLe (h : ∀i∈L,i<r) : Desk.spare L≤r := by
  induction L with
  | nil=>exact Nat.zero_le _
  | cons i L ih=>
    rw [Desk.spare,Nat.max_le]
    exact ⟨h _ List.mem_cons_self,ih (fun _ a=>h _ (List.mem_cons_of_mem _ a))⟩

theorem Highest.done (q : Highest L N r) (small : PeelArray.bound N L) : r=Desk.spare L := by
  apply Nat.le_antisymm
  · rcases q.on with eq|⟨i,m,e⟩
    · rw [eq];exact Nat.zero_le _
    rw [e];exact Desk.spareGt m
  exact spareLe (fun i m=>q.high _ m (small _ m))

theorem Highest.miss (q : Highest L i r) (m : i∉L) : Highest L (i+1) r := by
  refine ⟨Nat.le.step q.bound,?_,q.on⟩
  intro j h e
  by_cases eq : i=j
  · exact False.elim (m (eq.symm ▸ h))
  exact q.high _ h (by omega)

theorem Highest.hit (m : i∈L) : Highest L (i+1) (i+1) :=
  ⟨Nat.le_refl _,fun _ _ e=>e,.inr ⟨i,m,rfl⟩⟩

structure Support (N U : Nat) (L : List Nat) (x : Ctrl F P) : Prop where
  lo : 49≤U
  dim : x.index 1=N
  cells : ∀i<N,x.index (U+i)≠0 ↔ i∈L
  bound : PeelArray.bound N L

theorem Support.keep (a : Support N U L x) (f : Fixed x y) : Support N U L y := by
  have lo:=a.lo
  refine ⟨lo,(f.keep _ (by decide)).trans a.dim,?_,a.bound⟩
  intro i h
  rw [f.keep _ (by omega),a.cells _ h]

theorem active (d : x.index 1=physical u.n) (r : Encoded t u r₀ x)
    (z : Shows (physical u.n) r₀ false X Y) (b : PeelArray.bound (physical u.n) (X++Y)) :
    Support (physical u.n) (extent t u) (X++Y) x := by
  have l:=PortRoster.bounds t u
  refine ⟨by omega,d,?_,b⟩
  intro i hi
  rw [r i hi,List.mem_append,←z.rows i hi,←z.cols i hi]
  cases r₀ i <;> decide

def bump := block [.get 18 12,.inc 12,.inc 15]
def record := fork (.le 18 16) skip (block [.mov 17 15])
def greatest := loop (.le 1 15) (bump ;;ₚ record)

structure Cursor (U : Nat) (L : List Nat) (i : Nat) (x : Ctrl F P) : Prop where
  pos : x.index 12=U+i
  idx : x.index 15=i
  zero : x.index 16=0
  max : Highest L i (x.index 17)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem bumpRun (sc : Scalars P) (u : Input F P) (a : Support N U L x)
    (q : Cursor U L i x) (lt : i<N) :
    ∃ y,Runs sc u (bump ;;ₚ record) x y 6 ∧ Fixed x y ∧ Cursor U L (i+1) y := by
  let v:=after sc x [.get 18 12,.inc 12,.inc 15]
  have p : Runs sc u bump x v 3 := straight sc u x _
  have pass : Fixed x v := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k h
    simp only [v,after,act];repeat rw [set_ne _ _ (by omega)]
  have ptr : v.index 12=U+(i+1) := by simp [v,after,act,setI,put,q.pos];omega
  have idx : v.index 15=i+1 := by simp [v,after,act,setI,put,q.idx]
  have bit : v.index 18=x.index (U+i) := by simp [v,after,act,setI,put,q.pos]
  have zero : v.index 16=0:=q.zero
  by_cases h:i∈L
  · have m:¬ test v (.le 18 16) := by
      rw [test,bit,zero]
      have := (a.cells i lt).mpr h;omega
    let y:=setI v 17 (v.index 15)
    have e : Runs sc u record v y 3 := Runs.no m (straight sc u v [.mov 17 15]) skip
    refine ⟨y,p.seq e,pass.trans ⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,
      ptr,idx,zero,?_⟩
    rw [show y.index 17=i+1 from idx]
    exact Highest.hit h
  have stop : test v (.le 18 16) := by
    rw [test,bit,zero]
    have := mt (a.cells i lt).mp h;omega
  exact ⟨v,(p.seq (Runs.yes stop (Runs.skip sc u _) (block [.mov 17 15]))).mono (by decide),
    pass,ptr,idx,zero,q.max.miss h⟩

theorem greatestRun (sc : Scalars P) (u : Input F P) (a : Support N U L x)
    (q : Cursor U L 0 x) :
    ∃ y,Runs sc u greatest x y (N*8+1) ∧ Fixed x y ∧ y.index 17=Desk.spare L := by
  let I (i:Nat) (y:Ctrl F P):=Fixed x y ∧ Cursor U L i y
  have start : I 0 x := ⟨⟨fun _ _=>rfl,rfl,rfl,rfl⟩,q⟩
  have step (i:Nat) (lt:i<N) (y:Ctrl F P) (s:I i y) :
      ¬test y (.le 1 15) ∧ ∃ z,Runs sc u (bump ;;ₚ record) y z 6 ∧ I (i+1) z := by
    obtain ⟨z,p,h,d⟩:=bumpRun sc u (a.keep s.1) s.2 lt
    exact ⟨by rw [test,(a.keep s.1).dim,s.2.idx];omega,z,p,s.1.trans h,d⟩
  obtain ⟨y,r,b⟩:=iterate I start step (fun _ s=>by rw [test,(a.keep s.1).dim,s.2.idx];omega)
  exact ⟨y,r,b.1,b.2.max.done a.bound⟩

#print axioms active
#print axioms greatestRun
end Masks
end PortTwin
