import WordGaugeRelocated
import WordGaugeClassLast
import WordCPUStage

/-! The last symbol is a signed doubled primary price shifted into the
natural address range. The sparse dictionary therefore classifies
both prices exactly, without scanning that alphabet or rebuilding Gram. -/
namespace WordRAM.GaugeRelocated
open WordRAM.Native WordRAM.Ordinary Lean.Grind
open ParityCode
open GaugeClass (primarySymbol combined extend loop)

set_option maxRecDepth 8000
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false

variable {b m n K : Nat} {h : Mem b} {ρ : Env b}
  {v : Nat→Nat→Nat} {p : Nat→Int}

def copyOne : Cmd :=
  .store .gram (.reg .blk) (.reg .outer) (.reg .old)
    (.load .gram (.reg .ti) (.reg .outer) .zero)
def copyPrimary : Cmd := pass copyOne
def full : Cmd := .both copyPrimary build
def total (m n : Nat) := 4+11*m+cost m (n+1)

structure FinalFrame (h g : Mem b) : Prop where
  keep : ∀ a i j k,a≠.gram ∨ (i.val≠20 ∧ i.val≠22 ∧ i.val≠23) → g a i j k=h a i j k

theorem FinalFrame.refl (h : Mem b) : FinalFrame h h := ⟨fun _ _ _ _ _=>rfl⟩

theorem FinalFrame.put {g : Mem b} (p : FinalFrame h g) (i j : Nat) (z : Int) :
    FinalFrame h (WordRAM.put g .gram 20 i j z) := by
  refine ⟨fun a q j k avoid=>?_⟩
  unfold WordRAM.put
  rw [ite_eq_right, p.keep _ _ _ _ avoid]
  rintro ⟨ha,hi,_,_⟩
  rcases avoid with e|e
  · exact e ha
  exact e.1 hi

theorem FinalFrame.afterClass {g z : Mem b} (a : FinalFrame h g) (c : Frame g z) : FinalFrame h z :=
  ⟨fun bank i j k avoid=>(c.keep bank i j k (avoid.imp id And.right)).trans (a.keep bank i j k avoid)⟩

structure Source (h : Mem b) (m n K : Nat) (v : Nat→Nat→Nat) (p : Nat→Int) : Prop where
  aux : Input h m n v
  fit : Small b (n+1)
  wide : Small b (2*K)
  primary : ∀ i<m,get h .gram 21 i 0=primarySymbol K (p i)
  bounded : ∀ i<m,(p i).natAbs≤K

theorem extendNative (s : Source h m n K v p)
    (rows : atReg ρ .labels m) (last : atReg ρ .old n)
    (readBank : atReg ρ .blk 20) (primaryBank : atReg ρ .ti 21) :
    ∃ y,Exec h ρ copyPrimary y (4+11*m) ∧ Input y m (n+1) (extend v p n K) ∧ FinalFrame h y := by
  let Pred : Nat→Mem b→Prop := fun k g=>
    Input g m n v ∧
    (∀j<m,get g .gram 21 j 0=primarySymbol K (p j)) ∧
    (∀j<k,get g .gram 20 j n=primarySymbol K (p j)) ∧ FinalFrame h g
  have base : Pred 0 h := ⟨s.aux,s.primary,fun _ e=>False.elim (Nat.not_lt_zero _ e),FinalFrame.refl h⟩
  have step (i : Nat) (im : i<m) (g : Mem b) (q : Pred i g) :
      ∃ y,Exec g (bind ρ .outer i) copyOne y 8 ∧ Pred (i+1) y := by
    have si := s.aux.rows.down (Nat.le_of_lt im)
    have elem : atReg (bind ρ .outer i) .outer i := one_bound si
    have read : Eval g (bind ρ .outer i) (.load .gram (.reg .ti) (.reg .outer) .zero)
        (primarySymbol K (p i)) 4 := by
      rw [←q.2.1 i im]
      exact .load (var_read (one_saved primaryBank (by decide))) (var_read elem) zero_read
    have sf := s.wide.down (GaugeClass.primary_bound (s.bounded i im))
    refine ⟨_, .store (var_read (one_saved readBank (by decide))) (var_read elem) (var_read (one_saved last (by decide))) read, ?_,?_,?_,q.2.2.2.put i n _⟩
    · refine {q.1 with read:=?_}
      intro j jm d dn
      rw [read_put _ _ _ readBank.small (s.aux.rows.down (Nat.le_of_lt jm)) (s.aux.cols.down (Nat.le_of_lt dn))
        20 i n (nat_fits sf),ite_eq_right (fun e=>Nat.ne_of_lt dn e.2.2.2),q.1.read _ jm _ dn]
    · intro j jm
      rw [read_put _ _ _ primaryBank.small (s.aux.rows.down (Nat.le_of_lt jm)) small_zero
        20 i n (nat_fits sf),ite_eq_right (fun e=>(by decide : 21≠20) e.2.1),q.2.1 _ jm]
    · intro j jm
      have sj := s.aux.rows.down (by omega : j≤m)
      rw [read_put _ _ _ readBank.small sj last.small 20 i n (nat_fits sf)]
      by_cases same:j=i
      · subst j
        rw [ite_eq_left ⟨rfl,rfl,rfl,rfl⟩]
      · rw [ite_eq_right (fun e=>same e.2.2.1),q.2.2.1 _ (by omega)]
  obtain ⟨y,run,inv⟩:=loop (i:=.outer) (body:=copyOne) (c:=8) rows Pred base step
  refine ⟨y,by rw [show 4+11*m=4+m*(8+3) by omega];exact run,⟨s.aux.rows,s.fit,?_,?_⟩,inv.2.2.2⟩
  · intro i im d dn
    by_cases e:d=n
    · subst d;simpa only [extend,ite_true] using s.wide.down (GaugeClass.primary_bound (s.bounded i im))
    rw [extend,ite_eq_right e]
    exact s.aux.symbols _ im _ (by omega)
  intro i im d dn
  by_cases e:d=n
  · subst d;simpa only [extend,ite_true] using inv.2.2.1 i im
  rw [extend,ite_eq_right e,inv.1.read _ im _ (by omega)]

theorem allPrices (s : Source h m n K v p)
    (rows : atReg ρ .labels m) (last : atReg ρ .old n) (wide : atReg ρ .width (n+1))
    (readBank : atReg ρ .blk 20) (primaryBank : atReg ρ .ti 21)
    (rankBank : atReg ρ .seen 22) (markBank : atReg ρ .hit 23) :
    ∃ y r, Exec h ρ full y (total m n) ∧ Ranks y m r ∧ FinalFrame h y ∧
      ∀i<m,∀j<m,r i=r j ↔ (∀d<n,v i d=v j d) ∧ p i=p j := by
  obtain ⟨_,load,source,copyFrame⟩:=extendNative s rows last readBank primaryBank
  obtain ⟨y,act,_,classFrame,r,rank,classes,_⟩:=classify source rows wide readBank rankBank markBank
  exact ⟨y,r,.both load act,rank,copyFrame.afterClass classFrame,fun i im j jm=>combined classes s.bounded im jm⟩

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {f : Nat}
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b} {prog : List Native.Code}

theorem native (s : Source H.main m n K v p)
    (rows : atReg H.env .labels m) (last : atReg H.env .old n) (wide : atReg H.env .width (n+1))
    (readBank : atReg H.env .blk 20) (primaryBank : atReg H.env .ti 21)
    (rankBank : atReg H.env .seen 22) (markBank : atReg H.env .hit 23)
    (atOp : fetch prog σ=.execute false full) :
    ∃ y r, Run C I prog ⟨σ,H⟩ (.step ⟨next σ,{H with main:=y}⟩) (total m n+1) ∧ Ranks y m r ∧ FinalFrame H.main y ∧
      ∀i<m,∀j<m,r i=r j ↔ (∀d<n,v i d=v j d) ∧ p i=p j := by
  obtain ⟨y,r,e,rank,frame,good⟩:=allPrices s rows last wide readBank primaryBank rankBank markBank
  refine ⟨y,r,.one ?_,rank,frame,good⟩
  unfold Tick
  rw [atOp]
  exact .execute e

#print axioms extendNative
#print axioms native
end WordRAM.GaugeRelocated
