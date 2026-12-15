import WordGaugeActive
import WordGaugeDecoder
import WordBootGate
import WordGaugeDeck

/-! The restart measures its live row/axis counts from the actual epoch
bitmap. Bounds are on stated machine instructions and word values. -/
namespace WordRAM.FieldCPU.Restart.Count
open Lean.Grind WordRAM Native WordRAM.Native.Low32
open WordWide (lit)
set_option maxHeartbeats 1250000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false

def presentE := Expr.load .gram (lit 8) (lit 3) (.reg .inner)
def sideE := Expr.load .gram (lit 8) (lit 14) (.reg .inner)
def rowE := Expr.test presentE .zero (Expr.test sideE (.reg .labels) .zero)
def sumE (v : Expr) := Expr.fold .inner .seen (.reg .terms) (.add (.reg .seen) v)
def boundedCount (xs : List Nat) (k : Nat) := ((List.range k).filter (fun i=>decide (i∈xs))).length

theorem stepCount (xs : List Nat) (k : Nat) :
    boundedCount xs (k+1)=boundedCount xs k + if k∈xs then 1 else 0 := by
  unfold boundedCount
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases m:k∈xs <;> simp [m]

theorem countLe (xs : List Nat) (k : Nat) : boundedCount xs k≤k := by
  unfold boundedCount
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem exactCount (xs : List Nat) (nd : xs.Nodup) (bound : ∀i∈xs,i<N) :
    boundedCount xs N=xs.length := by
  unfold boundedCount
  let B := (List.range N).filter (fun i=>decide (i∈xs))
  have b : B.Nodup := List.nodup_range.filter _
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup b nd).mpr
  intro i
  simp only [B,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun p=>p.2,fun m=>⟨bound _ m,m⟩⟩

variable {b N : Nat} {h : Mem b} {ρ : Env b} {xs : List Nat}

theorem sumBits (term : atReg ρ .terms N) {e : Expr}
    (value : ∀i<N,∀z : Nat,z≤i → ∃j,Eval h (bind2 ρ .inner .seen i z) e
      ((if i∈xs then 1 else 0):Int) j ∧ j≤90) :
    ∃j,Eval h ρ (sumE e) (boundedCount xs N) j ∧ j≤4+95*N := by
  have pref (k : Nat) (hk:k≤N) :
      ∃j,Iter h ρ .inner .seen (.add (.reg .seen) e) k (boundedCount xs k) j ∧ j≤1+95*k := by
    induction k with
    | zero => exact ⟨_,.start,by omega⟩
    | succ i ih =>
      obtain ⟨j,prior,fee⟩:=ih (by omega)
      obtain ⟨q,ev,cost⟩:=value i (by omega) (boundedCount xs i) (countLe xs i)
      have small : Small b i := term.small.down (by omega)
      have ok : Fits b (boundedCount xs i:Int) := nat_fits (term.small.down (Nat.le_trans (countLe xs i) (by omega)))
      have acc := var_read (h:=h) (accumulator (ρ:=ρ) (i:=.inner) (j:=.seen) (t:=i) ok)
      have adj : (boundedCount xs (i+1):Int) =
          (boundedCount xs i:Int)+(if i∈xs then 1 else 0) := by
        rw [stepCount,Int.natCast_add]
        by_cases h:i∈xs <;> simp [h]
      have fit : Fits b ((boundedCount xs i:Int)+(if i∈xs then 1 else 0)) := by
        rw [←adj]
        exact nat_fits (term.small.down (Nat.le_trans (countLe xs (i+1)) hk))
      rw [adj]
      exact ⟨_,.step prior small ok (.add acc ev fit),by omega⟩
  obtain ⟨j,run,fee⟩:=pref N (Nat.le_refl _)
  exact ⟨_,.fold (var_read term) run,by omega⟩

open WordRAM.Native.Low32.Chrono (Present)
theorem axesCount (cfg : Const ρ) (term : atReg ρ .terms N) (present : Present h N xs)
    (nd : xs.Nodup) (bound : ∀i∈xs,i<N) :
    ∃q,Eval h ρ (sumE presentE) xs.length q ∧ q≤4+95*N := by
  rw [←exactCount xs nd bound]
  apply sumBits term
  intro i hi z hz
  let τ:=bind2 ρ .inner .seen i z
  have c : Const τ := ⟨saved cfg.one (by decide) (by decide),saved cfg.neg (by decide) (by decide),cfg.space⟩
  have x : atReg τ .inner i := counter (term.small.down (by omega)) (by decide)
  have a := Eval.load (a:=.gram) (c.literal (h:=h) 8 (by decide))
    (c.literal 3 (by decide)) (var_read x)
  rw [present _ hi] at a
  exact ⟨_,a,by decide⟩

theorem rowsCount {rows : List Nat} (cfg : Const ρ) (term : atReg ρ .terms N) (present : Present h N xs)
    (covered : rows⊆xs)
    (row : ∀i∈xs,get h .gram 8 14 i=if i∈rows then 0 else 1)
    (nd : rows.Nodup) (bound : ∀i∈rows,i<N) :
    ∃q,Eval h ρ (sumE rowE) rows.length q ∧ q≤4+95*N := by
  rw [←exactCount rows nd bound]
  apply sumBits term
  intro i hi z hz
  let τ:=bind2 ρ .inner .seen i z
  have c : Const τ := ⟨saved cfg.one (by decide) (by decide),saved cfg.neg (by decide) (by decide),cfg.space⟩
  have x : atReg τ .inner i := counter (term.small.down (by omega)) (by decide)
  have a := Eval.load (a:=.gram) (c.literal (h:=h) 8 (by decide))
    (c.literal 3 (by decide)) (var_read x)
  rw [present _ hi] at a
  by_cases p:i∈xs
  · rw [ite_eq_left p] at a
    have s := Eval.load (a:=.gram) (c.literal (h:=h) 8 (by decide))
      (c.literal 14 (by decide)) (var_read x)
    rw [row _ p] at s
    by_cases m:i∈rows
    · rw [ite_eq_left m] at s ⊢
      exact ⟨_,.no a (by decide) (.yes s (var_read c.one)),by decide⟩
    rw [ite_eq_right m] at s ⊢
    exact ⟨_,.no a (by decide) (.no s (by decide) .zero),by decide⟩
  have notRow : i∉rows := fun m=>p (covered m)
  rw [ite_eq_right p] at a
  rw [ite_eq_right notRow]
  exact ⟨_,.yes a .zero,by decide⟩

open Ordinary WordBootAuxCPU
open WordBootGate (save ownEnv captureAt sameEnv)
open WordRAM.FieldCPU.DonorScan.Deck (Site)

def readCounts : List Code :=
  [.capture .terms (.reg 1),.compute false .ti (sumE rowE),.compute false .tj (sumE presentE)]

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {f p : Nat}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {σ : State b f} {H : File b} {rows : List Nat}

theorem native (site : DonorScan.Deck.Site prog b p readCounts)
    (cfg : Const H.env) (phys : labelAt σ (.reg 1)=N) (space : Small b N)
    (present : Present H.main N xs) (subset : rows⊆xs)
    (row : ∀i∈xs,get H.main .gram 8 14 i=if i∈rows then 0 else 1)
    (nx : xs.Nodup) (nr : rows.Nodup) (bound : ∀i∈xs,i<N) :
    ∃D q, Run C I prog (atPC σ H p) (.step (atPC σ D (p+3))) q ∧ q≤15+190*N ∧
      atReg D.env .terms N ∧ atReg D.env .ti rows.length ∧ atReg D.env .tj xs.length ∧
      Const D.env ∧ H.main=D.main ∧ H.aux=D.aux ∧
      ∀ r : Reg, r ≠ .terms → r ≠ .ti → r ≠ .tj → D.env r=H.env r := by
  let K:=save H .terms N
  have high : Small b (p+3) := site.cap
  have start:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=.reg 1) (dst:=.terms)
    (high.down (show p≤p+3 by omega)) (site.line 0 (show 0<3 by decide))
  rw [phys] at start
  have c₀ : Const K.env := ⟨cfg.one,cfg.neg,cfg.space⟩
  have size₀ : atReg K.env .terms N := ownEnv H .terms (nat_fits space)
  obtain ⟨k,ev₁,bill₁⟩:=rowsCount c₀ size₀ present subset row nr (fun j hj=>bound _ (subset hj))
  have rowLe : rows.length≤N :=
    Nat.le_trans (Nat.le_of_eq (exactCount rows nr (fun j hj=>bound _ (subset hj))).symm) (countLe rows N)
  have rfit := nat_fits (space.down rowLe)
  let J:=save K .ti rows.length
  have y := DonorScan.Deck.compute (C:=C) (I:=I) (σ:=σ) (H:=K) (dst:=.ti)
    (high.down (show p+1≤p+3 by omega)) (site.line 1 (show 1<3 by decide)) ev₁ rfit
  have c₁ : Const J.env := ⟨c₀.one,c₀.neg,c₀.space⟩
  have size₁ : atReg J.env .terms N := size₀
  obtain ⟨l,ev₂,bill₂⟩:=axesCount c₁ size₁ present nx bound
  have axLe : xs.length≤N := Nat.le_trans (Nat.le_of_eq (exactCount xs nx bound).symm) (countLe xs N)
  have afit := nat_fits (space.down axLe)
  let D:=save J .tj xs.length
  have z := DonorScan.Deck.compute (C:=C) (I:=I) (σ:=σ) (H:=J) (dst:=.tj)
    (high.down (show p+2≤p+3 by omega)) (site.line 2 (show 2<3 by decide)) ev₂ afit
  refine ⟨D,3+((k+2)+(l+2)),(Run.one start).append ((Run.one y).append (Run.one z)),by omega,
    size₁,ownEnv K .ti rfit,ownEnv J .tj afit,⟨c₁.one,c₁.neg,c₁.space⟩,rfl,rfl,?_⟩
  intro r a b c
  exact (Subtype.ext (sameEnv J c _)).trans ((Subtype.ext (sameEnv K b _)).trans (Subtype.ext (sameEnv H a _)))

#print axioms axesCount
#print axioms rowsCount
#print axioms native
end WordRAM.FieldCPU.Restart.Count
