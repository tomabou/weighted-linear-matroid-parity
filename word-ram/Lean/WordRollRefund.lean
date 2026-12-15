import WordRollWallet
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
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (index face inside renewal shiftedP)
open WordOrbit.Packed (priorAxis)
open WordSize (mainAxis maxPrice)
variable {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P} {L : Nat→Nat→Int} {W : Nat}

open WordGram WordRAM
open WordRAM.Native.Stitch (putAt)
open WordRAM.Native.Linear (Rule)
open WordRAM.Native.Consult.Roster (Slot)
open WordRAM.Native.Repack.Active (sources)
variable {V : Store} {M : Nat→Int} {m a b K : Nat} {dec : Coord→Option Nat}
  {A B : List Nat} {D : Nat→Nat} {v : Coord→Int} {z : Int}


open WordRAM.Native.Low32.Salary.Carry (ptr remaining Controls marker turnSign polarity mem mask)
open WordRAM.Native.Dynamic (Feed Same)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
variable {J E : Native.File b} {h : Mem b}


open WordRAM.Native.Low32.Ingest (inc)
open WordRAM.Native.Low32.Salary.Carry (remaining Controls marker polarity mem)
variable {t l : Nat} {U : List Nat}
variable {S : WordTree.Masks} {ρ : Env b} {axis cnt : Expr} {p q : Nat}

def refund (D : Nat→Nat) (H : Harvest F P) (u : Input F P) (k : Nat) :=
  let q:=par H u k
  tri (D q) (select q (D (k+1))) 0

theorem paid (en : Enabled T sc u (contactAt c).x) (re : Reach T sc u (after c))
    (input : WordSize.Axis.Integers sc u W) (raw : Raw sc u (contactAt c).x.harvest L)
    (room : grand u*(maxPrice u W+maxPrice u W)≤K) (cover : Covers dec (grand u))
    (wa : Wallet sc u (contactAt c).x.harvest L dec V M D m (k+1) (grand u))
    (lt : k<cuts (contactAt c).x.harvest) :
    let H:=(contactAt c).x.harvest
    ∃z v,Rule V M m K 1 (refund D H u k) 1 1 z v ∧
      Wallet sc u H L dec (putAt V m v) (putAt M m z)
        (putAt D (par H u k) m) (m+1) k (grand u) := by
  let H:=(contactAt c).x.harvest
  let q:=par H u k
  let now:=subtotalAt H u (k+1) (grand u)
  let next:=subtotalAt H u k (grand u)
  have lim:q≤cuts H:=Nat.le_trans (limit _ _ k) (Nat.le_of_lt lt)
  have diff (j : Nat) (_ : j≤cuts H) (ne : j≠q) : (next j).Perm (now j) := by
    have g:=outgoing re lt j
    dsimp only at g
    rw [ite_eq_right (fun bad=>ne bad.1.symm),List.append_nil] at g
    exact g.symm
  have eq : (now q++if q=0 then [] else now (k+1)).Perm (next q) := by
    have g:=outgoing re lt q
    dsimp only at g
    change (now q++if q=q ∧ q≠0 then now (k+1) else []).Perm (next q) at g
    by_cases z:q=0 <;> simp [z] at g ⊢ <;> exact g
  have prev : Slot sc M V dec m (D q) (pays H (now q)) (subtotal L (now q)) :=wa.sums _ lim
  obtain ⟨main,bnd⟩ := amount (U:=next q) en (cycle c).1.restart input raw room cover
    (Nat.le_refl _) lim (n:=k) (.refl _)
  change (mainAxis sc).Small K (pays H (next q)) at main
  have pay : Wrote sc M V dec m K (refund D H u k) (pays H (next q)) (subtotal L (next q)) := by
    change Wrote _ _ _ _ _ _ (tri (D q) (select q (D (k+1))) 0) _ _
    have cost : pays H (next q)=pays H (now q)+pays H (if q=0 then [] else now (k+1)) := by
      unfold pays;rw [←price_perm _ eq,ParityOptimal.price_append]
    have sum : subtotal L (next q)=fun j=>subtotal L (now q) j+subtotal L (if q=0 then [] else now (k+1)) j := by
      rw [←perm eq];funext j;simp [subtotal,List.sum_append]
    rw [cost] at main ⊢
    rw [sum] at bnd ⊢
    have add : ∀z:ParityPrice.Lex P,z+0=z:=by intros;grind
    by_cases e : q=0
    · simp only [select,ite_eq_left e,show pays H []=0 by simp [pays,price],
        show subtotal L []=fun _=>0 by rfl] at main bnd ⊢
      have r:=triple prev wa.zero wa.zero (K:=K) (by rw [add 0];exact main)
        (by simpa only [Int.add_zero] using bnd)
      simpa only [add,Int.add_zero] using r
    simp only [select,ite_eq_right e] at main bnd ⊢
    have prior : Slot sc M V dec m (D (k+1)) (pays H (now (k+1))) (subtotal L (now (k+1))) :=
      wa.sums _ lt
    have r:=triple prev prior wa.zero (K:=K) (by rw [add (pays _ _)];exact main)
      (by simpa only [Int.add_zero] using bnd)
    simpa only [add,Int.add_zero] using r
  obtain ⟨z,rule,p⟩:=pay
  exact ⟨_,_,rule,update wa diff p⟩

#print axioms paid
end WordRoll.Buckets
