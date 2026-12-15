import WordRollCollect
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

def pays (H : Harvest F P) (U : List Nat) := price (due H) U

structure Wallet (sc : Scalars P) (u : Input F P) (H : Harvest F P) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (V : Store) (M : Nat→Int) (D : Nat→Nat) (m n t : Nat) : Prop where
  prior : Prior sc H u L M V dec m
  zero : Slot sc M V dec m 0 0 (fun _=>0)
  sums : ∀q≤cuts H, Slot sc M V dec m (D q)
    (pays H (subtotalAt H u n t q)) (subtotal L (subtotalAt H u n t q))

def tri (q a b : Nat) : Terms Nat := [(q,1),(a,1),(b,1)]

theorem triple {Z : ParityPrice.Lex P} {B : Nat} {s : Nat→Int}
    (p : Slot sc M V dec m q X f) (h : Slot sc M V dec m a Y g) (d : Slot sc M V dec m B Z s)
    (price : (mainAxis sc).Small K (X+(Y+Z)))
    (sz : ∀c,(embed dec (fun j=>f j+(g j+s j)) c).natAbs≤16) :
    Wrote sc M V dec m K (tri q a B) (X+(Y+Z)) (fun j=>f j+(g j+s j)) := by
  have rel:=(mainAxis sc).add p.main ((mainAxis sc).add h.main d.main)
  refine ⟨M q+(M a+M B),⟨?_,?_,?_,price.bound rel,sz,by decide,by decide⟩,by omega,?_,?_⟩
  · simp [tri,p.live,h.live,d.live]
  · simp [tri,WordGram.row]
  · intro c;rw [show combination V (tri q a B) c=V q c+(V a c+V B c) by simp [tri,combination],p.dig,h.dig,d.dig]
    unfold embed;cases dec c <;>simp
  · simpa only [putAt,ite_true] using rel
  intro c;simp [putAt,embed]

theorem perm {U' : List Nat} (same : U.Perm U') : subtotal L U=subtotal L U' := by
  funext i
  unfold subtotal
  exact price_perm _ same

theorem update {n' t' : Nat} (wa : Wallet sc u H L dec V M D m n t)
    (diff : ∀j≤cuts H,j≠q→(subtotalAt H u n' t' j).Perm (subtotalAt H u n t j))
    (out : Slot sc (putAt M m z) (putAt V m v) dec (m+1) m
      (pays H (subtotalAt H u n' t' q)) (subtotal L (subtotalAt H u n' t' q))) :
    Wallet sc u H L dec (putAt V m v) (putAt M m z) (putAt D q m) (m+1) n' t' := by
  refine ⟨fun i mi=>extend (wa.prior i mi) _ _,extend wa.zero _ _,?_⟩
  intro j mj
  by_cases eq:j=q
  · subst j;rw [putAt,ite_eq_left rfl];exact out
  rw [pays,price_perm _ (diff _ mj eq),perm (diff _ mj eq),putAt,ite_eq_right eq]
  exact extend (wa.sums j mj) _ _

theorem closeWallet (a : x.harvest.Restart sc u x.routes) (en : Enabled T sc u x)
    (raw : Raw sc u x.harvest L) (cover : Covers dec (grand u))
    (wa : Wallet sc u x.harvest L dec V M D m 0 (grand u)) :
    Installed sc x.harvest M V dec m (putAt D 0 0) := by
  refine ⟨rfl,wa.zero.live,?_⟩
  intro k mk
  have p:=wa.sums (k+1) mk
  rw [complete a,pays,WordRoll.exact a mk] at p
  rw [putAt,ite_eq_right (by omega)]
  refine ⟨p.live,p.main,?_⟩
  intro c
  rw [p.dig]
  cases h:dec c with
  | none=>rfl
  | some i=>exact finishValue en a raw mk (cover _ _ h)

theorem openWallet
    (p : Prior sc H u L M V dec m) (zero : Slot sc M V dec m 0 0 (fun _=>0)) :
    Wallet sc u H L dec V M (fun _=>0) m (cuts H) 0 := by
  refine ⟨p,zero,?_⟩
  intro q _
  have z : subtotalAt H u (cuts H) 0 q=[]:=by cases q <;>rfl
  rw [z];exact zero

def select (s v : Nat) := if s=0 then 0 else v
def offered (D : Nat→Nat) (H : Harvest F P) (u : Input F P) (i : Nat) :=
  let q:=voter H u i
  tri (D q) (select q (2*i+1)) (select q (2*i+2))

theorem voted (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (input : WordSize.Axis.Integers sc u W) (raw : Raw sc u x.harvest L)
    (room : grand u*(maxPrice u W+maxPrice u W)≤K) (cover : Covers dec (grand u))
    (wa : Wallet sc u x.harvest L dec V M D m (cuts x.harvest) t) (lt : t<grand u) :
    ∃z v,Rule V M m K 1 (offered D x.harvest u t) 1 1 z v ∧
      Wallet sc u x.harvest L dec (putAt V m v) (putAt M m z)
        (putAt D (voter x.harvest u t) m) (m+1) (cuts x.harvest) (t+1) := by
  let H:=x.harvest
  let q:=voter H u t
  let base := subtotalAt H u (cuts H) t q
  let next := subtotalAt H u (cuts H) (t+1) q
  have lim:=sourceKey H u t
  have diff (j : Nat) (mj : j≤cuts H) (ne : j≠q) :
      subtotalAt H u (cuts H) (t+1) j=subtotalAt H u (cuts H) t j := by
    rw [incoming _ _ _ _ mj,ite_eq_right (fun bad=>ne bad.1.symm),List.append_nil]
  have eq : next=base++(if q=0 then [] else [t]) := by
    unfold next base
    rw [incoming _ _ _ _ lim]
    unfold q;split <;>split <;>grind
  have prev:=wa.sums _ lim
  obtain ⟨main,bnd⟩ := amount (U:=next) en a input raw room cover lt lim (.refl _)
  have pay : Wrote sc M V dec m K (offered D H u t) (pays H next) (subtotal L next) := by
    by_cases e : q=0
    · rw [ite_eq_left e,List.append_nil] at eq
      change Wrote _ _ _ _ _ _ (tri (D q) (select q _) (select q _)) _ _
      simp only [select,ite_eq_left e]
      rw [eq] at main bnd ⊢
      have add : pays H base+(0+0)=pays H base := by grind
      change Slot _ _ _ _ _ _ (pays H base) (subtotal L base) at prev
      have res:=triple prev wa.zero wa.zero (K:=K) (by rw [add];exact main) (by simpa only [Int.add_zero] using bnd)
      simpa only [add,Int.add_zero] using res
    rw [ite_eq_right e] at eq
    have in0:2*t<span u:=by rw [←PortController.totalColumns u en.even];omega
    have in1:2*t+1<span u:=by rw [←PortController.totalColumns u en.even];omega
    have l:=wa.prior (2*t) (by unfold remaining;omega)
    have r:=wa.prior (2*t+1) (by unfold remaining;omega)
    rw [onReal a in0] at l
    rw [onReal a in1] at r
    have costs : pays H next=pays H base+due H t := by
      rw [eq,pays,ParityOptimal.price_append]
      have zero : price (due H) [t]=due H t:=by simp [price];grind
      rw [zero];rfl
    have aux : subtotal L next=fun j=>subtotal L base j+(L (2*t) j+L (2*t+1) j) := by
      rw [eq];funext j;simp [subtotal,List.sum_append]
    rw [aux] at bnd
    rw [aux,costs]
    change Wrote _ _ _ _ _ _ (tri (D q) (select q _) (select q _)) _ _
    simp only [select,ite_eq_right e]
    apply triple prev l r _ bnd
    change (mainAxis sc).Small K (pays H base+due H t)
    rw [←costs];exact main
  obtain ⟨z,rule,p⟩:=pay
  exact ⟨_,_,rule,update wa (fun j mj ne=>List.Perm.of_eq (diff j mj ne)) p⟩

#print axioms voted
end WordRoll.Buckets
