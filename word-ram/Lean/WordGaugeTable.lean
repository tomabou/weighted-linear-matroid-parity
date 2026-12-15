import WordGaugeRel
import WordRelative
namespace PortChart.Exit.Reopen.Gauge.Word
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel} {sc : Scalars P} {z : Disc}

/-- Every axis of the same cut uses the same outer reference. -/
def root (w : Books P) (i : Nat) := (w.cs.find? fun j=>w.sets j i).getD 0

theorem common (t : Topology w) (mk : k∈w.cs) :
    ∃ a,a∈w.cs ∧ Below w.sets k a ∧ ∀ i,w.sets k i=true → root w i=a := by
  have sel (ls : List Nat) (sub : ls ⊆ w.cs)
      (ord : ls.Pairwise fun i j=>¬Below w.sets i j) (inls : k∈ls) :
      ∃ a,a∈w.cs ∧ Below w.sets k a ∧
        ∀ i,w.sets k i=true→ls.find? (fun j=> w.sets j i)=some a := by
    induction ls with
    | nil => contradiction
    | cons j ls ih =>
      obtain ⟨left,right⟩ := List.pairwise_cons.mp ord
      have mj := sub List.mem_cons_self
      by_cases up : Below w.sets k j
      · refine ⟨j,mj,up,fun i h=>?_⟩
        rw [List.find?_cons,up i h]
      have low := (List.mem_cons.mp inls).resolve_left
        (fun e=>up (e ▸ (fun _ a=>a)))
      obtain ⟨a,m,le,ok⟩ := ih (fun _ h=>sub (List.mem_cons_of_mem _ h)) right low
      have off := ((t.lam k mk j mj).resolve_left up).resolve_left (left k low)
      refine ⟨a,m,le,fun i h=>?_⟩
      rw [List.find?_cons,off i h,ok i h]
  obtain ⟨a,m,l,ok⟩ := sel w.cs (fun _ h=>h) (List.pairwise_reverse.mp t.order) mk
  exact ⟨a,m,l,fun i h=>by rw [root,ok i h];rfl⟩

def center (w : Books P) (x : Nat) := H w x - start w (root w x)
def target (w : Books P) (k : Nat) :=
  center w (tip w k) + -(w.p (tip w k)+w.p (tip w k))

theorem translated (t : Docket w) (mk : k∈w.cs) (inside : w.sets k x=true) :
    (w.p (tip w k)+depths w (tip w k)+(w.p x-depths w x)=0) ↔
    center w x = target w k := by
  obtain ⟨a,_,_,e⟩ := common t.shape mk
  unfold target center
  rw [e _ inside,e _ (t.both mk).1]
  change (_=_) ↔ w.p x-depths w x-_ = w.p (tip w k)-depths w (tip w k)-_+_
  grind only

def Fine (sc : Scalars P) (n : Nat) (p : Lex P) (d : Nat) :=
  ∃ f : Nat→Int,(∀ i, (f i).natAbs ≤ d) ∧ Enc sc p (code f (List.range n))

theorem size {f : Nat → Int} (packed : Wheel.Packed (coeff B) f) (i : Nat) :
    (f i).natAbs ≤ 4 := by
  have x := packed i
  have y := smallCoeff B i
  omega

theorem axisFine (v : Vault sc u g w) (even : u.m%2=0)
    (bear : ∀ k∈w.cs,∃ z,Bearings sc u g.B w k z)
    (idle : ∀ k∈w.cs,Quiet u g.B w k)
    (mk : k∈w.cs) (inside : w.sets k x=true) :
    Fine sc (grand u) (center w x) 4 := by
  obtain ⟨a,m,le,e⟩ := common v.top mk
  obtain ⟨f,p,_,fee⟩ :=
    packed v even bear idle m (v.scope _ mk _ inside) (le _ inside)
  rw [center,e _ inside]
  exact ⟨f,size p,fee⟩

theorem cutFine (v : Vault sc u g w) (even : u.m%2=0)
    (bear : ∀ k∈w.cs,∃ z,Bearings sc u g.B w k z)
    (idle : ∀ k∈w.cs,Quiet u g.B w k)
    (mk : k∈w.cs) : Fine sc (grand u) (target w k) 8 := by
  obtain ⟨f,p,fee⟩ := axisFine v even bear idle mk ((Docket.vault v).both mk).1
  obtain ⟨z,a⟩ := bear _ mk
  let q := fun i=>f i+z.wheel.total i
  refine ⟨q,fun i=>Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (p i)
    (size a.chart.span i)),?_⟩
  rw [ParityChain.code_add _ q f z.wheel.total (fun _ _=>rfl)]
  exact ParityPriceRead.add sc fee a.total
#print axioms translated
#print axioms cutFine

open WordRelative (unroll balanced)
noncomputable def digits (sc : Scalars P) (n : Nat) (x : Lex P) (i : Nat) :=
  unroll i (List.range n) (ParityPriceRead.read sc x)

theorem restore {f : Nat→Int} (b : ∀i,(f i).natAbs ≤ 15) (ls : List Nat)
    (i : Nat) (m : i∈ls) : unroll i ls (code f ls) = f i := by
  induction ls with
  | nil => contradiction
  | cons j js ih =>
    have bd := b j
    rw [unroll,ParityRoute.code]
    split
    next eq => subst i;unfold balanced;omega
    next neq =>
      rw [show (f j + 32 * code f js + 16) / 32 = code f js by omega]
      exact ih ((List.mem_cons.mp m).resolve_left neq)

variable {p q : Lex P} {a t : Nat}

theorem Fine.recover (f : Fine sc n p a) (b : a≤15) :
    (∀ i,(digits sc n p i).natAbs ≤ a) ∧ Enc sc p (code (digits sc n p) (List.range n)) := by
  obtain ⟨h,bh,e⟩ := f
  have eq (i : Nat) (m : i∈List.range n) : digits sc n p i=h i := by
    rw [digits,ParityPriceRead.decode sc e]
    exact restore (fun j => Nat.le_trans (bh j) b) _ i m
  constructor
  · intro i
    by_cases m : i∈List.range n
    · rw [eq i m];exact bh i
    rw [digits,WordRelative.absent _ _ m]
    exact Nat.zero_le _
  have same (ls : List Nat) (sub : ls⊆List.range n) : code (digits sc n p) ls=code h ls := by
    induction ls with
    | nil => rfl
    | cons j js ih =>
      rw [ParityRoute.code,ParityRoute.code,eq j (sub List.mem_cons_self),ih (fun _ m=>sub (List.mem_cons_of_mem _ m))]
  rw [same _ (fun _ m=>m)]
  exact e

theorem Fine.agree (f : Fine sc n p a) (g : Fine sc n q t)
    (b : a≤15) (c : t≤15) :
    p=q ↔ p.main=q.main ∧ ∀ i∈List.range n,digits sc n p i=digits sc n q i := by
  constructor
  · rintro rfl;exact ⟨rfl,fun _ _=>rfl⟩
  rintro ⟨main,eq⟩
  have same (ls : List Nat) (sub : ls⊆List.range n) :
      code (digits sc n p) ls=code (digits sc n q) ls := by
    induction ls with
    | nil => rfl
    | cons j js ih =>
      rw [ParityRoute.code,ParityRoute.code,eq j (sub List.mem_cons_self),ih (fun _ m=>sub (List.mem_cons_of_mem _ m))]
  have lhs := (f.recover b).2
  rw [same _ (fun _ m=>m)] at lhs
  have aux : p.aux + p.aux=q.aux+q.aux := Eq.trans lhs (Eq.symm (g.recover c).2)
  apply ParityPrice.ext main
  grind
#print axioms Fine.agree
end PortChart.Exit.Reopen.Gauge.Word
