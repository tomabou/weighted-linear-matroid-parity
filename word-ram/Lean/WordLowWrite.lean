import WordLowClimb
import WordTreeContact
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

open WordTree (Tree names leaves chain)
open Reopen Reopen.Gauge
variable {w : Books P} {t₀ : Tree} {dir : Nat→Nat} {d : Nat} {ks : List Nat}

open WordOrbit.Raw (probe difference localDigit prior)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}

namespace Flat
variable {x : Sheet F P} {xs : List Nat} {T : TensorBlocks.Table}
open ParityShieldPort (depth)

variable {a : Expr} {c D : Nat}

structure Clean (old h : Mem b) : Prop where
  other : old .digit=h .digit
  grid : ∀ p : Nat,Small b p → p≠1 → ∀ i j,get old .gram p i j=get h .gram p i j

theorem Clean.refl : Clean old old := ⟨rfl,fun _ _ _ _ _=>rfl⟩
theorem Clean.trans {h' : Mem b} (p : Clean old h) (q : Clean h h') : Clean old h' :=
  ⟨p.other.trans q.other,fun i si ne l z=>(p.grid i si ne l z).trans (q.grid i si ne l z)⟩

theorem writing (h : Mem b) (i j : Nat) (z : Int) : Clean h (put h .gram 1 i j z) := by
  refine ⟨?_,?_⟩
  · funext x y v;simp [put]
  intro p sm e u v
  simp [get,put,idx_eq sm,e]

theorem Clean.data (q : Clean old h) (s : Small b 66) (p : Index old w xs dir r) :
    Index h w xs dir r := by
  refine ⟨p.dim,?_,?_,?_,?_,?_⟩
  · intro;intro;rw [←q.grid 2 (s.down (by decide)) (by decide)];exact p.lhs _ ‹_›
  · intro;intro;rw [←q.grid 2 (s.down (by decide)) (by decide)];exact p.rhs _ ‹_›
  · intro;intro;rw [←q.grid 2 (s.down (by decide)) (by decide)];exact p.tipAt _ ‹_›
  · intro;intro;rw [←q.grid 3 (s.down (by decide)) (by decide)];exact p.ptr _ ‹_›
  intro;intro;intro;intro;rw [←q.grid 4 (s.down (by decide)) (by decide)];exact p.mask _ ‹_› _ ‹_›

theorem Clean.keep (q : Clean old h) (v : Has sc old n i X) : Has sc h n i X := by
  obtain ⟨α,z,e⟩ := v.present
  refine ⟨α,⟨z.addr,?_,z.bound⟩,e⟩
  intro j mj;rw [←q.grid 0 small_zero (by decide)];exact z.read _ mj

def Kept (old h : Mem b) (t : Nat) :=
  ∀{d i j : Nat} {s : Int},d<t → Op old d i j s → Op h d i j s

def Reader (ρ : Env b) (h : Mem b) (a : Expr) (k D : Nat) :=
  ∀y,Clean h y → Eval y ρ a k D

theorem put3 {dst l u sg : Expr} {a₁ a₂ a₃ : Nat} (p : At ρ r c t)
    (a : Reader ρ h dst k a₁) (x : Eval h ρ l i a₂) (y : ∀g,Clean h g → ∃ q,Eval g ρ u j q ∧ q≤a₃)
    (e : ∀ g : Mem b,Eval g ρ sg s 1)
    (sk : Small b k) (si : Small b i) (sj : Small b j) (pm : s=1∨s= -1) :
    ∃ h' q,Exec h ρ (triple dst l u sg) h' q ∧ Clean h h' ∧
      Kept h h' k ∧ Op h' k i j s ∧ q≤3*a₁+a₂+a₃+12 := by
  let h₁ := put h .gram 1 k 0 i
  let h₂ := put h₁ .gram 1 k 1 j
  let h₃ := put h₂ .gram 1 k 2 s
  have clean : Clean h h₁ := writing _ _ _ _
  have next : Clean h h₂ := clean.trans (writing _ _ _ _)
  have s₁ : Small b 1 := p.space.down (by decide)
  have s₂ : Small b 2 := p.space.down (by decide)
  have ss : Fits b s := p.fits (by omega)
  have exec₁ : Exec h ρ (.store .gram (.reg .labels) dst .zero l) h₁ (1+a₁+1+a₂+1) :=
    .store (var_read p.one) (a h .refl) zero_read x
  obtain ⟨q,ey,fy⟩ := y h₁ clean
  have exec₂ : Exec h₁ ρ (.store .gram (.reg .labels) dst (.reg .labels) u) h₂ (1+a₁+1+q+1) :=
    .store (var_read p.one) (a h₁ clean) (var_read p.one) ey
  have exec₃ : Exec h₂ ρ (.store .gram (.reg .labels) dst two sg) h₃ (1+a₁+3+1+1) :=
    .store (var_read p.one) (a h₂ next) p.two (e h₂)
  refine ⟨_,_,.both exec₁ (.both exec₂ exec₃),next.trans (writing _ _ _ _),?_,?_,by omega⟩
  · intro d i' j' s' lt op
    have ne : d≠k := by omega
    have untouched (d' : Nat) : get h₃ .gram 1 d d'=get h .gram 1 d d' := by
      simp [get,h₃,h₂,h₁,put,idx_eq op.base,ne]
    exact ⟨op.base,(untouched _).trans op.left,(untouched _).trans op.right,
      (untouched _).trans op.op,op.pm⟩
  refine ⟨sk,?_,?_,written s₁ sk s₂ ss,pm⟩
  · unfold h₃ h₂
    rw [read_put _ _ _ s₁ sk small_zero _ _ _ ss,ite_eq_right (by simp)]
    rw [read_put _ _ _ s₁ sk small_zero _ _ _ (nat_fits sj),ite_eq_right (by simp)]
    exact written s₁ sk small_zero (nat_fits si)
  unfold h₃
  rw [read_put _ _ _ s₁ sk s₁ _ _ _ ss,ite_eq_right (by simp)]
  exact written s₁ sk s₁ (nat_fits sj)

abbrev LinksAt (h : Mem b) (w : Books P) (dir : Nat→Nat) (r t : Nat) :=
  Op h (r+2*t) (dir (w.link (key w t)).1) (dir (w.link (key w t)).2) 1
abbrev RollAt (h : Mem b) (w : Books P) (r t : Nat) :=
  Op h (r+2*t+1) (top r w (tip w (key w t)) t) (r+2*t) 1
abbrev LeafAt (h : Mem b) (w : Books P) (xs : List Nat) (dir : Nat→Nat) (r t : Nat) :=
  Op h (r+2*w.cs.length+t) (dir (atAxis xs t)) (top r w (atAxis xs t) w.cs.length) (-1)

theorem write_cut (ok : Ready sc u x) (p : At ρ r x.book.cs.length t)
    (data : Index h x.book (axes x) dir r)
    (pos : 0<r) (space : Small b (r+2*x.book.cs.length)) (lt : t<x.book.cs.length) :
    ∃ h' q,Exec h ρ writeCut h' q ∧ Clean h h' ∧ Kept h h' (r+2*t) ∧
      LinksAt h' x.book dir r t ∧ RollAt h' x.book r t ∧ q≤100+30*x.book.cs.length := by
  let w := x.book
  let j := key w t
  have mk : j∈w.cs := key_mem lt
  have net := ok.state.mounted.st.escrow.toNetwork
  have scope := net.axes mk
  have fit (i : Nat) (mi : i∈axes x) : Small b (dir i) := space.down (by have := data.dim i mi;omega)
  have sk : Small b (r+2*t) := space.down (by omega)
  have left : Eval h ρ (fromLink .zero) (dir (w.link j).1) 6 := by
    rw [←data.lhs _ lt];exact .load p.two (var_read p.idx) zero_read
  have right (g : Mem b) (cl : Clean h g) :
      ∃ q,Eval g ρ (fromLink (.reg .labels)) (dir (w.link j).2) q ∧ q≤6 := by
    rw [←(cl.data p.space data).rhs _ lt]
    exact ⟨6,.load p.two (var_read p.idx) (var_read p.one),Nat.le_refl _⟩
  obtain ⟨y,_,first,fr,kept,q,bq⟩ := put3 (dst:=base .old) (sg:=.reg .labels)
    p (fun _ _=>p.base p.idx sk) left right (fun _=>var_read p.one)
    sk (fit _ scope.1) (fit _ scope.2) (.inl rfl)
  have upd := fr.data p.space data
  have src : Source ρ y (fromLink two) (dir (tip w j)) 8 := by
    intro k z
    have temp := p.pass k z
    rw [←upd.tipAt _ lt]
    exact .load temp.two (var_read temp.idx) temp.two
  have live : tip w j∈axes x := by unfold tip;split <;>first | exact scope.1 | exact scope.2
  obtain ⟨_,parent,fee⟩ := climb_ok p upd pos space live src (var_read p.idx) (Nat.le_of_lt lt)
  have lim : Small b (r+2*t+1) := space.down (by omega)
  obtain ⟨z,_,second,fr₂,keep₂,c,bc⟩ := put3 (dst:=baseNext .old) (sg:=.reg .labels) (u:=base .old)
    p (fun _ _=>p.next p.idx lim) parent (fun _ _=>⟨7,p.base p.idx sk,Nat.le_refl 7⟩)
    (fun _=>var_read p.one) lim (sk.down (Nat.le_of_lt (bounded pos _ _))) sk (.inl rfl)
  refine ⟨z,_,.both first second,fr.trans fr₂,?_,keep₂ (by omega) q,c,by omega⟩
  exact fun le v=>keep₂ (by omega) (kept le v)

theorem write_leaf (p : At ρ r w.cs.length t) (data : Index h w xs dir r)
    (pos : 0<r) (space : Small b (r+steps w xs)) (lt : t<xs.length) :
    ∃ h' q,Exec h ρ writeAxis h' q ∧ Clean h h' ∧ Kept h h' (r+2*w.cs.length+t) ∧
      LeafAt h' w xs dir r t ∧ q≤100+30*w.cs.length := by
  unfold steps at space
  have sw : Small b (r+2*w.cs.length) := space.down (by omega)
  have sk : Small b (r+2*w.cs.length+t) := space.down (by omega)
  have left : Eval h ρ fromLeaf (dir (atAxis xs t)) 8 := by
    rw [←data.ptr _ lt];exact .load p.three (var_read p.idx) zero_read
  have right (g : Mem b) (cl : Clean h g) :
      ∃ q,Eval g ρ (climb fromLeaf (.reg .tj)) (top r w (atAxis xs t) w.cs.length) q ∧
        q≤4+(8+22)*w.cs.length := by
    have upd := cl.data p.space data
    have src : Source ρ g fromLeaf (dir (atAxis xs t)) 8 := by
      intro k z
      have tmp := p.pass k z
      rw [←upd.ptr _ lt];exact .load tmp.three (var_read tmp.idx) zero_read
    exact climb_ok p upd pos sw (axis_mem lt) src (var_read p.cuts) (Nat.le_refl _)
  have fit : Small b (dir (atAxis xs t)) := sw.down (by have := data.dim _ (axis_mem lt);omega)
  obtain ⟨_,_,ev,fr,kept,o,bound⟩ := put3 (dst:=rootAt) (sg:=.reg .scale)
    p (fun _ _=>p.rootAt sk) left right (fun _=>var_read p.neg)
    sk fit (sw.down (Nat.le_of_lt (bounded pos _ _))) (.inr rfl)
  exact ⟨_,_,ev,fr,kept,o,by omega⟩

#print axioms write_leaf
#print axioms write_cut
end Flat
end WordRAM.Native.Low32
