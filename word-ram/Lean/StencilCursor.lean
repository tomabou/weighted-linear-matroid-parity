import StencilDirectory
import StencilBump
import StencilCarry
import StencilDump
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One complete descriptor-installation step. Registers 11..19 hold
the nine source words and register 20 follows the cache. The row starts
advance by unary counts; the column digits advance by StencilCarry. -/
namespace StencilCursor
open Lean.Grind StencilCode StencilDirectory ParityMachine
open RollCode (Tape setI)
variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {p : Layout} {i T : Nat}

structure Cursor (p : Layout) (T i : Nat) (x : Tape F) : Prop where
  dim : x.ix 1=p.N
  width : x.ix 5=p.w
  tag : x.ix 8=T+i
  ptr : x.ix 10=desc p i
  u : x.ix 11=urow p i
  lc : x.ix 12=p.l+i
  base : x.ix 13=row p i
  lp : x.ix 14=p.L+i
  rc : x.ix 15=p.r+i
  v : x.ix 16=p.V+i
  rp : x.ix 17=p.R+i
  quotient : x.ix 18=i/p.w
  remainder : x.ix 19=i%p.w
  cache : x.ix 20=p.C+i
  index : x.ix 21=i

def move : List Atom := [.inc 8,.inc 12,.inc 14,.inc 15,.inc 16,.inc 17,.inc 20,.inc 21]
def bump := ((StencilCarry.cmd ;;ₜ StencilBump.cmd 11 5) ;;ₜ StencilBump.cmd 13 1) ;;ₜ block move
def cmd := StencilDump.cmd ;;ₜ bump
def cost (p : Layout) := 28+((9+StencilBump.fee p.w)+StencilBump.fee p.N+8)

def clean (k : Nat) := k<7 ∨ k=9 ∨ 22≤k

omit [DecidableEq F] in
theorem advance (x : Tape F) :
    let y := after x move
    (∀ k, k=8 ∨ k=12 ∨ (14≤k ∧ k≤17) ∨ k=20 ∨ k=21 → y.ix k=x.ix k+1) ∧
    (∀ k, k≠8 → k≠12 → (k<14 ∨ 17<k) → k≠20 → k≠21 → y.ix k=x.ix k) := by
  dsimp only
  constructor
  · intro k hk
    have split : k=8 ∨ k=12 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=20 ∨ k=21 := by omega
    rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  intro k a b c d e
  simp [move,after,act,setI,put,a,b,show k≠14 by omega,show k≠15 by omega,
    show k≠16 by omega,show k≠17 by omega,d,e]

structure Emitted (p : Layout) (T i : Nat) (x y : Tape F) : Prop where
  cursor : Cursor p T (i+1) y
  mem : y.mem=x.mem
  label : y.ix (T+i)=desc p i
  node : Node p y i
  stable : ∀ k, clean k → k≠T+i → k≠p.C+i →
      (k<desc p i ∨ desc p i+9≤k) → y.ix k=x.ix k

theorem run (pos : 0<p.w) (low : 22≤T) (tag : T+i<desc p i)
    (sep : desc p i+9≤p.C+i) (h : Cursor p T i x) :
    ∃ y, Runs cmd x y (cost p) ∧ Emitted p T i x y := by
  have tx := h.tag
  have dx := h.ptr
  have cx := h.cache
  obtain ⟨a,g,r⟩ := StencilDump.run (x:=x) ⟨by omega,by omega,by omega⟩
  have old (k : Nat) (hk : k<22) (n7 : k≠7) (n10 : k≠10) : a.ix k=x.ix k :=
    r.stable k n7 n10 (by omega) (by omega) (by omega)
  obtain ⟨b,e,s⟩ := StencilCarry.run pos ((old _ (by decide) (by decide) (by decide)).trans h.width)
    ((old _ (by decide) (by decide) (by decide)).trans h.quotient)
    ((old _ (by decide) (by decide) (by decide)).trans h.remainder)
  have dim : b.ix 1=p.N := (s.fixed _ (by decide) (by decide) (by decide)).trans
    ((old _ (by decide) (by decide) (by decide)).trans h.dim)
  have width : b.ix 5=p.w := (s.fixed _ (by decide) (by decide) (by decide)).trans
    ((old _ (by decide) (by decide) (by decide)).trans h.width)
  obtain ⟨c,f,u⟩ := StencilBump.run (by decide : 11≠7) (by decide) (by decide) width
  obtain ⟨d,l,v⟩ := StencilBump.run (by decide : 13≠7) (by decide : 1≠7) (by decide)
    ((u.fixed _ (by decide) (by decide)).trans dim)
  let y := after d move
  obtain ⟨plus,same⟩ := advance d
  have unchanged (k : Nat) (n7 : k≠7) (n11 : k≠11) (n13 : k≠13) (n18 : k≠18) (n19 : k≠19) :
      d.ix k=a.ix k :=
    (v.fixed _ n7 n13).trans ((u.fixed _ n7 n11).trans (s.fixed _ n7 n18 n19))
  have cleanStay (k : Nat) (safe : clean k) : y.ix k=a.ix k := by
    unfold clean at safe
    exact (same _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (unchanged k (by omega) (by omega) (by omega) (by omega) (by omega))
  have high (k : Nat) (hk : 22≤k) := cleanStay k (Or.inr (Or.inr hk))
  have inc (k : Nat) (hk : k=8 ∨ k=12 ∨ (14≤k ∧ k≤17) ∨ k=20 ∨ k=21) :
      y.ix k=x.ix k+1 := by
    exact (plus k hk).trans (congrArg (·+1) ((unchanged k (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans (old k (by omega) (by omega) (by omega))))
  have node (k : Nat) (hk : k<9) : y.ix (desc p i+k)=x.ix (11+k) := by
    rw [high _ (by omega),←dx,r.value k hk]
  have cursor : Cursor p T (i+1) y := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [cleanStay _ (by unfold clean;omega),old _ (by decide) (by decide) (by decide),h.dim]
    · rw [cleanStay _ (by unfold clean;omega),old _ (by decide) (by decide) (by decide),h.width]
    · rw [inc _ (by omega),tx,Nat.add_assoc]
    · rw [show y.ix 10=d.ix 10 from same _ (by omega) (by omega) (by omega) (by omega) (by omega),
        unchanged _ (by omega) (by omega) (by omega) (by omega) (by omega),r.ptr,dx]
      unfold desc;omega
    · rw [show y.ix 11=d.ix 11 from same _ (by omega) (by omega) (by omega) (by omega) (by omega),
        v.fixed _ (by decide) (by decide),u.value,s.fixed _ (by decide) (by decide) (by decide),
        old _ (by decide) (by decide) (by decide),h.u]
      unfold urow;rw [Nat.succ_mul,Nat.add_assoc]
    · rw [inc _ (by omega),h.lc,Nat.add_assoc]
    · rw [show y.ix 13=d.ix 13 from same _ (by omega) (by omega) (by omega) (by omega) (by omega),
        v.value,u.fixed _ (by decide) (by decide),s.fixed _ (by decide) (by decide) (by decide),
        old _ (by decide) (by decide) (by decide),h.base]
      unfold row;rw [Nat.succ_mul,Nat.add_assoc]
    · rw [inc _ (by omega),h.lp,Nat.add_assoc]
    · rw [inc _ (by omega),h.rc,Nat.add_assoc]
    · rw [inc _ (by omega),h.v,Nat.add_assoc]
    · rw [inc _ (by omega),h.rp,Nat.add_assoc]
    · rw [show y.ix 18=d.ix 18 from same _ (by omega) (by omega) (by omega) (by omega) (by omega),
        v.fixed _ (by decide) (by decide),u.fixed _ (by decide) (by decide),s.q]
    · rw [show y.ix 19=d.ix 19 from same _ (by omega) (by omega) (by omega) (by omega) (by omega),
        v.fixed _ (by decide) (by decide),u.fixed _ (by decide) (by decide),s.r]
    · rw [inc _ (by omega),h.cache,Nat.add_assoc]
    rw [inc _ (by omega),h.index]
  refine ⟨y,g.seq (((e.seq f).seq l).seq (straight d move)),cursor,
    v.mem.trans (u.mem.trans (s.mem.trans r.mem)),?_,?_,?_⟩
  · rw [high _ (by omega),←tx,r.label,dx]
  · exact ⟨(node 0 (by decide)).trans h.u,(node 1 (by decide)).trans h.lc,
      (node 2 (by decide)).trans h.base,(node 3 (by decide)).trans h.lp,
      (node 4 (by decide)).trans h.rc,(node 5 (by decide)).trans h.v,
      (node 6 (by decide)).trans h.rp,(node 7 (by decide)).trans h.quotient,
      (node 8 (by decide)).trans h.remainder,
      by rw [high _ (by omega),←cx,r.cache,dx]⟩
  intro k ok n1 n2 n3
  rw [cleanStay _ ok]
  unfold clean at ok
  exact r.stable k (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms advance
#print axioms run
end StencilCursor
