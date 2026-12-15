import WordFieldReturnMask
import WordGaugeDeckContactFrame
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size


namespace Inactive


def All (h:Mem b) (N:Nat) (w:Books P):Prop := ∀k<N,
  get h .gram 2 k 0=((w.link k).1:Int)+1 ∧ get h .gram 2 k 1=((w.link k).2:Int)+1

def Bound (N:Nat) (w:Books P):Prop := ∀k<N,(w.link k).1<N ∧ (w.link k).2<N

theorem vacant (a d:Compact.Alias) (w:Books P) (no:k∉(Compact.ledger a d w).cs):
    (Compact.ledger a d w).link k=(0,0):=by
  have h:d.get k∉w.cs:=fun m=>no (List.mem_map.mpr ⟨_,m,d.encode _⟩)
  simp only [Compact.ledger,ite_eq_right h]

theorem empty (c:Cursor sc u) (no:k∉(after c).book.cs):(after c).book.link k=(0,0):=
  vacant (Compact.axis (span u) (Flat.baseBook c))
    (Compact.cut (Flat.baseBook c)) (Flat.baseBook c) no

theorem enough (legal:u.Legal) (re:Reach T sc u (after c)):Bound (physical u.n) (after c).book:=by
  intro k mk
  by_cases m:k∈(after c).book.cs
  · have f:=Alumni.fits legal re
    obtain ⟨i,j⟩:=re.authorized.1.state.mounted.st.escrow.axes m
    exact ⟨Nat.lt_of_lt_of_le ((axis c).mp i) f,Nat.lt_of_lt_of_le ((axis c).mp j) f⟩
  rw [empty c m];exact ⟨Nat.zero_lt_of_lt mk,Nat.zero_lt_of_lt mk⟩

structure Keep (h y:Mem b) (m:Nat) : Prop extends Blank h y 2 where
  early:∀i<m,∀j,get y .gram 2 i j=get h .gram 2 i j

theorem Keep.more (f:Keep old h m) (a:Frame h out 2 k) (s:Small b 2)
    (sz:Small b k) (lt:m≤k):Keep old out m:=
  ⟨⟨fun p sp ne i j=>((erasedFrame a).gr p sp ne i j).trans (f.gr p sp ne i j),
    fun p ne=>(a.other p ne).trans (f.other p ne)⟩,
    fun i mi j=>(a.gr 2 s i (sz.down (by omega)) (.inr (by omega)) j).trans (f.early _ mi _)⟩

def addr:=Expr.add Marker.countE (.reg .inner)
def pair:=Cmd.both (.store .gram (lit 2) addr .zero (.reg .labels))
                    (.store .gram (lit 2) addr (.reg .labels) (.reg .labels))
def paint:=Cmd.loop .inner (.add (.reg .terms) (.mul (.reg .scale) Marker.countE)) pair

theorem cell (a:Const ρ) (i₀:atReg ρ .inner i)
    (key:get h .gram 5 0 9=m) (sm:Small b (m+i)):
    ∃y,Exec h ρ pair y (42+42) ∧ Frame h y 2 (m+i) ∧
      get y .gram 2 (m+i) 0=1 ∧ get y .gram 2 (m+i) 1=1:=by
  have two:Small b 2:=a.space.down (by decide)
  have one:Small b 1:=a.space.down (by decide)
  have computeAddr (g:Mem b) (e:Frame h g 2 (m+i)) : Eval g ρ addr (m+i:Nat) 34:=by
    have v:Eval g ρ Marker.countE m 32:=by
      rw [←key,←(erasedFrame e).gr 5 (a.space.down (by decide)) (by decide)]
      exact .load (a.literal _ (by decide)) zero_read (a.literal _ (by decide))
    rw [Nat.cast_add]
    exact .add v (var_read i₀) (by rw [←Nat.cast_add];exact nat_fits sm)
  let g:=put h .gram 2 (m+i) 0 1
  have e:Frame h g 2 (m+i):=Frame.id.put 0 1
  refine ⟨_,.both (.store (a.literal _ (by decide)) (computeAddr h .id) zero_read (var_read a.one))
    (.store (a.literal _ (by decide)) (computeAddr g e) (var_read a.one) (var_read a.one)),
    e.put 1 1,?_,WordRAM.written two sm one a.one.fit⟩
  rw [read_put _ _ _ two sm small_zero _ _ _ a.one.fit,ite_eq_right (by simp)]
  exact WordRAM.written two sm small_zero a.one.fit

#print axioms enough
#print axioms cell

structure Done (old h:Mem b) (m j:Nat) : Prop extends Keep old h m where
  later:∀i<j,get h .gram 2 (m+i) 0=1 ∧ get h .gram 2 (m+i) 1=1

theorem draw (a:Const ρ) (n₀:atReg ρ .terms N) (num:get h .gram 5 0 9=m)
    (le:m≤N):
    ∃y,Exec h ρ paint y (39+(N-m)*87) ∧ Done h y m (N-m):=by
  have numE:Eval h ρ Marker.countE m 32:=by
    rw [←num];exact .load (a.literal _ (by decide)) zero_read (a.literal _ (by decide))
  have nk:Eval h ρ (.add (.reg .terms) (.mul (.reg .scale) Marker.countE)) (N-m:Nat) 36:=by
    rw [show ((N-m:Nat):Int)=(N:Int)+(-1)*(m:Int) by omega]
    have sz:=n₀.fit
    refine Eval.add (var_read n₀) (.mul (var_read a.neg) numE (by unfold Fits at sz ⊢;omega)) ?_
    unfold Fits at sz ⊢;omega
  have iter (l:Nat) (lt:l≤N-m):
      ∃g,Steps h ρ .inner pair l g (1+l*87) ∧ Done h g m l:=by
    induction l with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact ⟨h,.start,⟨⟨⟨fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩,fun _ _ _=>rfl⟩,fun _ i=>by omega⟩⟩
    | succ l ih =>
      obtain ⟨g,run,prev⟩:=ih (by omega)
      have len:Small b l:=n₀.small.down (by omega)
      have z:Small b (m+l):=n₀.small.down (by omega)
      have cn:Const (bind ρ .inner l):=⟨a.one,a.neg,a.space⟩
      have i₀:atReg (bind ρ .inner l) .inner l:=decode (nat_fits len)
      have key: get g .gram 5 0 9=m:=(prev.gr 5 (a.space.down (by decide)) (by decide) _ _).trans num
      obtain ⟨w,op,f,p⟩:=cell cn i₀ key z
      have two:Small b 2:=a.space.down (by decide)
      rw [Nat.succ_mul,show 1+(l*87+87)=1+l*87+(42+42)+3 by omega]
      refine ⟨w,.step run len op,prev.toKeep.more f two z (by omega),?_⟩
      intro i mi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mi) with e|rfl
      · have eq:=f.gr 2 two (m+i) (z.down (by omega)) (.inr (by omega))
        rw [eq,eq];exact prev.later _ e
      exact p
  obtain ⟨y,v,r⟩:=iter (N-m) (by omega)
  rw [show 39+(N-m)*87=36+(1+(N-m)*87)+2 by omega]
  exact ⟨_,.loop nk v,r⟩

theorem all (ok:Index h N (after c).book) (le:(after c).book.cs.length≤N)
    (out:Done h old (after c).book.cs.length (N-(after c).book.cs.length)):
    All old N (after c).book:=by
  intro k mk
  by_cases p:k∈(after c).book.cs
  · have l:k<(after c).book.cs.length:=by rw [cs];exact (cuts c).mp p
    rw [out.early _ l,out.early _ l,ok.first _ p,ok.last _ p]
    simp [dir]
  have low:(after c).book.cs.length≤k:=by rw [cs];exact Nat.le_of_not_gt (fun e=>p ((cuts c).mpr e))
  have q:=out.later (k-(after c).book.cs.length) (by omega)
  rw [Nat.add_sub_of_le low] at q
  rw [empty c p]
  simpa using q

#print axioms draw
#print axioms all

end Inactive
end Tint.Return
end WordRAM.Native.Low32.Chrono
