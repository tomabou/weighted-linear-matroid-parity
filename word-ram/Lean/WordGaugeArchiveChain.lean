import WordGaugeArchiveRun
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Archive
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Packed (previous high back)
open WordOrbit.Address (axes)
open PortBill (physical)
open Ingest (Grid Same addr Config)
open Flat (baseBook fromAxis fromCut)
variable {c : Cursor sc u} {B H : File b} {L₀ : Nat→Nat→Int} {K R₀ w₀ : Nat}
variable {xs ys : List Nat}


def tail (c : Cursor sc u) (n : Nat) := (List.range n).reverse.map (fromCut c)
def count (c : Cursor sc u) := (baseBook c).cs.length
theorem whole (c : Cursor sc u) : tail c (count c)=(baseBook c).cs.reverse := by
  have l:(after c).book.cs.length=count c:=List.length_map _
  rw [tail,←l,←(WordOrbit.Packed.renew c).1,List.map_reverse]
  change (((baseBook c).cs.map (Compact.cut (baseBook c)).put).map (Compact.cut (baseBook c)).get).reverse=_
  simp [List.map_map,Function.comp_def,Compact.Alias.decode]

theorem succTail : tail c (j+1) = fromCut c j :: tail c j := by
  simp [tail,List.range_succ]

structure Chain (h : Mem b) (N : Nat) (c : Cursor sc u) (xs : List Nat) (n : Nat) : Prop where
  order : (baseBook c).cs.reverse=xs++tail c n
  limit : n≤count c
  fit : Small b (count c)
  pending : ∀j<n, Stationary h N c j
  done : ∀j<count c,n≤j→∀i<N,Annotated h c j i
  vis : ∀i<N,Visible h c xs i

theorem Chain.begin (re : Reach T sc u (after c)) (vis : ∀i<N, Visible h c [] i)
    (active : Present h N (axes (after c)))
    (idx : Flat.Index h (after c).book (axes (after c)) dir (N+1))
    (prior : Grid h 16 1 (count c) (size c) (startAt c)) (sm : Small b (count c)) :
    Chain h N c [] (count c) := by
  refine ⟨(whole c).symm,Nat.le_refl _,sm,?_,fun _ l m=>by omega,vis⟩
  intro j mj
  obtain ⟨a,b,e⟩:=List.append_of_mem (show j∈(List.range (count c)).reverse from
    List.mem_reverse.mpr (List.mem_range.mpr mj))
  have h := (whole c).symm
  rw [tail,e,List.map_append,List.map_cons] at h
  exact stationary re ⟨h,mj⟩ active idx prior

theorem Chain.orderNow (s : Chain h N c xs (j+1)) : prefixOK c xs j (tail c j) :=
  ⟨s.order.trans (by rw [succTail]),s.limit⟩

theorem Chain.finish (s : Chain h N c xs 0) : Record.Data h N (after c) := by
  intro j mj
  rw [(WordOrbit.Packed.renew c).1,List.mem_range,show (after c).book.cs.length=count c from List.length_map _] at mj
  exact s.done j mj (Nat.zero_le _)

theorem Chain.step (s : Chain file.main N c xs (j+1))
    (a : Const file.env) (len : atReg file.env .terms N) (slot : atReg file.env .ti j)
    (pick : atReg file.env .tj (winner c xs j))
    (code : Native.fetch prog σ=.execute false archiveCmd) :
    ∃z n,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩) n ∧
      n≤5+600*N ∧ Delta file.main z j ∧ Chain z N c (xs++[fromCut c j]) j := by
  obtain ⟨z,n,run,lim,d,v,f⟩:=native s.orderNow (s.pending j (by omega)) s.vis a len slot pick code
  refine ⟨z,n,run,lim,d,?_,Nat.le_of_succ_le s.limit,s.fit,?_,?_,v⟩
  · rw [s.order,succTail,List.append_assoc,List.singleton_append]
  · intro k mk
    have sk:Small b k:=s.fit.down (by have := s.limit;omega)
    have y:=s.pending k (by omega)
    have e (p : Nat) (l:p≤16) (ne:p≠15) (t : Nat) (st : Small b t) (f : p≠8 ∨ t≠20):=
      d.gr p (a.space.down (by omega)) t st (.inl ne) f
    exact ⟨fun _ m=>(e 8 (by decide) (by decide) _ (a.space.down (by decide)) (.inr (by decide)) _).trans
        (y.live _ m),
      (e 2 (by decide) (by decide) _ sk (.inl (by decide)) _).trans y.apex,
      fun _ m=>(e 4 (by decide) (by decide) _ sk (.inl (by decide)) _).trans (y.mask _ m),
      fun _ m=>(e 16 (by decide) (by decide) _ sk (.inl (by decide)) _).trans (y.before _ m),y.scope⟩
  intro k mk l i mi
  rcases Nat.eq_or_lt_of_le l with rfl|lt
  · exact f i mi
  exact (d.gr _ (a.space.down (by decide)) _ (s.fit.down (by omega))
    (.inr (Nat.ne_of_lt lt).symm) (.inl (by decide)) _).trans (s.done _ mk lt _ mi)

#print axioms Chain.step
end Archive

end Tint
end WordRAM.Native.Low32.Chrono
