import WordFieldRosterIndices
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

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}


structure Shield (h g : Mem b) : Prop where
  data : ∀a,Small b a→∀j k,Small b k→a≠14→a≠5 ∨ k≠9→get g .gram a j k=get h .gram a j k
  other : ∀a,a≠.gram→g a=h a

theorem Panel.hide (z : Panel h g l) : Shield h g := by
  refine ⟨?_,z.other⟩
  intro a ha j k _ ne _
  have small : Small b (idx b j).val:=(idx b j).isLt
  have eq : idx b (idx b j).val=idx b j:=Fin.ext (idx_eq small)
  simpa only [get,eq] using z.data _ ha _ small (.inl ne) k

theorem mask (z : Same h g 5 9 1) : Shield h g :=
  ⟨fun _ ha j k hk _ ne=>z.gr _ ha j k hk (by omega),z.other⟩

theorem Shield.trans (a : Shield old h) (b : Shield h g) : Shield old g :=
  ⟨fun _ u j k v p q=>(b.data _ u j k v p q).trans (a.data _ u j k v p q),
   fun _ n=>(b.other _ n).trans (a.other _ n)⟩

theorem Shield.index (z : Shield h g) (a : Const ρ)
    (src : Flat.Index h w L Ingest.dir r) (sz : Small b r) :
    Flat.Index g w L Ingest.dir r := by
  refine ⟨src.dim,?_,?_,?_,?_,?_⟩
  · intro j m;rw [z.data _ (a.space.down (by decide)) _ _ small_zero (by decide)
      (.inl (by decide))];exact src.lhs j m
  · intro j m;rw [z.data _ (a.space.down (by decide)) _ _ (a.space.down (by decide)) (by decide)
      (.inl (by decide))];exact src.rhs j m
  · intro j m;rw [z.data _ (a.space.down (by decide)) _ _ (a.space.down (by decide)) (by decide)
      (.inl (by decide))];exact src.tipAt j m
  · intro j m;rw [z.data _ (a.space.down (by decide)) _ _ small_zero (by decide)
      (.inl (by decide))];exact src.ptr j m
  intro j m i mi
  rw [z.data _ (a.space.down (by decide)) _ _ (sz.down (Nat.le_of_lt (src.dim i mi))) (by decide)
    (.inl (by decide))]
  exact src.mask j m i mi

structure State (h : Mem b) (rows cols cuts : List Nat) : Prop where
  left : From h 0 rows
  right : From h 1 cols
  keys : From h 2 cuts
  count : get h .gram 5 0 9=cuts.length

def prepare : Cmd := .both (copy 0 (.reg .ti) (fetch .zero))
  (.both (copy 1 (.reg .tj) (fetch (.reg .blk)))
    (.both bootKeys (.store .gram (lit 5) .zero (lit 9) (.reg .inner))))

theorem start (a : Const ρ) (src : Flat.Index h w ((B++xs)++(L++ys)) Ingest.dir r)
    (sz : Small b r) (room : Small b (B.length+xs.length+L.length))
    (rows : atReg ρ .ti B.length) (cols : atReg ρ .tj L.length)
    (off : atReg ρ .blk (B++xs).length) (cuts : atReg ρ .inner n) :
    ∃g fee, Exec h ρ prepare g fee ∧ fee≤50+60*(B.length+L.length+n) ∧
      Shield h g ∧ State g B L (List.range n) := by
  obtain ⟨g,x,s,r⟩:=indices a (l:=0) (by decide) src sz (xs:=B) (i:=0) (by
    intro j m
    rw [Nat.zero_add,List.getElem?_append_left (show j<(B++xs).length by simp;omega),
      List.getElem?_append_left m]) (room.down (by omega)) (var_read rows)
      (e₁:=.zero) (p:=1) (fun _ _ _=>zero_read)
  obtain ⟨g',y,t,c⟩:=indices a (l:=1) (by decide) (s.hide.index a src sz) sz (xs:=L)
      (i:=(B++xs).length) (by
    intro j m
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left m])
      (room.down (by rw [List.length_append];omega)) (var_read cols)
      (e₁:=.reg .blk) (p:=1) (fun _ _ _=>var_read (show atReg _ .blk _ from off))
  obtain ⟨g'',u,v,z⟩:=initial a cuts g'
  let Y:=put g'' .gram 5 0 9 n
  have close : Exec g'' ρ (.store .gram (lit 5) .zero (lit 9) (.reg .inner)) Y
      (11+1+19+1+1):=.store (a.literal _ (by decide)) zero_read (a.literal _ (by decide))
        (var_read cuts)
  have keep : Same g'' Y 5 9 1:=Same.id.add (i:=0) (by decide) _
  have fromY {d : Nat} {A : List Nat} (p : From g'' d A) (s : Small b A.length) :
      From Y d A:=fun _ m=>(keep.gr _ (a.space.down (by decide)) _ _ (s.down (Nat.le_of_lt m))
        (.inl (by decide))).trans (p _ m)
  refine ⟨_,_,.both x (.both y (.both u close)),by omega,
    s.hide.trans (t.hide.trans (v.hide.trans (mask keep))),
    fromY (v.keep a (by decide) (by decide) (t.keep a (by decide) (by decide) r)) rows.small,
    fromY (v.keep a (by decide) (by decide) c) cols.small,fromY z (by rw [List.length_range];exact cuts.small),?_⟩
  rw [List.length_range]
  exact written (a.space.down (by decide)) small_zero (a.space.down (by decide)) (nat_fits cuts.small)

#print axioms start
end Roster.Journal
end Salary
end WordRAM.Native.Low32
