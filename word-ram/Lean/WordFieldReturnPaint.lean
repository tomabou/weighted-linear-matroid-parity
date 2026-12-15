import WordFieldReturnGather
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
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

open WordOrbit.Address (initial)
open Decode (side table Data Pad)
open Flat (atAxis)
variable {flag:Bool} {o:Nat}

open Salary.Roster.Journal (Placed Shield)
open Reentry (Chart)
open Bias.Pay (Current)

structure Hold (h out:Mem b) : Prop extends Clear h out where
  marks:∀p,Small b p→∀j,Small b j→p≠8 ∨ j<15→p≠5→p≠14→∀i,get out .gram p j i=get h .gram p j i

theorem Hold.change (s:Shield h out):Hold h out:=by
  refine ⟨Clear.fromS s,?_⟩
  intro p sp j _ _ a n i
  have t:=s.data p sp j (idx b i).val (idx b i).isLt n (.inl a)
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using t

structure HoldAll (h out:Mem b) : Prop extends Hold h out where
  cuts:∀p,Small b p→∀j,Small b j→p≠8 ∨ j<15→∀i,get out .gram p j i=get h .gram p j i

theorem HoldAll.read (r:HoldAll h out) (s:Placed h x) (sz:Small b 66):Placed out x:=
  ⟨fun _ m=>(r.cuts _ (sz.down (by decide)) _ small_zero (by decide) _).trans (s.left _ m),
   fun _ m=>(r.cuts _ (sz.down (by decide)) _ (sz.down (by decide)) (by decide) _).trans (s.right _ m),
   fun _ m=>(r.cuts _ (sz.down (by decide)) _ (sz.down (by decide)) (by decide) _).trans (s.keys _ m),
   (r.cuts _ (sz.down (by decide)) _ small_zero (by decide) _).trans s.count⟩

theorem hold18 (r:Frame h out 8 18):HoldAll h out:=
  ⟨⟨Clear.fromB (erasedFrame r) (.inr rfl),
     fun p sp j sj e _ _ i=>r.gr p sp j sj (by omega) i⟩,
    fun p sp j sj e i=>r.gr p sp j sj (by omega) i⟩

theorem holdUp (r:UpTo h out N):HoldAll h out:=by
  have e:∀p,Small b p→∀j,Small b j→p≠8 ∨ j<15→∀i,get out .gram p j i=get h .gram p j i:=
    fun p sp j sj e i=>r.gr p sp j sj i (by grind)
  refine ⟨⟨⟨?_,r.other⟩,fun _ x _ y k _ _=>e _ x _ y k⟩,e⟩
  intro p sp _ ne _ i j _
  have t:=e p sp (idx b i).val (idx b i).isLt (.inl ne) j
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using t

theorem Flags.keep (s:Flags h N c) (a:Small b 66) (sk:Small b (C₀ c)) (r:Hold h out):
    Flags out N c:=by
  have w (j:Nat) (l:j<15):=r.marks 8 (a.down (by decide)) j (a.down (by omega)) (.inr l)
    (by decide) (by decide)
  have key (p:Nat) (k:Nat) (m:k∈(after c).book.cs) (t:p=2 ∨ p=7):=
    r.marks p (a.down (by omega)) k (sk.down (Nat.le_of_lt ((cuts c).mp m))) (.inl (by omega))
      (by omega) (by omega)
  refine ⟨s.toTrace.transfer r.toClear a,fun _ m=>(w 3 (by decide) _).trans (s.active _ m),
    fun _ m=>(w 0 (by decide) _).trans (s.pins _ m),?_,
    fun _ m=>(key 2 _ m (.inl rfl) _).trans (s.mask.first _ m),
    fun _ m=>(key 2 _ m (.inl rfl) _).trans (s.mask.last _ m),
    fun _ m _ l=>(key 7 _ m (.inr rfl) _).trans (s.mask.bits _ m _ l)⟩
  intro j m
  exact ⟨(w 12 (by decide) _).trans (s.rows j m).inv,(w 13 (by decide) _).trans (s.rows j m).fwd,
    (w 14 (by decide) _).trans (s.rows j m).row⟩

structure Found (h:Mem b) (N:Nat) (c:Cursor sc u) :Prop extends Flags h N c where
  seeded: Placed h (after c)
  stored: Marker.Stored h (after c).line

def markCode:=Cmd.both Salary.Roster.Journal.prepare Marker.mark
def markFee (N C:Nat):=100+150*N+500*C

theorem markAt (a:Const ρ) (s:Flags h N c)
    (len:atReg ρ .terms N) (num:atReg ρ .inner (C₀ c))
    (rows : atReg ρ .ti (after c).line.desk.shelf.B.length)
    (cols : atReg ρ .tj (after c).line.desk.shelf.N.length)
    (off : atReg ρ .blk (after c).line.desk.shelf.rows.length)
    (sz:Small b (N+1)) (bound:T₀ c≤N):
    ∃y q, Exec h ρ markCode y q ∧ q≤markFee N (C₀ c) ∧ Clear h y ∧ Found y N c:=by
  have lim:=Nat.le_trans (Nat.le_of_eq (total c)) bound
  simp only [axes,Shelf.axes,Shelf.rows,Shelf.cols,List.length_append] at lim
  obtain ⟨y,q,e,fee,sh,d⟩:=Salary.Roster.Journal.start a s.chart.idx sz (len.small.down (by omega)) rows cols off num
  rw [←cs c,←(WordOrbit.Packed.renew c).1] at d
  have ready:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have t:=s.keep a.space num.small (Hold.change sh)
  have v:Marker.Setup y N (after c).line (after c).book:=
    ⟨t.pins,t.mask,⟨d.count,d.keys⟩,fun _ m=>(ready.state.mounted.st.escrow.axes m).1,
     fun _ m=>Nat.lt_of_lt_of_le ((axis c).mp m) bound⟩
  obtain ⟨z,m,fr,st⟩:=Marker.all a len v ready
  have u:=hold18 fr
  refine ⟨_,_,.both e m,?_,(Clear.fromS sh).step u.toClear,
    t.keep a.space num.small u.toHold,u.read d a.space,st⟩
  unfold markFee;rw [cs];omega

def colorFee (N:Nat):=4+N*Station.form.rate
structure Output (h:Mem b) (N:Nat) (c:Cursor sc u):Prop extends Found h N c where
  model:Model h N (after c).line.desk
  current:Current h N (after c)

theorem colors (a:Const ρ) (s:Found h N c)
    (len:atReg ρ .terms N) (num:atReg ρ .inner (C₀ c))
    (g:atReg ρ .tj (grand u)) (bound:T₀ c≤N):
    ∃y q, Exec h ρ Station.form.op y q ∧ q≤colorFee N ∧ Clear h y ∧ Output y N c:=by
  have r:=(WordRelative.Source.cycle c).1.restart
  have v:Vault sc u (after c).line.desk.shelf (after c).book:=(Compact.ready r).force
  have p:=Station.afterPanel s.active s.pins s.stored s.rows s.record
    (fun _ m=>Nat.lt_of_lt_of_le ((axis c).mp m) bound)
  obtain ⟨y,⟨q,e,le⟩,fr,data⟩:=Tint.change a len (Station.supply p v r.present.even a len g
    (fun _ m=>num.small.down (Nat.le_of_lt ((cuts c).mp m))))
  have u':=holdUp fr
  have t:=s.toFlags.keep a.space num.small u'.toHold
  have st:Marker.Stored y (after c).line:=fun _ m=>
    (fr.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) _ (.inr (.inr (.inl (by decide))))).trans
      (s.stored _ m)
  refine ⟨_,_,e,le,u'.toClear,⟨t,u'.read s.seeded a.space,st⟩,⟨_,data,?_⟩,t.active,t.pins,st,?_⟩
  · intro i mi;unfold Station.assignedTags;rw [ite_eq_left mi];rfl
  intro i mi
  have k:=(data i (Nat.lt_of_lt_of_le ((axis c).mp mi) bound)).2.2
  unfold Station.assignedTags at k;rw [ite_eq_left mi] at k
  exact k

#print axioms colors
#print axioms markAt

end Tint.Return
end WordRAM.Native.Low32.Chrono

