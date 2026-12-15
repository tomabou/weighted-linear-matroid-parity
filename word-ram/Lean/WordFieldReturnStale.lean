import WordFieldContactCopyHistory
import WordGaugeDouble
import WordFieldReturnMask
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


namespace Inactive



open _root_.WordRAM.FieldCPU.ContactSeed.CopyMap (History)
variable {a:Ready sc u x} {bill:Bill} {D E:PortLedger.Record} {gate:Option (Birth F P)} {loss:Option Nat}

theorem latchOff (A:Desk F P) (c:Cutout) (t d:Nat) (no:k∉(w.folder A c t d).cs):
    (w.folder A c t d).link k=w.link k:=by
  unfold Books.folder at no ⊢
  cases it:A.s.before c with
  | none=>rfl
  | some r=>
    rw [it] at no
    have ne:k≠Desk.spare w.cs:=by
      intro e;subst k;exact no (List.mem_cons_self ..)
    exact ite_eq_right ne

theorem joinOff (s:Frontline F P) (i j t d:Nat) (no:k∉(w.fuse s i j t d).cs):
    (w.fuse s i j t d).link k=w.link k:=by
  unfold Books.fuse at no ⊢;dsimp only at no ⊢
  cases e:s.desk.route s.mark (s.desk.indexedFork i j) with
  | fuse=> rw [e] at no; exact latchOff _ _ _ _ no
  | swing | scrub=>rfl

theorem stale (p:Debit a D y E bill) : k∉y.book.cs → y.book.link k=x.book.link k:=by
  cases p.event with
  | edit =>
    change k∉(x.book.next x.line).cs → (x.book.next x.line).link k=x.book.link k
    unfold Books.next
    cases x.line.desk.meet with
    | none=>exact fun _=>rfl
    | some z=>exact joinOff _ _ _ _ _
  | join=>exact joinOff _ _ _ _ _
  | rise | pulse=>exact fun _=>rfl
  | @release δ l q t d j E closed _ _ _ _ _ _ old pay=>
    change k∉q.result.book.cs → q.result.book.link k=x.book.link k
    obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,cold,hot⟩:=old.split.detail
    cases spent:q.result.spent with
    | false=>rw [(cold spent).2.1];exact fun _=>rfl
    | true=>rw [(hot spent).2.2.2.2.1];exact latchOff _ _ _ _

theorem preserve (p:Debit a D y E bill) (his:History h x.book N)
    (lim:∀i∈axes y,i<N) (idx:Index out N y.book)
    (same:∀j<N,j∉y.book.cs → ∀k,get out .gram 2 j k=get h .gram 2 j k):
    History out y.book N:=by
  constructor
  · intro i mi
    by_cases m:i∈y.book.cs
    · simpa [dir] using idx.first _ m
    rw [stale p m,same i mi m];exact his.left _ mi
  · intro i mi
    by_cases m:i∈y.book.cs
    · simpa [dir] using idx.last _ m
    rw [stale p m,same i mi m];exact his.right _ mi
  intro i mi
  by_cases m:i∈y.book.cs
  · obtain ⟨l,r⟩:=p.after.state.mounted.st.escrow.axes m
    exact ⟨lim _ l,lim _ r⟩
  rw [stale p m];exact his.bound _ mi

theorem persist (p:Debit a D y E bill) (his:History h x.book N)
    (lim:∀i∈axes y,i<N) (idx:Index out N y.book) (sh:Small b 2) (sz:Small b N)
    (patch:Patch x.book y.book loss (some g)) (eff:Effects h out (slot x.book loss)):
    History out y.book N:=by
  apply preserve p his lim idx
  intro i mi no
  have ne:i≠slot x.book loss:=by
    intro e;subst i;apply no;rw [patch.order];exact List.mem_cons_self ..
  exact eff.gr 2 sh i (sz.down (Nat.le_of_lt mi)) (.inl (by decide)) (.inr ne)

theorem unborn (p:Debit a D y E bill) (his:History h x.book N)
    (lim:∀i∈axes y,i<N) (idx:Index h N x.book)
    (patch:Patch (F:=F) x.book y.book loss none):History h y.book N:=
  preserve p his lim (idx.drop patch) (fun _ _ _ _=>rfl)

#print axioms stale
#print axioms persist
#print axioms unborn

theorem unchanged (his:History h w N) (stable:∀i j,get out .gram 2 i j=get h .gram 2 i j):
    History out w N:=
  ⟨fun _ mi=>(stable _ _).trans (his.left _ mi),fun _ mi=>(stable _ _).trans (his.right _ mi),his.bound⟩

theorem direct (his:History h x.book N) (meet:x.line.desk.meet=some (i,j))
    (notFuse:x.line.desk.route x.line.mark (x.line.desk.indexedFork i j)≠.fuse)
    (sm:Small b 2) (high:∀j, Small b j → j≠8 → ∀x y,get out .gram j x y=get h .gram j x y):
    History out (x.next (x.line.joining i j)).book N:=by
  change History out (x.book.next x.line) N
  rw [Books.next,meet]
  simp only [Books.fuse]
  cases a:x.line.desk.route x.line.mark (x.line.desk.indexedFork i j) with
  | fuse=>exact False.elim (notFuse a)
  | swing | scrub=> exact unchanged his (high 2 sm (by decide))

theorem issued (p:Debit a D y E bill) (his:History file.main x.book N)
    (lim:∀i∈axes y,i<N) (prior:Index file.main N x.book)
    (patch:Patch x.book y.book loss (some g))
    (pin:Double.Boot file.env N (slot x.book loss) g) (tr:Double.Links file.main N g)
    (code:Native.fetch prog σ=.execute false Double.solve):
    ∃out,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩)
      (649*N+108) ∧ Double.Holds file.main out (slot x.book loss) ∧ Index out N y.book ∧
      History out y.book N:=by
  obtain ⟨o,r,eff,idx⟩:=Double.native (codec:=codec) (I:=I) prior patch pin tr code
  refine ⟨o,r,eff,idx,preserve p his lim idx ?_⟩
  intro i mi no
  have ne:i≠slot x.book loss:=by
    intro e;subst i;apply no;rw [patch.order];exact List.mem_cons_self ..
  exact eff.gr 2 (pin.space.down (by decide)) i (pin.room.down (by omega)) (.inl (by decide)) (.inr ne)

#print axioms direct
#print axioms issued

end Inactive
end Tint.Return
end WordRAM.Native.Low32.Chrono
