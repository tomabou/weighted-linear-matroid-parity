import WordGaugeLocateScan
import WordGaugeMarkerPass
import WordFieldBirthStartup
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

theorem cs (c:Cursor sc u) : (after c).book.cs.length=C₀ c:=List.length_map _
theorem cuts (c:Cursor sc u) : k∈(after c).book.cs ↔ k<C₀ c:=by
  rw [(WordOrbit.Packed.renew c).1,List.mem_range,cs]

theorem axis (c:Cursor sc u) : i∈axes (after c) ↔ i<T₀ c:=by
  have rd:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have index := Compact.Indexed.station rd.state.mounted.st rd.state.even
  have l:=index.all.length_eq
  rw [Compact.count,Compact.capacity,cs] at l
  rw [Chrono.dense rd (WordOrbit.Packed.renew c)]
  exact l.symm ▸ Iff.rfl

structure Blank (h out:Mem b) (n:Nat) : Prop where
  gr : ∀p,Small b p→p≠n→∀i j,get out .gram p i j=get h .gram p i j
  other : ∀a,a≠.gram→ out a=h a

theorem erased (s:Same h out n d m) : Blank h out n:=by
  refine ⟨?_,s.other⟩
  intro p sp ne i j
  have t:=s.gr p sp i (idx b j).val (idx b j).isLt (.inl ne)
  simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] using t

theorem erasedFrame (s:Frame h out n d) : Blank h out n:=by
  refine ⟨?_,s.other⟩
  intro p sp ne i j
  have t:=s.gr p sp (idx b i).val (idx b i).isLt (.inl ne) j
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using t

def maskedE := Expr.mul (readAt 3) (.load .gram (lit 4) (.reg .outer) (inc .inner))
def matrix:=Ingest.plane 7 1 .tj .terms maskedE

theorem maskAt (a : Const ρ) (len:atReg ρ .terms N) (num:atReg ρ .tj (C₀ c))
    (room: Small b (N+1)) (s: Locate.Slots h c N r) :
    ∃y,Exec h ρ matrix y (Ingest.cost 7 1 (C₀ c) N 41) ∧ Blank h y 7 ∧
      Index y N (after c).book:=by
  have aux:∃y,Exec h ρ matrix y (Ingest.cost 7 1 (C₀ c) N 41) ∧ Same h y 7 1 N ∧
      Grid y 7 1 (C₀ c) N (fun k i=>bit ((after c).book.sets k i)):=by
    apply Ingest.load a (by decide) (by decide) num len (by decide) (room.down (by omega))
    intro k mk i mi g keep
    let σ := bind (bind ρ .outer k) .inner i
    have cn : Const σ := ⟨a.one,a.neg,a.space⟩
    have sj : atReg σ .outer k := decode (nat_fits (num.small.down (Nat.le_of_lt mk)))
    have si : atReg σ .inner i := decode (nat_fits (len.small.down (Nat.le_of_lt mi)))
    have active:=Eval.load (a:=.gram) (cn.literal (h:=g) 8 (by decide))
      (cn.literal 3 (by decide)) (var_read si)
    have mask:=Eval.load (a:=.gram) (cn.literal (h:=g) 4 (by decide)) (var_read sj)
      (Ingest.Const.incAt cn _ si (len.small.down mi))
    have t:=erased keep
    rw [t.gr _ (a.space.down (by decide)) (by decide),s.live _ mi] at active
    rw [t.gr _ (a.space.down (by decide)) (by decide)] at mask
    have fit:Fits b (bit ((after c).book.sets k i)):=by
      unfold bit;split;exact a.one.fit;exact fits_zero
    refine ⟨?_,fit⟩
    by_cases live:i∈Flat.axes (after c)
    · have bound:k<(after c).book.cs.length:=by rwa [cs]
      have v:=s.idx.mask _ bound _ live
      rw [Flat.key_dense c bound] at v
      rw [ite_eq_left live] at active
      unfold dir at v
      rw [v] at mask
      have f:=Eval.mul active mask (by rw [Int.one_mul];exact fit)
      rw [Int.one_mul] at f
      exact f
    have off:(after c).book.sets k i=false:=by
      have rd:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
      exact Bool.eq_false_iff.mpr (fun h=>live (rd.state.mounted.st.escrow.loc.scope _ ((cuts c).mpr mk) _ h))
    rw [ite_eq_right live] at active
    rw [off]
    have f:=Eval.mul active mask (by rw [Int.zero_mul];exact fits_zero)
    rw [Int.zero_mul] at f
    exact f
  obtain ⟨y,e,f,t⟩:=aux
  have fr:=erased f
  refine ⟨y,e,fr,?_,?_,?_⟩
  · intro k mk
    have m: k<(after c).book.cs.length:=by rw [cs];exact (cuts c).mp mk
    rw [fr.gr _ (a.space.down (by decide)) (by decide),s.idx.lhs _ m,Flat.key_dense c m]
  · intro k mk
    have m: k<(after c).book.cs.length:=by rw [cs];exact (cuts c).mp mk
    rw [fr.gr _ (a.space.down (by decide)) (by decide),s.idx.rhs _ m,Flat.key_dense c m]
  intro k mk i mi
  rw [dir,Nat.add_comm i 1]
  exact t _ ((cuts c).mp mk) _ mi
#print axioms maskAt

end Tint.Return
end WordRAM.Native.Low32.Chrono

