import WordGaugeBitmapAnswer
import WordGaugeProjectBase
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}


structure Panels (h:Mem b) (c:Cursor sc u) (name:Nat→Nat):Prop where
  old:Found h c
  turn:∀i<span u,get h .gram 11 i 0=bit (turns (src c) i)
  decoder:∀i∈(src c).front.desk.shelf.axes,Decode.Data h (src c).front name i

def readSide (z:Nat) (e:Expr):=Expr.load .gram (lit 8) (lit z) e
def check (col:Bool) (e:Expr):=andE (Tint.eq (readSide 13 e) (.reg .inner))
  (Tint.eq (readSide 14 e) (lit col.toNat))
def real (col:Bool):=andE (.load .gram (lit 11) (.reg .outer) .zero) (check col (.reg .outer))
def sourceE (z:Bool):=Expr.add (.load .gram (lit 5) (startE z) .zero) (.reg .scale)
def either (u v:Expr):=iteE u (.reg .labels) v
def dummy (col:Bool):=iteE baseE (either (check col (sourceE false)) (check col (sourceE true))) .zero

theorem readAt (p:Plan ρ c) (a:Reads h ρ e i) (z:Nat) (m:z=13∨z=14):
    Reads h ρ (readSide z e) (get h .gram 8 z i):=by
  obtain ⟨_,q,f⟩:=a
  refine .raw (.load (p.literal (8:Nat) (by decide)) (p.literal z (by omega)) q) ?_
  rcases m with rfl|rfl
  · change 17+27+_+1≤17+27+load e+1;omega
  change 17+29+_+1≤17+29+load e+1;omega

theorem checkAt (p:Plan ρ c) (s:Panels h c name) (active:i∈(src c).front.desk.shelf.axes)
    (a:Reads h ρ e i) (pos:atReg ρ .inner l) (col:Bool):
    Reads h ρ (check col e) (bit (matchAt c name col l i)):=by
  have y:=s.decoder i active
  have nm:=readAt p a 13 (.inl rfl)
  have g:=readAt p a 14 (.inr rfl)
  rw [y.fwd] at nm
  rw [y.row] at g
  have sy:Small b (name i):=by
    have fit:Fits b (get h .gram 8 13 i):=(h _ _ _ _).property
    rw [y.fwd] at fit;exact fit
  have cy:Small b (Decode.side (src c).front i):=by
    have fit:Fits b (get h .gram 8 14 i):=(h _ _ _ _).property
    rw [y.row] at fit;exact fit
  have t:Reads h ρ (lit col.toNat) col.toNat:=by
    cases col <;>exact .raw (p.literal _ (by decide)) (by decide)
  exact (Reads.equal p.toConst nm (.reg pos) sy pos.small).conj
    (Reads.equal p.toConst g t cy (p.space.down (by cases col <;>decide)))

theorem checkReal (p:Plan ρ c) (s:Panels h c name) (pos:atReg ρ .inner l) (col:Bool)
    (idx:atReg ρ .outer i) (mi:i<span u):
    Reads h ρ (real col) (bit (left c name col l i)):=by
  have ok:=(WordRelative.Source.cycle c).1.restart
  have active:i∈(src c).front.desk.shelf.axes:=
    (Compact.Indexed.station ok.contact.phase.base ok.contact.phase.even).all.subset
      (List.mem_append_left _ (List.mem_range.mpr mi))
  have g:=Eval.load (a:=.gram) (p.literal (h:=h) (11:Nat) (by decide)) (var_read idx) zero_read
  rw [s.turn i mi] at g
  exact Reads.conj (.raw g (by decide)) (checkAt p s active (.reg idx) pos col)

theorem checkDummy (p:Plan ρ c) (s:Panels h c name) (pos:atReg ρ .inner l) (col:Bool)
    (idx:atReg ρ .outer j) (mj:j<totalC c):
    Reads h ρ (dummy col) (bit (right c name col l j)):=by
  have ok:=(WordRelative.Source.cycle c).1.restart
  have single (z:Bool):Reads h ρ (check col (sourceE z)) (bit (used c name col l j z)):=by
    have m:side c j z<totalT c:=by
      have e:span u+2*totalC c=totalT c:=rfl
      have t:z.toNat≤1:=by cases z <;>decide
      unfold side;omega
    have v:prior c (side c j z)∈(src c).front.desk.shelf.axes:=WordOrbit.Packed.priorAxis ok m
    apply checkAt p s v _ pos
    obtain ⟨_,g,f⟩:=p.place (h:=h) idx mj z
    have d:=Eval.load (a:=.gram) (p.literal 5 (by decide)) g zero_read
    rw [dir,s.old.copy _ m] at d
    have rd:Reads h ρ (.load .gram (lit 5) (startE z) .zero) (dir (prior c (side c j z))):=
      .raw d (by change 11+_+1+1≤11+load (startE z)+1+1;omega)
    have h0:Fits b (get h .gram 5 (side c j z+1) 0):=(h _ _ _ _).property
    rw [s.old.copy _ m] at h0
    have q:=rd.added (.reg p.neg) (by unfold dir;unfold Fits dir at h0;unfold Fits;omega)
    rw [show (dir (prior c (side c j z)):Int)+ -1=↑(prior c (side c j z)) by unfold dir;omega] at q
    exact q
  have e:Reads h ρ (either (check col (sourceE false)) (check col (sourceE true)))
      (bit (used c name col l j false || used c name col l j true)):=by
    apply (single false).ite
    · intro n;rw [n,Bool.true_or];exact .reg p.one
    intro n;rw [n,Bool.false_or];exact single true
  have key:=Ingest.addrAt (h:=h) p.toConst _ idx (p.cuts.small.down mj) 5 (by decide)
  rw [s.old.key _ mj] at key
  have q:=Eval.load (a:=.gram) (p.literal 15 (by decide)) key zero_read
  rw [s.old.anchors _ mj] at q
  have v:Reads h ρ baseE (baseRow c j):=.raw q (by decide)
  by_cases n:baseRow c j=0
  · rw [n,Int.natCast_zero] at v
    simp only [right,n,ne_eq,not_true_eq_false,decide_false,Bool.false_and]
    exact v.yes .zero
  rw [right,decide_eq_true n,Bool.true_and];exact v.no (by omega) e

#print axioms checkDummy

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
