import WordRollPost
namespace WordRoll
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (index face inside renewal shiftedP)
open WordOrbit.Packed (priorAxis)
open WordSize (mainAxis maxPrice)
variable {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P} {L : Nat→Nat→Int} {W : Nat}

open WordGram WordRAM
open WordRAM.Native.Stitch (putAt)
open WordRAM.Native.Linear (Rule)
open WordRAM.Native.Consult.Roster (Slot)
open WordRAM.Native.Repack.Active (sources)
variable {V : Store} {M : Nat→Int} {m a b K : Nat} {dec : Coord→Option Nat}
  {A B : List Nat} {D : Nat→Nat} {v : Coord→Int} {z : Int}


open WordRAM.Native.Low32.Salary.Carry (ptr remaining Controls marker turnSign polarity mem mask)
open WordRAM.Native.Dynamic (Feed Same)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
variable {J E : Native.File b} {h g : Mem b}

structure Peripherals (h : Mem b) (H : Harvest F P) (u : Input F P) (D : Nat→Nat) : Prop where
  controls : Controls h H u
  mask : ∀j<(reserve H.board).cs.length,∀i<remaining H u,
    get h .gram 4 j (i+1)=if mem H u j i then 1 else 0
  loc : ∀j<(reserve H.board).cs.length,get h .gram 14 (j+1) 0=D (j+1)
  zero : D 0=0

def useSign : Expr := .test marker turnSign (.reg .labels)
def useKey : Expr := .test marker .zero (.load .gram (lit 14) marker .zero)
def useSide : Expr := .test marker .zero WordRAM.Native.Low32.Salary.Carry.sign

def request : List (Expr×Expr) := [(.reg .old,useSign),(useKey,useSide)]

theorem feed (cfg : Const J.env) (axis : atReg J.env .old (i+1:Nat)) (mi : i<remaining H u)
    (metaData : Peripherals J.main H u D) : Feed J request (factorRows H u D i) := by
  have old (E : Native.File b) (e : Same J E) : atReg E.env .old (i+1:Nat) :=
    (e.env .old (by decide) (by decide)).trans axis
  have mark (E : Native.File b) (e : Same J E) : Eval E.main E.env marker (ptr H u i) 16 := by
    have r : get E.main .gram 6 (i+1) 0=ptr H u i := by
      unfold WordRAM.get;rw [e.tape];exact metaData.controls.mark i mi
    rw [←r];exact .load ((e.const cfg).literal 6 (by decide)) (var_read (old E e)) zero_read
  refine .cons (fun E s=>⟨_,var_read (old E s),by decide⟩) ?_ (.cons ?_ ?_ .nil)
  · intro E s
    have c0:=s.const cfg
    have z:=mark E s
    by_cases real:i<span u
    · have r : get E.main .gram 6 (i+1) 1=polarity H i := by
        unfold WordRAM.get;rw [s.tape];exact metaData.controls.turn i real
      rw [ptr,ite_eq_left real] at z
      rw [sign,ite_eq_left real,←show polarity H i=(if turns H i then -1 else 1) from rfl,←r]
      exact ⟨_,.yes z (.load (c0.literal 6 (by decide)) (var_read (old E s)) (var_read c0.one)),by decide⟩
    rw [ptr,ite_eq_right real] at z
    rw [sign,ite_eq_right real]
    exact ⟨_,.no z (by omega) (var_read c0.one),by decide⟩
  · intro E s
    have c0:=s.const cfg
    have z:=mark E s
    by_cases real:i<span u
    · rw [ptr,ite_eq_left real] at z ⊢
      rw [metaData.zero];exact ⟨_,.yes z zero_read,by decide⟩
    rw [ptr,ite_eq_right real] at z ⊢
    have r : get E.main .gram 14 (index u i+1) 0=D (index u i+1) := by
      unfold WordRAM.get;rw [s.tape]
      exact metaData.loc _ (by unfold remaining at mi;unfold index;omega)
    rw [←r]
    exact ⟨_,.no z (by omega) (.load (c0.literal 14 (by decide)) z zero_read),by decide⟩
  intro E s
  have c0:=s.const cfg
  have z:=mark E s
  by_cases real:i<span u
  · rw [ptr,ite_eq_left real] at z
    rw [side,ite_eq_left real];exact ⟨_,.yes z .zero,by decide⟩
  rw [ptr,ite_eq_right real] at z
  have u0 := z.fits
  have v := Eval.add z (var_read c0.neg) (by unfold WordRAM.Fits at *;omega)
  rw [show ((index u i+1:Nat):Int)+ -1=index u i by omega] at v
  have q : Eval E.main E.env (mask (.reg .old)) (if inside H u i then 1 else 0) 29 := by
    have eq : get E.main .gram 4 (index u i) (i+1)=if inside H u i then 1 else 0 := by
      unfold WordRAM.get;rw [s.tape];exact metaData.mask _ (by unfold remaining at mi;unfold index;omega) _ mi
    rw [←eq];exact .load (c0.literal 4 (by decide)) v (var_read (old E s))
  rw [side,ite_eq_right real]
  split
  next on=>rw [ite_eq_left on] at q;exact ⟨_,.no z (by omega) (.no q (by decide) (var_read c0.one)),by decide⟩
  next off=>rw [ite_eq_right off] at q;exact ⟨_,.no z (by omega) (.yes q (var_read c0.neg)),by decide⟩

#print axioms feed
end WordRoll
