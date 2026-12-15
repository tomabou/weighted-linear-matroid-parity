import WordGaugePhoto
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

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open WordRelative.Source
variable {T : TensorBlocks.Table} {y₀ : Cursor sc u}

theorem starts (ok : Good T sc u (boot T sc u)) :
    (seed ok).x.line.desk.s.prev=(fun _=>none):=rfl
theorem restarts (c : Cursor sc u) :
    (after c).line.desk.s.prev=(fun _=>none):=rfl


def restart := Cmd.loop .inner (.reg .terms) (putAt 4 (readAt 0) (.reg .terms))

theorem freshStart (a : Const ρ) (m : tracks h 0 N f) (t : Table h)
    (len : atReg ρ .terms N) (zero : oldBook.prev=(fun _=>none))
    (covered : ∀i,oldBook.g.role i=.plus → Seen f N (oldBook.g.block i+1)) :
    ∃y,Exec h ρ restart y (4+N*51) ∧ Frame h y 8 4 ∧ Live y N oldBook := by
  have link : ∀j<N,Small b (f j) := fun j mj=>by
    have ok : Fits b (f j):=by rw [←m _ mj];exact Subtype.property _
    exact ok
  have inv : ∃y,Exec h ρ restart y (4+N*51) ∧ Frame h y 8 4 ∧ Table y ∧
      ∀j<N,key y (f j)=N := by
    apply GaugeClass.loop len (fun i y=>Frame h y 8 4 ∧ Table y ∧
      ∀j<i,key y (f j)=N) ⟨.id,t,by simp⟩
    rintro i mi y ⟨fr,v,prev⟩
    let σ:=bind ρ .inner i
    have c : Const σ:=⟨a.one,a.neg,a.space⟩
    have l:=across a m fr (by decide) (by decide)
    have si : atReg σ .inner i:=one_bound (len.small.down (by omega))
    obtain ⟨old,_⟩:=trackRead c l mi si (by decide)
    obtain ⟨w,eq⟩:=v.write (k:=f i) (a.space.down (by decide)) len.small
    refine ⟨_,.store (c.literal _ (by decide)) (c.literal _ (by decide)) old
        (var_read (show atReg σ .terms N from len)),fr.put _ _,w,?_⟩
    intro j sj
    unfold putKey at eq
    rw [eq _ (link _ (by omega))]
    split
    · rfl
    next ne=>exact prev _ (by have : j≠i:=fun h=>ne (congrArg f h);omega)
  obtain ⟨y,r,fr,tbl,e⟩:=inv
  refine ⟨_,r,fr,tbl,?_,?_⟩
  · intro i hi
    obtain ⟨j,mj,q⟩:=covered i hi
    unfold parent
    rw [zero,←q,e _ mj];rfl
  intro i hi
  obtain ⟨j,mj,q⟩:=covered i hi
  exact q ▸ link _ mj

#print axioms freshStart
end Relay
end WordRAM.Native.Low32.Chrono
