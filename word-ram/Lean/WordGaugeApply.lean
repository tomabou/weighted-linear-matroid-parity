import WordGaugeRedirect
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


theorem redirect (a : Const ρ) (m : tracks h 0 n f) (t : Table h)
    (len : atReg ρ .terms n) (src : atReg ρ .ti d) (dst : atReg ρ .tj e) :
    ∃y,Exec h ρ shift y (4+n*149) ∧ Frame h y 8 4 ∧ Table y ∧
      ∀j,Small b j→key y j=result d e f n j (key h j) := by
  apply GaugeClass.loop len (fun i y=>Frame h y 8 4 ∧ Table y ∧
      ∀j,Small b j→key y j=result d e f i j (key h j)) ⟨.id,t,by simp [result]⟩
  rintro i mi y ⟨fr,v,prev⟩
  let σ:=bind ρ .inner i
  have c : Const σ:=⟨a.one,a.neg,a.space⟩
  have l:=across a m fr (by decide) (by decide)
  have si : atReg σ .inner i:=one_bound (len.small.down (by omega))
  obtain ⟨old,_⟩:=trackRead c l mi si (by decide)
  obtain ⟨new,sm⟩:=newValue c l v mi si (show atReg σ .ti d from src) (show atReg σ .tj e from dst)
  obtain ⟨w,eq⟩:=v.write (k:=f i) (a.space.down (by decide)) sm
  refine ⟨_,.store (c.literal _ (by decide)) (c.literal _ (by decide)) old new,fr.put _ _,w,?_⟩
  intro j sj
  unfold putKey at eq
  rw [eq _ sj,advance]
  by_cases e:j=f i
  · subst j;rw [prev _ sj]
  rw [ite_eq_right e,ite_eq_right e,prev _ sj]

def dest (A : Agenda) (i : Nat) := (A.write[i]?.getD (0,0)).1+1
def value (A : Agenda) (i : Nat) := (A.write[i]?.getD (0,0)).2
structure Text (h : Mem b) (A : Agenda) : Prop where
  atKey : tracks h 7 A.write.length (dest A)
  assign : tracks h 8 A.write.length (value A)

def writeSeq := Cmd.loop .inner (.reg .blocks) (putAt 4 (readAt 7) (readAt 8))

theorem edits (a : Const ρ) (m : Text h A) (t : Table h) (len : atReg ρ .blocks A.write.length) :
    ∃y,Exec h ρ writeSeq y (4+A.write.length*100) ∧ Frame h y 8 4 ∧ Table y ∧
      ∀j,Small b (j+1)→parent y j=update (parent h) A.write j := by
  rw [←List.take_length (l:=A.write)] -- isolate by invariant below
  simp only [List.length_take,Nat.min_self]
  apply GaugeClass.loop len (fun i y=>Frame h y 8 4 ∧ Table y ∧
      ∀j,Small b (j+1)→parent y j=update (parent h) (A.write.take i) j) ⟨.id,t,fun _ _=>rfl⟩
  rintro i mi y ⟨fr,v,prev⟩
  let σ:=bind ρ .inner i
  have c : Const σ:=⟨a.one,a.neg,a.space⟩
  have si : atReg σ .inner i:=one_bound (len.small.down (by omega))
  obtain ⟨l,_⟩:=trackRead c (across a m.atKey fr (by decide) (by decide)) mi si (by decide)
  obtain ⟨r,sm⟩:=trackRead c (across a m.assign fr (by decide) (by decide)) mi si (by decide)
  obtain ⟨w,eq⟩:=v.write (k:=dest A i) (a.space.down (by decide)) sm
  refine ⟨_,.store (c.literal _ (by decide)) (c.literal _ (by decide)) l r,fr.put _ _,w,?_⟩
  intro j sj
  rw [List.take_add_one,List.getElem?_eq_getElem mi]
  unfold parent at prev ⊢
  unfold putKey at eq
  rw [eq _ sj,prev _ sj]
  unfold update;rw [List.foldl_append]
  simp [WordOrbit.Parent.set,dest,value,mi]

#print axioms edits
#print axioms redirect
end Relay
end WordRAM.Native.Low32.Chrono
