import PortPriceBankWrite

/-! Write two signed endpoints, choosing the signs with two original
index comparisons. Destination slots are disjoint from scratch. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)

def signed (v : Lex P) (neg : Bool) [IntModule P] := if neg then -v else v

def paintOne (a b c sign : Nat) :=
  fork (.le sign 2) (block (output a b c false)) (block (output a b c true))
def paint := paintOne 54 55 6 72 ;;ₚ paintOne 56 57 8 73

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Ctrl F P} {sc : Scalars P} {u : Input F P}

theorem paintRunOne (a b c sign : Nat) (zero : x.value 4=0)
    (lo : 16≤x.index a) (hi : 16≤x.index b) (sep : x.index a≠x.index b) (small : c+1<16) :
    ∃ y, Runs sc u (paintOne a b c sign) x y 4 ∧
    WrittenAt x y (x.index a) (x.index b)
      (signed (read x (regs c)) (decide (¬x.index sign≤x.index 2))) := by
  by_cases e : x.index sign≤x.index 2
  · obtain ⟨y,s,h⟩ := execute (sc:=sc) (u:=u) a b c false zero lo hi sep small
    exact ⟨y,(Runs.yes (d:=.le sign 2) e s _).mono (by decide),
      by simpa [signed,e] using h⟩
  · obtain ⟨y,s,h⟩ := execute (sc:=sc) (u:=u) a b c true zero lo hi sep small
    exact ⟨y,Runs.no (d:=.le sign 2) e s _,by simpa [signed,e] using h⟩

structure Slots (x : Ctrl F P) (b : Nat) : Prop where
  a0 : x.index 54=b
  a1 : x.index 55=b+1
  b0 : x.index 56=b+2
  b1 : x.index 57=b+3

structure Painted (x y : Ctrl F P) (b : Nat) (l r : Lex P) : Prop where
  ix : y.index=x.index
  field : y.field=x.field
  result : y.result=x.result
  a0 : y.value b=l.main
  a1 : y.value (b+1)=l.aux
  b0 : y.value (b+2)=r.main
  b1 : y.value (b+3)=r.aux
  keep : ∀ i, i<b ∨ b+4≤i → y.value i=x.value i

theorem paintRun {b : Nat} (s : Slots x b) (low : 16≤b) (zero : x.value 4=0) :
    ∃ y, Runs sc u paint x y 8 ∧
    Painted x y b (signed (read x (regs 6)) (decide (¬x.index 72≤x.index 2)))
      (signed (read x (regs 8)) (decide (¬x.index 73≤x.index 2))) := by
  have a := s.a0
  have c := s.a1
  have d := s.b0
  have e := s.b1
  obtain ⟨z,h,f⟩ := paintRunOne (sc:=sc) (u:=u) (x:=x) 54 55 6 72 zero
    (by rw [a];omega) (by rw [c];omega) (by rw [a,c];omega) (by decide)
  rw [a,c] at f
  have ok : z.value 4=0 := (f.keep 4 (by omega) (by omega)).trans zero
  obtain ⟨y,q,g⟩ := paintRunOne (sc:=sc) (u:=u) (x:=z) 56 57 8 73 ok
    (by rw [f.index,d];omega) (by rw [f.index,e];omega) (by rw [f.index,d,e];omega) (by decide)
  rw [f.index,d,e] at g
  have h8 : read z (regs 8)=read x (regs 8) := by
    exact ParityPrice.ext (f.keep 8 (by omega) (by omega)) (f.keep 9 (by omega) (by omega))
  rw [h8] at g
  refine ⟨y,h.seq q,⟨g.index.trans f.index,g.field.trans f.field,g.res.trans f.res,
    ?_,?_,g.main,g.aux,?_⟩⟩
  · exact (g.keep b (by omega) (by omega)).trans f.main
  · exact (g.keep (b+1) (by omega) (by omega)).trans f.aux
  · intro i hi
    exact (g.keep i (by omega) (by omega)).trans (f.keep i (by omega) (by omega))

#print axioms paintRun
end PortChart.PriceBank
