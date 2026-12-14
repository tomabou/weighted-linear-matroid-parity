import PortPriceBankWrite

/-! Read-only pair/anchor prices become an exact first-event move, then
both oriented endpoint prices. All temporary writes are below 10. -/
namespace PortChart.PriceBank
set_option linter.unusedSimpArgs false
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)

def head : List Atom :=
  sub (regs 2) (ptrs 52 53) (ptrs 58 59)
def onShift : List Atom := sub (regs 2) (regs 0) (regs 2)
def noShift : List Atom := sub (regs 2) (regs 0) (regs 0)
def maxShift := lex (regs 2) (regs 0) (block onShift) (block noShift)
def ordinaryShift := block head ;;ₚ fork (.le 62 2) (block noShift) maxShift

def leftRight (flip : Bool) : List Atom :=
  if flip then sub (regs 6) (ptrs 52 53) (regs 2) ++ add (regs 8) (ptrs 52 53) (regs 2)
  else add (regs 6) (ptrs 52 53) (regs 2) ++ sub (regs 8) (ptrs 52 53) (regs 2)
def orient := fork (.le 64 62) (block (leftRight true)) (block (leftRight false))

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def moving (x : Ctrl F P) : Lex P :=
  let q := read x (ptrs 52 53)
  let r := read x (ptrs 58 59)
  let t := read x (regs 0)
  if 0 < x.index 62 ∧ q-r≤t then t-(q-r) else 0

structure Frame (x y : Ctrl F P) : Prop where
  ix : y.index=x.index
  mem : y.field=x.field
  res : y.result=x.result
  stable : ∀ i, 10≤i → y.value i=x.value i
  clock : read y (regs 0)=read x (regs 0)
  zero : y.value 4=x.value 4

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P] in
theorem Frame.trans {x y z : Ctrl F P} (h : Frame x y) (k : Frame y z) : Frame x z :=
  ⟨k.ix.trans h.ix,k.mem.trans h.mem,k.res.trans h.res,
    fun i hi => (k.stable i hi).trans (h.stable i hi),k.clock.trans h.clock,k.zero.trans h.zero⟩

omit [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] in
theorem head_run {q : Lex P} (eq : read x (ptrs 52 53)-read x (ptrs 58 59) = q)
    (a : 16≤x.index 53) (b : 16≤x.index 59) :
    read (after sc x head) (regs 2)=q ∧ Frame x (after sc x head) := by
  refine ⟨?_,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [←eq]
    apply ParityPrice.ext <;> simp [head,sub,after,act,setV,put,read,regs,ptrs,Adr.atReg,
      show x.index 53≠2 by omega,show x.index 59≠2 by omega] <;> rfl
  · intro i h
    simp [head,sub,after,act,setV,put,regs,ptrs,Adr.atReg,show i≠2 by omega,show i≠3 by omega]
  · apply ParityPrice.ext <;> rfl
  · rfl

omit [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] in
theorem choose_run (take : Bool) :
    let y := after sc x (if take then onShift else noShift)
    read y (regs 2)=(if take then read x (regs 0)-read x (regs 2) else 0) ∧ Frame x y := by
  cases take <;> refine ⟨?_,rfl,rfl,rfl,?_,?_,?_⟩
  all_goals try intro i hi
  all_goals try rfl
  all_goals try simp [onShift,noShift,sub,after,act,setV,put,read,regs,Adr.atReg,
    show i≠2 by omega,show i≠3 by omega]
  all_goals apply ParityPrice.ext <;>
    simp [onShift,noShift,sub,after,act,setV,put,read,regs,Adr.atReg] <;> (first | rfl | change _ = (0:P); grind)

theorem shift_run (zero : x.index 2=0) (a : 16≤x.index 53) (b : 16≤x.index 59) :
    ∃ y, Runs sc u ordinaryShift x y 12 ∧ read y (regs 2)=moving x ∧ Frame x y := by
  let z := after sc x head
  have f := head_run (sc:=sc) (x:=x) rfl a b
  have prep := straight sc u x head
  have zzero : z.index 2=0 := by rw [f.2.ix,zero]
  by_cases live : 0<x.index 62
  · have step : ¬test z (.le 62 2) := by change ¬z.index 62≤z.index 2; rw [zzero,f.2.ix];omega
    by_cases le : read z (regs 2) ≤ read z (regs 0)
    · let y := after sc z onShift
      have next : Runs sc u maxShift z y 8 :=
        yes le (straight sc u z onShift)
      have done := choose_run (sc:=sc) (x:=z) true
      refine ⟨y,(prep.seq (Runs.no step next _)).mono (by decide),?_,f.2.trans done.2⟩
      have old : read x (ptrs 52 53)-read x (ptrs 58 59)≤read x (regs 0) := by
        rw [←f.1,←f.2.clock]; exact le
      have e := done.1
      change read y (regs 2)=read z (regs 0)-read z (regs 2) at e
      rw [e,f.2.clock,f.1,moving,ite_eq_left ⟨live,old⟩]
    · let y := after sc z noShift
      have next : Runs sc u maxShift z y 8 := no le (straight sc u z noShift)
      have done := choose_run (sc:=sc) (x:=z) false
      refine ⟨y,(prep.seq (Runs.no step next _)).mono (by decide),?_,f.2.trans done.2⟩
      have old : ¬read x (ptrs 52 53)-read x (ptrs 58 59)≤read x (regs 0) := by
        rw [←f.1,←f.2.clock]; exact le
      rw [moving,ite_eq_right (fun h => old h.2)]
      exact done.1
  · let y := after sc z noShift
    have step : test z (.le 62 2) := by change z.index 62≤z.index 2; rw [zzero,f.2.ix];omega
    have done := choose_run (sc:=sc) (x:=z) false
    refine ⟨y,(prep.seq (Runs.yes step (straight sc u z noShift) _)).mono (by decide),?_,f.2.trans done.2⟩
    rw [moving,ite_eq_right (fun h => live h.1)]
    exact done.1

omit [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] in
theorem orient_ok (a : 16≤x.index 52) (b : 16≤x.index 53) (flip : Bool) :
    let y := after sc x (leftRight flip)
    Frame x y ∧ read y (regs 6)=(if flip then read x (ptrs 52 53)-read x (regs 2)
      else read x (ptrs 52 53)+read x (regs 2)) ∧
    read y (regs 8)=(if flip then read x (ptrs 52 53)+read x (regs 2)
      else read x (ptrs 52 53)-read x (regs 2)) := by
  cases flip <;> refine ⟨⟨rfl,rfl,rfl,?_,?_,rfl⟩,?_,?_⟩
  all_goals try intro i hi
  all_goals try rfl
  all_goals
    simp only [leftRight,sub,add,after,act,setV,put,read,regs,ptrs,Adr.atReg,List.cons_append,
      List.nil_append,ite_true,ite_false,Bool.false_eq_true,Nat.reduceEqDiff,
      show x.index 52≠6 by omega,show x.index 52≠7 by omega,
      show x.index 52≠8 by omega,show x.index 53≠6 by omega,
      show x.index 53≠7 by omega,show x.index 53≠8 by omega] <;> try rfl
  all_goals simp [show i≠6 by omega,show i≠7 by omega,show i≠8 by omega,show i≠9 by omega]

omit [Std.IsLinearOrder P] in
theorem orient_run (a : 16≤x.index 52) (b : 16≤x.index 53) :
    ∃ y, Runs sc u orient x y 6 ∧ Frame x y ∧
      (if x.index 64≤x.index 62 then
        read y (regs 6)=read x (ptrs 52 53)-read x (regs 2) ∧
        read y (regs 8)=read x (ptrs 52 53)+read x (regs 2) else
        read y (regs 6)=read x (ptrs 52 53)+read x (regs 2) ∧
        read y (regs 8)=read x (ptrs 52 53)-read x (regs 2)) := by
  by_cases e : x.index 64≤x.index 62
  · have r := orient_ok (sc:=sc) a b true
    exact ⟨_,(Runs.yes (d:=.le 64 62) e (straight sc u x (leftRight true)) _).mono
      (by decide),r.1,by rw [ite_eq_left e]; exact r.2⟩
  · have r := orient_ok (sc:=sc) a b false
    exact ⟨_,(Runs.no (d:=.le 64 62) e (straight sc u x (leftRight false)) _).mono
      (by decide),r.1,by rw [ite_eq_right e]; exact r.2⟩

#print axioms shift_run
#print axioms orient_run
end PortChart.PriceBank
