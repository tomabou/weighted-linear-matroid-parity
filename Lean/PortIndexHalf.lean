import PortIndexBankPass

/-! A fixed counter-halving loop. The ParityCode ISA has no integer
division; we consume two separator counts per iteration and increment
the actual result counter. Total work is linear in the current pass,
and separator counts halve geometrically through the build. -/
namespace PortIndexHalf
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def init : List Atom := [.mov 97 82,.lit 98 1,.lit 99 0]
def dec : List Atom := [.dec 97,.dec 97,.inc 99]
def loop : Cmd := PortChart.loop (.le 97 98) (block dec)
def program : Cmd := block init ;;ₚ loop

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
   {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem go {n : Nat} (left : x.index 97=n) (unit : x.index 98=1) :
    ∃ y, Runs sc u loop x y (5*(n/2)+1) ∧
      y.index 99=x.index 99+n/2 ∧
      (∀ i, i≠97 → i≠99 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases tiny : n≤1
    · have stop : test x (.le 97 98) := by simpa [test,left,unit] using tiny
      have zz : n/2=0 := by omega
      refine ⟨x,(Runs.stop _ _ stop (block dec)).mono (by simp [zz]),by simp [zz],
        fun _ _ _ => rfl,rfl,rfl,rfl⟩
    let a := after sc x dec
    have lo : a.index 97=n-2 := by simp [a,dec,after,act,setI,put,left];omega
    have up : a.index 99=x.index 99+1 := by simp [a,dec,after,act,setI,put]
    have same (i : Nat) (j : i≠97) (k : i≠99) : a.index i=x.index i := by
      simp [a,dec,after,act,setI,put,j,k]
    have k : a.index 98=1 := (same _ (by decide) (by decide)).trans unit
    have start : ¬test x (.le 97 98) := by simpa [test,left,unit] using tiny
    obtain ⟨y,run,count,keep,v,f,r⟩ := ih (n-2) (by omega) lo k
    refine ⟨y,(Runs.again start (straight sc u x dec) run).mono (by simp [dec];omega),
      ?_,fun i c d => (keep i c d).trans (same i c d),v,f,r⟩
    rw [count,up];omega

theorem run :
    ∃ y, Runs sc u program x y (5*(x.index 82/2)+4) ∧
      y.index 99=x.index 82/2 ∧
      (∀ i, i∉[97,98,99] → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let a := after sc x init
  have left : a.index 97=x.index 82 := by simp [a,init,after,act,setI,put]
  have unit : a.index 98=1 := by simp [a,init,after,act,setI,put]
  have blank : a.index 99=0 := by simp [a,init,after,act,setI,put]
  obtain ⟨y,p,out,keep,v,f,r⟩ := go (sc:=sc) (u:=u) left unit
  refine ⟨y,((straight sc u x init).seq p).mono (by simp [init];omega),
    by rw [out,blank,Nat.zero_add],?_,v,f,r⟩
  intro i no
  simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at no
  rw [keep _ no.1 no.2.2]
  simp [a,init,after,act,setI,put,no.1,no.2.1,no.2.2]

#print axioms run
end PortIndexHalf
