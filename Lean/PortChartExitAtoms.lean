import PortChartCanonical

/-! Reconstruct the arbitrary auxiliary layout from the two real-order dummy axes and drop zero-weight cuts. Only positive cuts have to satisfy the odd-set constraints. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


namespace Exit
open ParityOptimal
variable {B N D E : List Nat} {J W : Type}

theorem zipAxes (balance : D.length=E.length) :
    dr (D.zip E)=D ∧ dc (D.zip E)=E := by
  induction D generalizing E with
  | nil =>
    cases E with
    | nil => exact ⟨rfl,rfl⟩
    | cons j js => simp at balance
  | cons i is ih =>
    cases E with
    | nil => simp at balance
    | cons j js =>
      have p := ih (E:=js) (by simpa using balance)
      exact ⟨congrArg (List.cons i) p.1,congrArg (List.cons j) p.2⟩

theorem zipOrder (balance : D.length=E.length) : (D++E).Perm (ends (D.zip E)) := by
  have q := split_dummy (D.zip E)
  rw [(zipAxes balance).1,(zipAxes balance).2] at q
  exact q

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem oddDummy {s : Nat → Bool} (part : (ends (graph u)).Perm (B++N))
    (same : ∀ e∈graph u, s e.1=s e.2)
    (odd : pop s ((B++D)++(N++E))%2=1) : pop s (D++E)%2=1 := by
  have even := crossing_parity s (graph u)
  rw [no_cross s _ same,pop_perm s part] at even
  rw [pop_perm s (grouping B N D E),pop_append] at odd
  omega

theorem signReal [IntModule W] {p : Nat → W}
    (nd : ((B++D)++(N++E)).Nodup) (m : i∈B++N) :
    ParityPivotDual.col (B++D) p i=ParityPivotDual.col B p i := by
  have fresh : i∉D := fun f=>(List.nodup_append.mp ((grouping B N D E).nodup_iff.mp nd)).2.2
    _ m _ (List.mem_append_left E f) rfl
  simp [ParityPivotDual.col,List.mem_append,fresh]

section
variable [IntModule W] [LE W] [DecidableLE W] [Std.IsLinearOrder W] {q : J → W} {cs : List J}

def live (q : J → W) (cs : List J) := cs.filter (fun j=> !decide (q j≤0))

theorem livePrice (nn : ∀ j∈cs, 0≤q j) : price q (live q cs)=price q cs := by
  induction cs with
  | nil => rfl
  | cons i is ih =>
    have rest := ih (fun j m=>nn j (List.mem_cons_of_mem _ m))
    have pos := nn i List.mem_cons_self
    by_cases e : q i≤0
    · have z := Std.le_antisymm e pos
      have eq : live q (i::is)=live q is := by simp [live,e]
      rw [eq,rest]
      simp only [price,List.map_cons,List.sum_cons,z]
      grind
    · have eq : live q (i::is)=i::live q is := by simp [live,e]
      rw [eq]
      change q i+price q (live q is)=q i+price q is
      rw [rest]

theorem liveSep (nn : ∀ j∈cs, 0≤q j) (s : J → Nat → Bool) (a b : Nat) :
    sep s q (live q cs) a b=sep s q cs a b := by
  induction cs with
  | nil => rfl
  | cons i is ih =>
    have rest := ih (fun j m=>nn j (List.mem_cons_of_mem _ m))
    have pos := nn i List.mem_cons_self
    by_cases e : q i≤0
    · have z := Std.le_antisymm e pos
      have eq : live q (i::is)=live q is := by simp [live,e]
      rw [eq,rest,sep,z]
      grind
    · have eq : live q (i::is)=i::live q is := by simp [live,e]
      rw [eq,sep,sep,rest]

theorem livePos [LT W] [Std.LawfulOrderLT W] (nn : ∀ j∈cs, 0≤q j) {j : J}
    (h : j∈live q cs) : j∈cs ∧ 0<q j := by
  obtain ⟨m,f⟩ := List.mem_filter.mp h
  have ne : ¬q j≤0 := by simpa using f
  exact ⟨m,by have := nn j m;grind⟩
end

end Exit
end PortChart
