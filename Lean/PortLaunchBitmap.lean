import PortLaunchSlew

/-! At the actual decoder boundary write both dense side arrays
for all physical slots, including explicit dark words in the tail.
No flag, ordering or side bit is supplied externally. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortPivot
  PortController
open TensorBlocks (Table)
open ParityPriceDigits (count)
open StencilPort (header)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {t : Table} {x y z : Ctrl F P} {i j : Nat}
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Ink.banks (a : Ink t D x 0 0 y) :
    ∃ z, Runs D.sc D.u PortLaunch.banks y z
      (16*count D.u + 19*D.u.m + 7*D.N + 4) ∧ Ink t D x D.N D.u.m z := by
  let I (i : Nat) := Ink t D x (2*i) i
  let J (i : Nat) := Ink t D x (2*(count D.u+i)) i
  let K (i : Nat) := Ink t D x (span D.u+i) D.u.m
  have f (j : Nat) (h : j < count D.u) (y : Ctrl F P) (s : I j y) :
      ¬ test y (.le 13 22) ∧ ∃ z, Runs D.sc D.u PortLaunch.ordinaryPair y z 14 ∧ I (j+1) z :=
    ⟨by rw [test,s.ordinary,s.label];omega,s.ordinaryPair h⟩
  obtain ⟨b,r,m⟩ := iterate I a f (fun _ e => by rw [test,e.label,e.ordinary];omega)
  have g (j : Nat) (h : j < D.u.m) (y : Ctrl F P) (s : J j y) :
      ¬ test y (.le 12 22) ∧ ∃ z, Runs D.sc D.u PortLaunch.launchPair y z 17 ∧ J (j+1) z :=
    ⟨by rw [test,s.m,s.label];omega,s.launchPair h⟩
  obtain ⟨c,s,q⟩ := iterate J (m.reset 0) g (fun _ e => by rw [test,e.label,e.m];omega)
  have len : 2*(count D.u+D.u.m) = span D.u := totalColumns D.u D.even
  have start : K 0 c := by unfold K; rw [Nat.add_zero,←len];exact q
  have h (j : Nat) (lt : j < D.N-span D.u) (y : Ctrl F P) (v : K j y) :
      ¬ test y (.le 11 23) ∧ ∃ z, Runs D.sc D.u padBit y z 5 ∧ K (j+1) z :=
    ⟨by rw [test,v.N,v.slot];omega,v.pad (Nat.le_add_right ..) (by omega)⟩
  have := D.dim
  obtain ⟨d,l,v⟩ := iterate K start h (fun _ e => by rw [test,e.slot,e.N];omega)
  unfold K at v
  rw [Nat.add_sub_of_le D.dim] at v
  exact ⟨_,(r.seq ((straight _ _ b [.lit 22 0]).seq (s.seq l))).mono (by
    simp only [List.length_cons,List.length_nil];omega),v⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Ink.marked (a : Ink t D x D.N j y) :
    PortBitmap.Marked D.N (queueBase t D.u) (phase2 D.u D.d).B (phase2 D.u D.d).N (tape y) :=
  ⟨fun i hi => (a.known i hi).1,fun i hi => (a.known i hi).2⟩

variable [DecidableEq P]

structure Painted (t : Table) (D : Job F P) (x y : Ctrl F P) : Prop where
  frame : Window (queueBase t D.u) D.N x y
  fresh : Fresh t D y
  marked : PortBitmap.Marked D.N (queueBase t D.u)
    (phase2 D.u D.d).B (phase2 D.u D.d).N (tape y)
  guard : PortPeelABI.Guard t D.N (StencilStartup.directory t D.u.n)
    (queueBase t D.u) (tape x) (tape y)

theorem paintRun (h : Decoded t D x) (space : queueBase t D.u+2*D.N ≤ x.index (header t+1)) :
    ∃ y, Runs D.sc D.u (paint t) x y (1728*D.u.n) ∧ Painted t D x y := by
  obtain ⟨z,r,v⟩ := h.point
  obtain ⟨w,p,a⟩ := v.banks
  refine ⟨_,(r.seq p).mono ?_,a.window,a.window.fresh h.fresh space,a.marked,a.window.guard⟩
  have := D.positive
  have := D.cap
  have := D.m
  unfold Job.N
  omega

#print axioms Ink.banks
#print axioms Ink.marked
#print axioms paintRun

end PortLaunch
