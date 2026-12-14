import PortChartPrepare

/-! Ascending scan of a raw column pair, remembering the last nonzero row. Pointers walk the old raw allocation; padding and original pairs use exactly the same instruction stream. -/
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


variable {D : Job F P}

def Raw (D : Job F P) (x : Ctrl F P) : Prop :=
  ∀ i < D.u.m, ∀ j < 2*count D.u, x.field (loc D.u i j)=matrix D.u i j

theorem Job.rawInput (D : Job F P) : Raw D D.x := by
  intro i hi j hj
  rw [D.raw _ _ (by have := D.launch; unfold span;omega),ite_eq_left (.inl hi)]

theorem Job.rawLimit (D : Job F P) (hi : i<D.u.m) (hj : j<2*count D.u) :
    loc D.u i j < D.E := by
  have h := Nat.mul_le_mul_right (span D.u) (show i+1 ≤ D.u.m from hi)
  rw [Nat.succ_mul] at h
  have lim : j < span D.u := by have := D.launch;unfold span;omega
  change i*span D.u+j<D.u.m*span D.u
  omega

structure Free (s : Nat) (x y : Ctrl F P) : Prop where
  ix : ∀ i, i<s ∨ 100≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

section
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem Free.refl (s : Nat) (x : Ctrl F P) : Free s x x := ⟨fun _ _=> rfl,rfl,rfl,rfl⟩

theorem Free.then {s : Nat} (h : Free s x y) (k : Free s y z) : Free s x z :=
  ⟨fun i hi => (k.ix i hi).trans (h.ix i hi),k.field.trans h.field,
    k.val.trans h.val,k.res.trans h.res⟩

theorem safePlan (x : Ctrl F P) (ws : List Word) {lo : Nat} (lo' : lo≤98)
    (ok : ws.all (fun w => decide (lo ≤ w.target ∧ w.target < 100))=true) :
    Free lo x (done x ws) :=
  ⟨fun i hi=>preservePlan x ws ok i hi (by omega),
    (unchanged x ws).1,(unchanged x ws).2.1,(unchanged x ws).2.2⟩
end

def seenRow (D : Job F P) (j r : Nat) := (PortPivot.last (Live D.u j) r).getD 0

structure Track (D : Job F P) (x : Ctrl F P) (j i k : Nat) (y : Ctrl F P) : Prop where
  save : Free 73 x y
  row : y.index 73=i
  fst : y.index 74=loc D.u i (2*j)
  snd : y.index 75=loc D.u i (2*j+1)
  last : y.index 76=seenRow D j k
  left : y.index 77=loc D.u (seenRow D j k) (2*j)
  right : y.index 78=loc D.u (seenRow D j k) (2*j+1)

def capture : List Word := [.copy 76 73,.copy 77 74,.copy 78 75]
def updateBest :=
  fork (.zero (.ptr 74)) (fork (.zero (.ptr 75)) skip (plan capture)) (plan capture)

theorem updateRun (h : Track D x j i i y) (hi : i<D.u.m) (hj : j<count D.u)
    (raw : Raw D x) :
    ∃ z, Runs D.sc D.u updateBest y z 6 ∧ Track D x j i (i+1) z := by
  have p : y.field (y.index 74) = X D.u j i := by
    rw [h.fst,h.save.field,raw i hi _ (by omega)];rfl
  have q : y.field (y.index 75) = Y D.u j i := by
    rw [h.snd,h.save.field,raw i hi _ (by omega)];rfl
  by_cases nz : Live D.u j i
  · let z := done y capture
    have r : Runs D.sc D.u (plan capture) y z 3 := planRun _ _ _ capture (by decide)
    have update : seenRow D j (i+1) = i := by
      rw [seenRow,PortPivot.last,ite_eq_left nz];rfl
    have keep : Free 73 y z := safePlan _ capture (by decide) (by decide)
    refine ⟨z,?_,h.save.then keep,h.row,h.fst,h.snd,?_,?_,?_⟩
    · by_cases a : y.field (y.index 74)=0
      · have b : y.field (y.index 75) ≠ 0 := by
          rw [p] at a
          rw [q]
          exact nz.resolve_left (fun bad => bad a)
        exact Runs.yes (d:=.zero (.ptr 74)) a
          (Runs.no (d:=.zero (.ptr 75)) b r skip) (plan capture)
      · exact (Runs.no (d:=.zero (.ptr 74)) a r
          (fork (.zero (.ptr 75)) skip (plan capture))).mono (by decide)
    · rw [update]; exact h.row
    · rw [update]; exact h.fst
    · rw [update]; exact h.snd
  · have a : y.field (y.index 74)=0 := by rw [p];exact Classical.byContradiction fun e => nz (.inl e)
    have b : y.field (y.index 75)=0 := by rw [q];exact Classical.byContradiction fun e => nz (.inr e)
    have stay : seenRow D j (i+1) = seenRow D j i := by
      rw [seenRow,PortPivot.last,ite_eq_right nz];rfl
    refine ⟨y,(Runs.yes (d:=.zero (.ptr 74)) a
      (Runs.yes (d:=.zero (.ptr 75)) b (Runs.skip _ _ _) (plan capture)) (plan capture)).mono
        (by decide),h.save,h.row,h.fst,h.snd,?_,?_,?_⟩
    · rw [stay];exact h.last
    · rw [stay];exact h.left
    · rw [stay];exact h.right

def nextRow : List Word := [.inc 73,.add 74 43,.add 75 43]

theorem nextRun (h : Track D x j i (i+1) y) (s : x.index 43=span D.u) :
    ∃ z, Runs D.sc D.u (plan nextRow) y z (8*D.N+5) ∧ Track D x j (i+1) (i+1) z := by
  have e := (h.save.ix 43 (by decide)).trans s
  have f : Free 73 y (done y nextRow) := safePlan _ nextRow (by decide) (by decide)
  refine ⟨_,(planRun D.sc D.u y nextRow (by decide)).mono ?_,h.save.then f,?_,?_,?_,
    h.last,h.left,h.right⟩
  · change 1+((4*y.index 43+2)+((4*y.index 43+2)+0)) ≤ _
    rw [e]; have := D.dim;omega
  · exact congrArg (·+1) h.row
  · change y.index 74+y.index 43=_
    rw [e,h.fst];unfold loc;rw [Nat.succ_mul i];omega
  · change y.index 75+y.index 43=_
    rw [e,h.snd];unfold loc;rw [Nat.succ_mul i];omega

def opening : List Word := [.set 73 0,.copy 74 52,.copy 75 53,.set 76 0,.copy 77 52,.copy 78 53]
def trackPair := plan opening ;;ₚ loop (.le 0 73) (updateBest ;;ₚ plan nextRow)
def trackTime (m N : Nat) := 6+(m*(6+(8*N+5)+2)+1)

theorem trackRun (h : MapRegs D x) (a : x.index 52 = 2*j) (b : x.index 53=2*j+1)
    (hj : j<count D.u) (raw : Raw D x) :
    ∃ y, Runs D.sc D.u trackPair x y (trackTime D.u.m D.N) ∧ Track D x j D.u.m D.u.m y := by
  have first : Runs D.sc D.u (plan opening) x (done x opening) 6 := planRun _ _ _ opening (by decide)
  have s : Track D x j 0 0 (done x opening) := by
    have l : loc D.u 0 (2*j) = 2*j := by simp [loc]
    have r : loc D.u 0 (2*j+1) = 2*j+1 := by simp [loc]
    exact ⟨safePlan _ opening (by decide) (by decide),rfl,a.trans l.symm,b.trans r.symm,rfl,
      a.trans l.symm,b.trans r.symm⟩
  have step : ∀ i, i<D.u.m → ∀ y, Track D x j i i y →
      ¬test y (.le 0 73) ∧ ∃ z, Runs D.sc D.u (updateBest ;;ₚ plan nextRow) y z (6+(8*D.N+5)) ∧
        Track D x j (i+1) (i+1) z := by
    intro i hi y p
    obtain ⟨q,e,t⟩ := updateRun p hi hj raw
    obtain ⟨v,f,w⟩ := nextRun t h.span
    refine ⟨?_,v,e.seq f,w⟩
    rw [test,p.row,p.save.ix 0 (by decide),h.seed.1];omega
  have stop : ∀ y, Track D x j D.u.m D.u.m y → test y (.le 0 73) := by
    intro y p
    rw [test,p.row,p.save.ix 0 (by decide),h.seed.1];omega
  obtain ⟨y,e,t⟩ := iterate (fun i y=>Track D x j i i y) s step stop
  exact ⟨y,first.seq e,t⟩

end PortChart
