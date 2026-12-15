import WordLowSeedExpr
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

namespace Gate


open WordBootRow (Addr sample_eq move_position)
open WordBootCursor (bumpAll)
open WordBootRows (footer addrs)

namespace Serial

variable {launch odd : Bool} {x y₁ e : Expr} {w : Int}

def desired (J : Job F P) (i : Nat) : Nat→Int
  | 0 => (i/2 : Nat)
  | 1 => gate J i
  | 2 => base J i
  | 3 => edge J i
  | _ => delta J i

structure Wrote (J : Job F P) (old h : Mem b) (i k : Nat) : Prop where
  kept : h .digit=old .digit
  cur : current J h J.u.m 0
  prior : ∀ j<i,∀ d<5,get h .gram 5 (j+1) d=desired J j d
  now : ∀ d<k,get h .gram 5 (i+1) d=desired J i d

theorem Wrote.turn (w : Wrote J old h i 5) : Wrote J old h (i+1) 0 := by
  refine ⟨w.kept,w.cur,?_,by simp⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · exact w.prior _ lt
  exact w.now

theorem guard (p : current J h J.u.m 0) (c : Const ρ) (plane : k≠7) :
    current J (put h .gram k i j v) J.u.m 0 := by
  intro l lt
  have h7 := c.space.down (show 7≤66 by decide)
  simpa only [stored,get,put,idx_eq h7,Ne.symm plane,and_false,false_and,ite_false] using p l lt

theorem Wrote.add (d : Wrote J old h i k) (a : Start J ρ)
    (si : i<span J.u) (sk : k<5) (fit : Fits b (desired J i k)) :
    Wrote J old (put h .gram 5 (i+1) k (desired J i k)) i (k+1) := by
  have s5 := a.space.down (show 5≤66 by decide)
  have sAddr := a.count.small.down (show i+1≤span J.u+1 by omega)
  refine ⟨?_,guard d.cur a.toConst (by decide),?_,?_⟩
  · rw [←d.kept];funext x y z;simp [put]
  · intro j hj t ht
    rw [read_put _ _ _ s5 (sAddr.down (show j+1≤i+1 by omega)) (s5.down (Nat.le_of_lt ht))
      _ _ _ fit,ite_eq_right (by omega)];exact d.prior _ hj _ ht
  intro t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt|rfl
  · rw [read_put _ _ _ s5 sAddr (s5.down (show t≤5 by omega))
      _ _ _ fit,ite_eq_right (by omega)];exact d.now _ lt
  exact written s5 sAddr (s5.down (by omega)) fit

def item (launch odd : Bool) (k : Nat) (e : Expr) :=
  Cmd.store .gram (lit 5) (addrExpr launch odd) (lit k) e
def emit (launch odd : Bool) :=
  Cmd.both (item launch odd 0 (centerExpr launch))
    (.both (item launch odd 1 (backupExpr launch))
      (.both (item launch odd 2 (baseExpr launch odd))
        (.both (item launch odd 3 (edgeExpr launch odd))
          (item launch odd 4 (deltaExpr launch odd)))))

theorem sourceFit (a : Here J ρ launch j) (odd : Bool) (sk : k<5) :
    Fits b (desired J (axis J launch odd j) k) := by
  have ss := small J (axis J launch odd j)
  match k with
  | 0 =>
    have v : axis J launch odd j/2<grand J.u := by rw [divided];exact ltCenter a.lt
    exact nat_fits (a.width.small.down (show axis J launch odd j/2≤grand J.u+1 by omega))
  | 1 =>
    have v := edge_bound J (axis J launch odd j)
    exact nat_fits (a.width.small.down (show gate J (axis J launch odd j)≤grand J.u+1 by omega))
  | 2 => exact a.toConst.fits (by rw [desired];omega)
  | 3 => exact a.toConst.fits (by rw [desired];omega)
  | o+4 => exact a.toConst.fits (by rw [show o=0 by omega,desired] <;>omega)

theorem ply (a : Here J ρ launch j) (d : Wrote J old h (axis J launch odd j) k)
    (sk : k<5) (read : Reads J ρ e (desired J (axis J launch odd j) k) n) (limE : n≤48) :
    ∃ h' q, Exec h ρ (item launch odd k e) h' q ∧
      Wrote J old h' (axis J launch odd j) (k+1) ∧ q≤82 := by
  obtain ⟨_,ix,li⟩ := a.addr odd h d.cur
  obtain ⟨_,v,lv⟩ := read h d.cur
  have z := a.toConst.literal (h:=h) k (by omega)
  exact ⟨_,_,.store (a.toConst.literal 5 (by decide)) ix z v,
    d.add a.toStart (axisLt a.lt) sk (sourceFit a odd sk),by omega⟩

theorem row (a : Here J ρ launch j) (d : Wrote J old h (axis J launch odd j) 0) :
    ∃ h' q, Exec h ρ (emit launch odd) h' q ∧
      Wrote J old h' (axis J launch odd j+1) 0 ∧ q≤410 := by
  have read0 : Reads J ρ (centerExpr launch) (desired J (axis J launch odd j) 0) 3 := by
    rw [desired,divided];exact a.center
  have read1 : Reads J ρ (backupExpr launch) (desired J (axis J launch odd j) 1) 20 := by
    rw [desired,gate_eq];exact a.backup
  obtain ⟨_,_,r₀,b₀,l₀⟩ := ply a d (by decide) read0 (by decide)
  obtain ⟨_,_,r₁,b₁,l₁⟩ := ply a b₀ (by decide) read1 (by decide)
  obtain ⟨_,_,r₂,b₂,l₂⟩ := ply a b₁ (by decide) (a.base odd) (by decide)
  obtain ⟨_,_,r₃,b₃,l₃⟩ := ply a b₂ (by decide) (a.edge odd) (by decide)
  obtain ⟨_,_,r₄,b₄,l₄⟩ := ply a b₃ (by decide) (a.delta odd) (by decide)
  exact ⟨_,_,.both r₀ (.both r₁ (.both r₂ (.both r₃ r₄))),b₄.turn,by omega⟩

def bothRows (launch : Bool) : Cmd := .both (emit launch false) (emit launch true)
def rows (launch : Bool) := Cmd.loop .old (.reg (if launch then .blocks else .width)) (bothRows launch)
def bothLoops := Cmd.both (rows false) (rows true)

theorem Start.here (a : Gate.Start J ρ) (hj : j<liveCount J launch) :
    Here J (bind ρ .old j) launch j := by
  have sj : Small b j := by
    cases launch
    · exact a.cols.small.down (Nat.le_of_lt hj)
    exact a.rank.small.down (Nat.le_of_lt hj)
  refine ⟨⟨⟨⟨?_,?_,a.space⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩,one_bound sj,hj⟩
  all_goals
    apply one_saved _ (by decide)
    first|exact a.one|exact a.neg|exact a.count|exact a.width|exact a.line|exact a.top|exact a.mate|exact a.cols|exact a.rank

theorem rows_run (a : Gate.Start J ρ) (p : Wrote J old h (axis J launch false 0) 0)
    (j : Nat) (hj : j≤liveCount J launch) :
    ∃ h' q,Steps h ρ .old (bothRows launch) j h' q ∧ Wrote J old h' (axis J launch false j) 0 ∧
      q≤1+823*j := by
  induction j with
  | zero => exact ⟨_,_,.start,p,by omega⟩
  | succ j ih =>
    obtain ⟨_,_,steps,d,cost⟩ := ih (by omega)
    have t := Start.here a (show j<liveCount J launch from hj)
    obtain ⟨_,_,r,p',l⟩ := row t d
    have eq : axis J launch false j + 1 = axis J launch true j := rfl
    rw [eq] at p'
    obtain ⟨_,_,r',b',l'⟩ := row t p'
    have next : axis J launch true j + 1 = axis J launch false (j+1) := by
      cases launch <;>simp [axis,center] <;>omega
    rw [next] at b'
    exact ⟨_,_,.step steps t.ix.small (.both r r'),b',by omega⟩

theorem populated (a : Gate.Start J ρ) (p : current J old J.u.m 0) :
    ∃ h q, Exec old ρ bothLoops h q ∧ Wrote J old h (span J.u) 0 ∧ q≤8+823*grand J.u := by
  have w : Wrote J old old (axis J false false 0) 0 := ⟨rfl,p,by simp [axis,center],by simp⟩
  obtain ⟨_,_,l,r,c⟩ := rows_run a w _ (Nat.le_refl _)
  have eq : axis J false false (liveCount J false)=axis J true false 0 := rfl
  rw [eq] at r
  obtain ⟨_,_,g,h',d⟩ := rows_run a r _ (Nat.le_refl _)
  have fin : axis J true false (liveCount J true)=span J.u := totalColumns J.u J.even
  rw [fin] at h'
  exact ⟨_,_,.both (.loop (var_read a.cols) l) (.loop (var_read a.rank) g),
    h',by unfold liveCount lim grand at *;simp only [ite_true,Bool.false_eq_true,ite_false] at c d;omega⟩

#print axioms populated
end Serial
end Gate
end Seed
end WordRAM.Native.Low32
