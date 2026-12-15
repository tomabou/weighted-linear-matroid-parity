import WordWideLabels
import WordCPUStage
namespace WordRAM.Native.Dense
open Ordinary ParityCode ParityPrice Lean.Grind
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {b f m t n W : Nat}
  {H : File b} {σ : State b f} {v : Nat→Lex P}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}

def after4 (σ : State b f) := next (next (next (next σ)))

def loaded (σ : State b f) (H : File b) (x y j k : Adr) : File b :=
  { H with env := bind (bind (bind (bind H.env .ti (labelAt σ x)) .tj (labelAt σ y))
    .outer (labelAt σ j)) .inner (labelAt σ k) }

structure Panel (sc : Scalars P) (H : File b) (m t n : Nat) (v : Nat→Lex P) : Prop where
  constants : WordWide.Constants H.env
  count : atReg H.env .width (t+n+2+1)
  data : WordSize.Rows sc m t n v H.aux

theorem Panel.setup (p : Panel sc H m t n v) (σ : State b f) (x y j k : Adr) :
    Panel sc (loaded σ H x y j k) m t n v ∧
    WordWide.Query (loaded σ H x y j k).env (t+n+2)
      (labelAt σ x) (labelAt σ y) (labelAt σ j) (labelAt σ k) := by
  obtain ⟨⟨o,g,r⟩,count,h⟩ := p
  have room (a : Adr) : Fits b (labelAt σ a) := nat_fits (σ.ix (socket σ a)).isLt
  have c : WordWide.Constants (loaded σ H x y j k).env := by
    exact ⟨by simpa [loaded,atReg,bind] using o,by simpa [loaded,atReg,bind] using g,r⟩
  have l : atReg (loaded σ H x y j k).env .width (t+n+2+1) := by simpa [loaded,atReg,bind] using count
  exact ⟨⟨c,l,h⟩,⟨c,l,by simp [loaded,atReg,bind,decode (room x)],
    by simp [loaded,atReg,bind,decode (room y)],by simp [loaded,atReg,bind,decode (room j)],
    by simp [loaded,atReg,bind,decode (room k)]⟩⟩

def text (x y j k : Adr) (target : Nat) : List Code :=
  [.capture .ti x,.capture .tj y,.capture .outer j,.capture .inner k,.branch .zero WordWide.scan target]

structure Lines (prog : List Code) (σ : State b f) (x y j k : Adr) (target : Nat) : Prop where
  first : fetch prog σ = .capture .ti x
  second : fetch prog (next σ) = .capture .tj y
  third : fetch prog (next (next σ)) = .capture .outer j
  fourth : fetch prog (next (next (next σ))) = .capture .inner k
  fifth : fetch prog (after4 σ) = .branch .zero WordWide.scan target

theorem Panel.branch (p : Panel sc H m t n v) (C : Codec F f) (I : InputROM b f)
    {x y j k : Adr} {target : Nat} (code : Lines prog σ x y j k target)
    (hx : labelAt σ x<m) (hy : labelAt σ y<m)
    (hj : labelAt σ j<m) (hk : labelAt σ k<m) :
    ∃ q, Run C I prog ⟨σ,H⟩
      (.step ⟨if v (labelAt σ x)+v (labelAt σ y) ≤ v (labelAt σ j)+v (labelAt σ k)
        then go (after4 σ) target else next (after4 σ),loaded σ H x y j k⟩) q ∧
      q≤21+940*(t+n+2+1) ∧ Panel sc (loaded σ H x y j k) m t n v := by
  obtain ⟨keep,query⟩ := p.setup σ x y j k
  obtain ⟨z,fee,ev,res,price⟩ := p.data.eval query hx hy hj hk
  have cap {σ' : State b f} {H' : File b} {r : Reg} {a : Adr} (e : fetch prog σ'=.capture r a) :
      Tick C I prog ⟨σ',H'⟩
        (.step ⟨next σ',{H' with env := bind H'.env r (labelAt σ' a)}⟩) 3 := by
    unfold Tick
    simp only [e]
    exact .capture _ _
  have endp := Do.branch (C:=C) (I:=I) (σ:=after4 σ) (H:=loaded σ H x y j k)
    (target:=target) Eval.zero ev
  unfold chosen at endp
  simp only [Int.lt_irrefl,false_or,true_and,res] at endp
  refine ⟨_,.more (cap code.first) (.more (cap code.second) (.more (cap code.third)
    (.more (cap code.fourth) (.one (p:=1+fee+4) ?_)))),by omega,keep⟩
  unfold Tick
  change Do C I (after4 σ) (loaded σ H x y j k) (fetch prog (after4 σ)) _ _
  rw [code.fifth]
  exact endp

theorem Panel.branchDiff (p : Panel sc H m t n v) (C : Codec F f) (I : InputROM b f)
    {x y j k : Adr} {target : Nat} (code : Lines prog σ x k j y target)
    (hx : labelAt σ x<m) (hy : labelAt σ y<m)
    (hj : labelAt σ j<m) (hk : labelAt σ k<m) :
    ∃ q, Run C I prog ⟨σ,H⟩
      (.step ⟨if v (labelAt σ x)-v (labelAt σ y) ≤ v (labelAt σ j)-v (labelAt σ k)
        then go (after4 σ) target else next (after4 σ),loaded σ H x k j y⟩) q ∧
      q≤21+940*(t+n+2+1) ∧ Panel sc (loaded σ H x k j y) m t n v := by
  have e : v (labelAt σ x)+v (labelAt σ k) ≤ v (labelAt σ j)+v (labelAt σ y) ↔
      v (labelAt σ x)-v (labelAt σ y) ≤ v (labelAt σ j)-v (labelAt σ k) := by grind only
  simpa only [e] using p.branch C I code hx hk hj hy

#print axioms Panel.branch
#print axioms Panel.branchDiff
end WordRAM.Native.Dense

