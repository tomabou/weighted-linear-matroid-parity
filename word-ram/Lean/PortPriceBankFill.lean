import PortPriceBankLaunch

/-! Overlay the published prefix in the destination bank. All other
machine state is independent; no proof of a later price is an argument. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart PortController PortPivot PortEvent SinglePortStart ParityCode
open ParityPrice (Lex)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z : Ctrl F P} (D : Job F P)

def expected (j : Nat) : Lex P :=
  if j<span D.u then resumeH D.u D.sc D.x D.d j else 0

def cell (x : Ctrl F P) (j : Nat) : Lex P :=
  ⟨x.value (D.bank+2*j),x.value (D.bank+2*j+1)⟩

def Filled (x : Ctrl F P) (pairs : Nat) : Prop :=
  ∀ j<2*pairs, cell D x j=expected D j

theorem empty : Filled D x 0 := by intro j h; omega

theorem reindex {k : Nat} (h : Filled D x k) (v : y.value=x.value) : Filled D y k := by
  intro j hj
  simpa [cell,v] using h j hj

theorem commit {k : Nat} (h : Filled D x k)
    (w : Committed x y (D.bank+4*k) (expected D (2*k)) (expected D (2*k+1))) :
    Filled D y (k+1) := by
  have bank : 16≤D.bank := by unfold Job.bank;omega
  intro j hj
  by_cases old : j<2*k
  · have b := h j old
    unfold cell at b ⊢
    rw [w.preserve _ (by omega) (.inl (by omega)),w.preserve _ (by omega) (.inl (by omega))]
    exact b
  · have e : j=2*k ∨ j=2*k+1 := by omega
    rcases e with rfl|rfl
    · apply ParityPrice.ext
      · exact (show y.value (D.bank+2*(2*k)) = _ by rw [show 2*(2*k)=4*k by omega]; exact w.main)
      · exact (show y.value (D.bank+2*(2*k)+1) = _ by rw [show 2*(2*k)=4*k by omega]; exact w.aux)
    · apply ParityPrice.ext
      · unfold cell; rw [show D.bank+2*(2*k+1)=D.bank+4*k+2 by omega]; exact w.otherMain
      · unfold cell; rw [show D.bank+2*(2*k+1)+1=D.bank+4*k+3 by omega]; exact w.otherAux

theorem normalExpected {k : Nat} (h : k<ParityPriceDigits.count D.u) :
    expected D (2*k)=resumeH D.u D.sc D.x D.d (2*k) ∧
    expected D (2*k+1)=resumeH D.u D.sc D.x D.d (2*k+1) := by
  have z := totalColumns D.u D.even
  unfold grand at z
  exact ⟨ite_eq_left (by omega),ite_eq_left (by omega)⟩

theorem launchExpected {i : Nat} (h : i<D.u.m) :
    expected D (2*(ParityPriceDigits.count D.u+i))=resumeH D.u D.sc D.x D.d (root D.u i) ∧
    expected D (2*(ParityPriceDigits.count D.u+i)+1)=resumeH D.u D.sc D.x D.d (root D.u i+1) := by
  have z := totalColumns D.u D.even
  unfold grand at z
  rw [launchIndex D.u D.even]
  exact ⟨ite_eq_left (by omega),ite_eq_left (by omega)⟩

end PortChart.PriceBank
