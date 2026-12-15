import WordCPURestricted
import WordBootTime
import WordAuditRate

/-! Numerical end-to-end accounting for a verified native run.
The premises here are bounds on one linked bytecode image; this module does
not implement any of the driver or loading obligations. -/
namespace WordRAM.Native
open Lean.Grind Ordinary ParityCode WordRAM WordRAM.WordTime
open PortController (grand)
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def invoiceScale (c₀ c₁ c₂ : Nat) := c₀+152*c₁+c₂

theorem invoiceBounds {m n g w d c₀ c₁ c₂ start rate renew : Nat}
    (gdim : g≤2*n)
    (initial : start≤c₀*(max 1 m)*n*n*w*(logUnit n)^d)
    (each : rate≤c₁*n*w*(logUnit n)^d)
    (again : renew≤c₂*n*n*w*(logUnit n)^d) :
    start+(m/2-1)*(rate*(76*g)+renew)≤
      invoiceScale c₀ c₁ c₂*(max 1 m)*n*n*w*(logUnit n)^d := by
  let L := (logUnit n)^d
  have g' : 76*g≤152*n := by omega
  have step : rate*(76*g)≤(152*c₁)*n*n*w*L := by
    calc
      _ ≤ (c₁*n*w*L)*(152*n) := Nat.mul_le_mul each g'
      _ = _ := by ring
  have phase : rate*(76*g)+renew≤(152*c₁+c₂)*n*n*w*L := by
    have z:=Nat.add_le_add step again
    simpa only [Nat.add_mul] using z
  have count : m/2-1≤max 1 m :=
    Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.div_le_self ..) (le_max_right _ _))
  calc
    _ ≤ c₀*(max 1 m)*n*n*w*L+max 1 m*((152*c₁+c₂)*n*n*w*L) :=
      Nat.add_le_add initial (Nat.mul_le_mul count phase)
    _ = _ := by unfold invoiceScale; ring

theorem width_normalize {g n : Nat} (cap : g≤2*n) :
    WordAudit.blockWidth g ≤ 2*WordAudit.blockWidth n := by
  let width := n.sqrt+1
  have w : n<width*width := Nat.lt_succ_sqrt n
  unfold WordAudit.blockWidth
  change g.sqrt+1≤2*width
  by_contra neg
  have j : 2*width≤g.sqrt := by omega
  have z := Nat.le_trans (Nat.mul_le_mul j j) (Nat.sqrt_le g)
  rw [show 2*width*(2*width)=4*(width*width) by ring] at z
  omega

variable {F P : Type} {b f : Nat} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {C : Codec F f} {I : InputROM b f} {prog : List Code} {T : TensorBlocks.Table}
  {sc : Scalars P} {u : Input F P}
  {rate renew start w d k c₀ c₁ c₂ : Nat}

theorem grand_of_full (full : WordRelative.Source.Full u) : grand u≤2*u.n := by
  have le : u.m≤u.n := by
    rcases full with a | a
    · omega
    exact a.2.1
  unfold grand ParityPriceDigits.count Input.n at *
  omega

/-- Positive epsilon can be achieved by taking any natural k with
1/(2*k) ≤ epsilon. The zero-row case is charged one row. -/
theorem Restricted.invoice (L : Restricted T C I prog sc u rate renew)
    (boot : Loading L start) (full : WordRelative.Source.Full u) (hn : 1≤u.n) (hk : 0<k)
    (width : w*w≤4*u.n)
    (bootFee : start≤c₀*max 1 u.m*u.n*u.n*w*(logUnit u.n)^d)
    (tickFee : rate≤c₁*u.n*w*(logUnit u.n)^d)
    (renewFee : renew≤c₂*u.n*u.n*w*(logUnit u.n)^d) :
    ∃ o p, Run C I prog (cold C I) (.finish o) p ∧
      reveal o = WordRelative.Source.dispatch T sc u full ∧ u.right (reveal o) ∧
      p^(2*k)≤((coefficient (invoiceScale c₀ c₁ c₂) d k)*max 1 u.m)^(2*k)*u.n^(5*k+1) := by
  obtain ⟨o,p,run,eq,ans,bill⟩:=L.all full boot
  exact ⟨o,p,run,eq,ans,envelope hk hn width
    (Nat.le_trans bill (invoiceBounds (grand_of_full full) bootFee tickFee renewFee))⟩

#print axioms invoiceBounds
#print axioms Restricted.invoice
#print axioms width_normalize
end WordRAM.Native
