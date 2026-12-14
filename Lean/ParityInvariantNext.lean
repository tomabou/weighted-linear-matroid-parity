import ParityInvariantPost

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! One common table for every obligation, exposing the next Ledger and
all usable old-interior / waiting-parent consequences at that very table. -/
namespace ParityInvariantNext
open Lean.Grind ParityCode ParityBridge ParityBud ParityPad ParityUnperturb
  ParityCollision ParityDefect ParityInvariantPrice ParityInvariantCuts
  ParityPeelPass ParityConnectWitness ParityInvariant ParityInvariantPost ParityLoop

variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [IntModule P] [LE P] [DecidableLE P] {u : Input F P}
  {sc : Scalars P} {π : Forget Q P} {B B' : List Nat}
  {z : Collision u B B' Q}

structure Follow (u : Input F P) (sc : Scalars P) (π : Forget Q P) (z : Collision u B B' Q) where
  m : Nat → Nat
  inverse : Nat → Nat → F
  h : Nat → Q
  fit : Nat → Nat → F
  basis : Basis (matrix u) u.rows B'
  matched : ParityBR.Match z.graph (fun i => i ∈ (z.R++z.U)++(z.Z++z.W)) m
  updated : Updated z m h
  pivot : ∀ S, ParityInsertAug.Product
    ((B++(z.D++z.U))++C' z) ((rows z)++z.W) S
    (ParityInstall.build (ParitySelect.tags (z.R++z.U) m (replacements z)) m z.M
      (replacements z)) inverse
  represent : Represents (matrix u) u.rows B' z.N' (z.D++T z) (z.E++C' z) (output z inverse) fit
  normalized : ∀ p ∈ gates z, Full (output z inverse) p
  support : Panel (output z inverse) (rows z) (cols z)
  ledger : Ledger u sc π B' z.N' (output z inverse) (post z h)
  df1 : ∀ e ∈ lines u, π.map (amount B' (post z h) e) = target u sc e
  df2 : ∀ i j, output z inverse i j ≠ 0 →
    sep z.dual.S z.dual.q z.dual.cs i j ≤ post z h i + post z h j
  df3 : ∀ k ∈ z.old++z.new,
    post z h (active z k).row + post z h (active z k).col = z.dual.q k
  protectedEq : ParityShieldRound.Protected z.dual z.M (output z inverse) z.N z.N'
    z.D z.E z.W z.H z.Z (replacements z)
  waiting : ∀ J I F₀ R₀ C₀ V₀ V₁ Alt X Y,
    Request z.dual B' z.N' z.R z.Z (z.old.map z.gate) (replacements z) J I F₀ R₀ C₀ V₀ V₁ Alt X Y →
    GoodWitness (output z inverse) z.dual.S z.dual.q z.dual.cs (unsigned z h) X Y

def table (w : Follow u sc π z) := output z w.inverse
def height (w : Follow u sc π z) := post z w.h

theorem renew (h : Trace u sc π z) (carry : Carried z) : Nonempty (Follow u sc π z) := by
  obtain ⟨base,m,G,a,out,matchG,up,pd,rfl,feas,full,⟨fit,repr⟩,keep,waiting⟩ := carry
  have ledger := Ledger.augment (z:=z) (m:=m) (h:=a) (L:=G) h.ledger up pd
  exact ⟨⟨m,G,a,fit,base,matchG,up,pd,repr,full,supported z G,ledger,(summary ledger).2,
    df2 z feas,df3 z h.cuts.nd (m:=m) up,keep,waiting⟩⟩

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

theorem next (h : Trace u sc π z) (base : Basis (matrix u) u.rows B) :
    Nonempty (Follow u sc π z) :=
  renew h (preserve z base (guarded h))

theorem advance (h : Trace u sc π z) (base : Basis (matrix u) u.rows B)
    {r : Prop} (back : Follow u sc π z → 0 < defect B' (lines u) → r) :
    ∃ z' : Collision u B B' Q, (defect B (lines u) = 2 → Last u sc π z') ∧
      (After z' → (Guarded z' → Carried z') → 0 < defect B' (lines u) → r) :=
  ParityInvariant.advance h base (fun _ carried pos =>
    (renew h carried).elim fun t => back t pos)

#print axioms renew
#print axioms next
#print axioms advance
end ParityInvariantNext
