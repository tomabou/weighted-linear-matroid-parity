import WordAuditPrime
import WordFieldSealLight

/-! Read the two archived input dimensions from the live tape, retaining
the numeric buffer and signed file. Code placement is explicit. -/
namespace WordBootPrimeAt
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.Native.Probe (index Lines)
open WordRAM.FieldCPU (Start state)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Seal (kept slot)
open WordAudit.Foreign.Weave (recover emit width cacheCost loadGrand)
open StencilRelink (Buffer)
open StencilPort (header)
open PortController (grand)
open PortBill (physical)
open RollCode (Tape pack)
open TensorBlocks (Table)

set_option maxRecDepth 6200
set_option maxHeartbeats 700000

def text (T : Table) (p : Nat) := emit (recover (header T)) p
def next (T : Table) (p : Nat) := p+width (recover (header T))

theorem placed (T : Table) (prefixCode suffix : List Code) {b p : Nat}
    (len : prefixCode.length=p) (room : Small b (next T p)) :
    Lines b p (text T p) (prefixCode++text T p++suffix) := by
  refine ⟨?_,?_⟩
  · simpa only [text,WordAudit.Foreign.Weave.span,next] using room
  intro i hi
  subst p
  exact WordBootCell.embedded prefixCode (text T prefixCode.length) suffix i hi

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  {u : Input F P} {C : Codec F f} {I : InputROM b f}

omit [Lean.Grind.Field F] [DecidableEq F] in
theorem view {T : Table} {x : Ctrl F P} {X : Tape F} {prog : List Code} {p n N D : Nat}
    (start : Start prog u (pack x X p) n) (fit : Small b n) :
    Shown C x T N D X (lower b C (pack x X p)) n := by
  have eq (i : Nat) (h : Small b i) : index (lower b C (pack x X p)) i=X.ix i := by
    change (idx b (X.ix (idx b i).val)).val=X.ix i
    rw [idx_eq h]
    exact idx_eq (fit.down (start.moves.2 i))
  exact ⟨fun i h _=>eq i h,rfl,rfl,fun i h=>(eq i h).symm ▸ start.moves.2 i⟩

theorem segment (T : Table) {p n D w : Nat} {prog : List Code} {x : Ctrl F P}
    {X : Tape F} {H : File b} {S : FiveStore.Store F}
    (legal : u.Legal) (even : u.m%2=0)
    (L : Lines b p (text T p) prog) (start : Start prog u (pack x X p) n)
    (buf : Buffer T S (physical u.n) w D X)
    (archive : kept D (physical u.n) u X)
    (hi : 27≤X.ix (header T+1)) (room : Small b (n+cacheCost (physical u.n)))
    (headRoom : Small b (header T+5))
    (archiveRoom : Small b (slot D (physical u.n)+1)) :
    ∃ τ t, Run C I prog (state C H (pack x X p)) (.step ⟨τ,H⟩) t ∧
      t≤cacheCost (physical u.n) ∧ τ.pc.val=next T p ∧ index τ 16=grand u ∧
      Shown C x T (physical u.n) D X τ (n+cacheCost (physical u.n)) ∧
      (∀i,Small b i→i≠7→i≠16→i≠17→i≠18→index τ i=X.ix i) := by
  let σ := lower b C (pack x X p)
  have fit : Small b n := room.down (Nat.le_add_right _ _)
  have kn (i : Nat) (h : Small b i) : index σ i=X.ix i := by
    change (idx b (X.ix (idx b i).val)).val=X.ix i
    rw [idx_eq h]
    exact idx_eq (fit.down (start.moves.2 i))
  have hp : σ.pc.val=p := idx_eq (fit.down start.moves.1)
  obtain ⟨τ,q,r,h,j,g,s,l⟩ := loadGrand (C:=C) (I:=I) (H:=H) (view start fit) buf legal even
    ((kn _ (archiveRoom.down (Nat.le_add_right _ _))).trans archive.1)
    ((kn _ archiveRoom).trans archive.2) hi L hp room headRoom
  exact ⟨τ,q,r,h,j,g,s,fun i s a b c d=>(l i s a b c d).trans (kn i s)⟩

#print axioms segment
end WordBootPrimeAt
