import WordAuditVest
import WordAuditStowed
namespace WordAudit.Foreign.Weave
open WordRAM WordRAM.Native WordRAM.Ordinary
open Merge (Loaded)
open Agenda (agenda job seed)
open Bisect (tree)
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 1900000
set_option maxRecDepth 5700
variable {b f g a c e n h d p q t k i j m r u v w z X Y Z:Nat}
variable {xs ys zs:List Nat}

variable {s t' u':Slots} {c' d':Plot} {o:Atom} {pc:Nat}

variable {y:Slots} {l:Nat}

variable {D A T P Q:Nat}

variable {N:Nat}

variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F w} {I:InputROM b w}
    {σ τ υ:State b w} {H:File b} {prog:List Code} {charge slots:Nat}

open FiveIndexCost (depth)
open WordRAM.FieldCPU.Arena (Shown pinned)
open StencilPort (header)
open RollCode (Tape)
open ParityRectRun

def prepare := descend ⋈ₛ ascend
def openingCost (g:Nat) := budget g+36

variable {tab:TensorBlocks.Table} {X₀:Tape F} {P₀:Type} {ctrl:Ctrl F P₀} {ptr:Nat}

theorem mounted (pos:0<g) (lo:26<a) (base:index σ 10=a) (src:index σ 16=g)
    (L:Lines b pc (emit prepare pc) prog) (start:σ.pc.val=pc)
    (state:Shown C ctrl tab N ptr X₀ σ slots) (sm:Small b (slots+openingCost g))
    (left:ptr+N*9≤a) (right:a+8+800*g≤X₀.ix (header tab+1)) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤openingCost g ∧
      τ.pc.val=pc+width prepare ∧
      Stowed τ (a+8) (root g (a+8)) (firstAt g (a+8)) (nextAt g (a+8)) (depth (6*g)) (len g) ∧
      Shown C ctrl tab N ptr X₀ τ (slots+openingCost g) ∧
      (∀i,Small b i→26<i→(i<a∨a+8+800*g≤i)→index τ i=index σ i) := by
  have size:Capped (index σ) slots:=by
    intro i
    have e:=state.low _ (idx b i).isLt
    rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e
    exact e
  have square:g≤g*g:=by simpa using Nat.mul_le_mul_left g pos
  have fit:Small b (a+8+800*g):=sm.down (by have:=size 10;unfold openingCost budget;omega)
  have space:=room_for pos (by omega) fit
  obtain ⟨v,save,ready,stack,safe⟩:=down space pos lo base src
  obtain ⟨y,pop,rest,keep⟩:=up lo ready stack
  have exec:Paint prepare (index σ) y (openingCost g):=(save.join pop).le (by unfold openingCost;omega)
  have ok:Small b (peak prepare):=fit.down (by
    have upper:peak prepare≤26:=by decide
    omega)
  obtain ⟨τ,fee,path,afford,finish,eq,data,out⟩:=realize (C:=C) (I:=I) (H:=H) exec L ok start size sm
  obtain ⟨j,run,le⟩:=save
  have prior (i:Nat)(si:Small b i):index (view σ v pc) i=v i:=
    index_at si (sm.down (Nat.le_trans (run.boundary size i) (by unfold openingCost;omega)))
  have template:=shape space ready prior
  have stow:Stowed τ (a+8) (root g (a+8)) (firstAt g (a+8)) (nextAt g (a+8)) (depth (6*g)) (len g):=by
    refine template.stowed.keep ?_
    intro i si held _ _
    rw [eq i si,prior i si,keep i (by have:=template.root;omega)]
  have stable (i:Nat) (si:Small b i) (hi:26<i) (off:i<a∨a+8+800*g≤i): index τ i=index σ i:=by
    rw [eq i si,keep i (by omega),safe i hi off]
  refine ⟨τ,fee,path,afford,finish,stow,⟨?_,data.trans state.data,out.trans state.out,?_⟩,stable⟩
  · intro i si pin
    refine Eq.trans ?_ (state.keep i si pin)
    have min:=StencilQuiet.low tab
    rcases pin with h|h|h|h
    · rw [eq i si,rest i (.inl h)]
    · rw [eq i si,rest i (.inr h)]
    · exact stable i si (by omega) (.inl (by omega))
    exact stable i si (by omega) (.inr (by omega))
  intro i si
  obtain ⟨k,path,le⟩:=exec
  rw [eq i si]
  exact Nat.le_trans (path.boundary size i) (Nat.add_le_add_left le slots)

#print axioms mounted
end WordAudit.Foreign.Weave
