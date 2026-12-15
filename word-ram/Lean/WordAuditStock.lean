import WordAuditDress
import WordAuditLocker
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

variable {tab:TensorBlocks.Table} {X₀:Tape F} {P₀:Type} {ctrl:Ctrl F P₀} {ptr:Nat}


def provision := prepare ⋈ₛ packUp
def once (g:Nat) := openingCost g+25

theorem stocked (pos:0<g) (lo:26<a) (base:index σ 10=a) (src:index σ 16=g)
    (L:Lines b pc (emit provision pc) prog) (start:σ.pc.val=pc)
    (state:Shown C ctrl tab N ptr X₀ σ slots) (sm:Small b (slots+once g))
    (code:Address.static (WordRAM.FieldCPU.erase prog)≤slots)
    (left:ptr+N*9≤a) (right:a+8+800*g≤X₀.ix (header tab+1)) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤once g ∧
      τ.pc.val=pc+width provision ∧
      Vault τ a (root g (a+8)) (firstAt g (a+8)) (nextAt g (a+8)) (depth (6*g)) (len g) ∧
      Shown C ctrl tab N ptr X₀ τ (slots+once g) ∧
      (∀i,Small b i→26<i→(i<a∨a+8+800*g≤i)→index τ i=index σ i) := by
  have spans:Lines b pc ((emit prepare pc)++emit packUp (pc+width prepare)) prog:=L
  obtain ⟨head,tail⟩:=Notify.segments spans
  rw [span] at tail
  obtain ⟨v,k,body,pay,atPC,h,live,off⟩:=mounted (I:=I) (H:=H) pos lo base src head start
    state (sm.down (by unfold once;omega)) left right
  have size:Capped (index v) (slots+openingCost g):=by
    intro i
    have e:=live.low _ (idx b i).isLt
    rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e
    exact e
  obtain ⟨τ,c,last,bill,ret,valid,safe,data,out⟩:=h.lock (C:=C) (I:=I) (H:=H) lo
    (by unfold root;omega) (by unfold firstAt stopAt root;omega)
    (by unfold nextAt firstAt stopAt root;omega) tail atPC size (sm.down (by unfold once;omega))
  have run:=body.append last
  have cap: k+c≤once g:=by unfold once;omega
  have final:τ.pc.val=pc+width provision:=by rw [ret,provision,width,Nat.add_assoc]
  refine ⟨τ,_,run,cap,final,valid,⟨?_,data.trans live.data,out.trans live.out,?_⟩,?_⟩
  · intro i si pin
    refine Eq.trans ?_ (live.keep i si pin)
    have min:=StencilQuiet.low tab
    rcases pin with h|h|h|h <;> exact safe i si (by omega) (by omega)
  · intro i si
    have s:WordRAM.FieldCPU.Arena.Low v (slots+openingCost g):=by
      intro i
      have e:=live.low _ i.isLt
      rw [index,show idx b i.val=i from Fin.ext (idx_eq i.isLt)] at e
      exact e
    exact Nat.le_trans (WordRAM.FieldCPU.Arena.bound s (Nat.le_trans code (Nat.le_add_right _ _))
      last (idx b i)) (by unfold once;omega)
  intro i si hi range
  exact (safe i si (by omega) (by omega)).trans (off i si hi range)

#print axioms stocked
end WordAudit.Foreign.Weave
