import WordAuditRecover
import WordAuditSetArgs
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



open StencilRelink (Buffer)

variable {tab:TensorBlocks.Table} {X₀:Tape F} {P₀:Type} {ctrl:Ctrl F P₀} {ptr:Nat}
  {S:FiveStore.Store F} {W:Nat}


open PortController (grand)

open PortBill (physical)
variable {Q:Type} {u:Input F Q}

theorem recover_peak (lo:26<h) : peak (recover h)≤h+5:=by
  have upper:=times_peak (i:=16) (by omega) lo 64
  have narrow:peak (linear grab ⋈ₛ Weave.count 16 18 ⋈ₛ copy 9 17 ⋈ₛ
    Weave.count 16 18 ⋈ₛ copy 9 7)≤18:=by decide
  change max (peak (copy 7 9)) (max (peak (shiftBy h 16 64)) _)≤_
  have part:peak (shiftBy h 16 64)≤h+5:=by simp [shiftBy,copy,peak,limit,bound,upper];omega
  have tiny:peak (copy 7 9)≤9:=by decide
  omega

theorem loadGrand (state:Shown C ctrl tab (physical u.n) ptr X₀ σ slots)
    (buf:Buffer tab S (physical u.n) W ptr X₀)
    (legal:u.Legal) (even:u.m%2=0)
    (ix:index σ (ptr+63*physical u.n)=u.g)
    (tag:index σ (ptr+63*physical u.n+1)=ParityPriceDigits.count u)
    (narrow:27≤X₀.ix (header tab+1))
    (L:Lines b pc (emit (recover (header tab)) pc) prog) (start:σ.pc.val=pc)
    (sm:Small b (slots+cacheCost (physical u.n))) (headerSmall:Small b (header tab+5)) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤cacheCost (physical u.n) ∧
      τ.pc.val=pc+width (recover (header tab)) ∧ index τ 16=grand u ∧
      Shown C ctrl tab (physical u.n) ptr X₀ τ (slots+cacheCost (physical u.n)) ∧
      (∀i,Small b i→i≠7→i≠16→i≠17→i≠18→index τ i=index σ i) := by
  have low:=StencilQuiet.low tab
  have edge:=buf.live.rptr
  have shift:=buf.ptr
  have dim:=buf.live.dim
  have cap:Capped (index σ) slots:=by
    intro i
    have e:=state.low _ (idx b i).isLt
    rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e
    exact e
  have size:index σ (header tab)=physical u.n:=(state.keep _ (headerSmall.down (by omega))
    (by unfold pinned;omega)).trans dim
  have right:index σ (header tab+5)+physical u.n=ptr:=by
    rw [state.keep _ headerSmall (by unfold pinned;omega),←shift]
  obtain ⟨y,body,val,keep⟩:=recover_run low right size (by omega) ix (m:=u.m/2) tag
    (by unfold physical;have:=legal.2.1;omega)
  have eqg:y 16=grand u:=by
    unfold grand ParityPriceDigits.count
    rw [val]
    omega
  obtain ⟨τ,fee,path,pay,after,eq,data,result⟩:=
    realize (C:=C) (I:=I) (H:=H) body L (headerSmall.down (recover_peak low)) start cap sm
  have same(i:Nat)(si:Small b i)(x:i≠7)(z:i≠16)(p:i≠17)(q:i≠18): index τ i=index σ i:=
    (eq i si).trans (keep i x z p q)
  refine ⟨τ,fee,path,pay,after,(eq 16 (headerSmall.down (by omega))).trans eqg,
    ⟨?_,data.trans state.data,result.trans state.out,?_⟩,same⟩
  · intro i si pin
    refine Eq.trans ?_ (state.keep i si pin)
    exact same i si (by unfold pinned at pin;omega) (by unfold pinned at pin;omega)
      (by unfold pinned at pin;omega) (by unfold pinned at pin;omega)
  intro i si
  obtain ⟨k,run,le⟩:=body
  rw [eq i si]
  exact Nat.le_trans (run.boundary cap i) (Nat.add_le_add_left le slots)

#print axioms loadGrand
end WordAudit.Foreign.Weave
