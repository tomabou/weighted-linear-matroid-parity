import WordAuditArrow
import WordAuditDress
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

def seven : List Atom := [.inc 10,.inc 10,.inc 10,.inc 10,.inc 10,.inc 10,.inc 10]

def routeTo (h:Nat) (call:Bool) := addresses h ⋈ₛ (if call then linear seven else copy 10 10)

theorem route_run (lo:26<h) (start:s (h+5)+N=D) (size:s h=N) (call:Bool) :
    ∃v,Paint (routeTo h call) s v (addressPrice N+8) ∧
      v 10=saveAt D N+(if call then 7 else 0) ∧ v 25=deckSlot D N ∧ v 26=D+15*N ∧
      ∀i,i≠7→i≠10→i≠25→i≠26→v i=s i:=by
  obtain ⟨v,path,seed,deck,order,keep⟩:=place lo start size
  cases call with
  | false=>exact ⟨v,(path.join (nop v 10)).le (by omega),seed,deck,order,keep⟩
  | true=>
    have run:Paint (linear seven) v (feed v seven) 8:=linear_run _ _
    have fixed(i:Nat)(ne:i≠10):feed v seven i=v i:=by simp [seven,feed,action,target,write,ne]
    exact ⟨_,path.join run,by simp [seven,feed,action,target,result,write,seed],
      (fixed 25 (by decide)).trans deck,(fixed 26 (by decide)).trans order,
      fun i a b c d=>(fixed i b).trans (keep i a b c d)⟩

theorem wiredArgs (state:Shown C ctrl tab N ptr X₀ σ slots)
    (buf:Buffer tab S N W ptr X₀)
    (narrow:27≤X₀.ix (header tab+1)) (call:Bool)
    (L:Lines b pc (emit (routeTo (header tab) call) pc) prog) (start:σ.pc.val=pc)
    (sm:Small b (slots+(addressPrice N+8))) (headerSmall:Small b (header tab+5)) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤addressPrice N+8 ∧
      τ.pc.val=pc+width (routeTo (header tab) call) ∧
      index τ 10=saveAt ptr N+(if call then 7 else 0) ∧
      index τ 25=deckSlot ptr N ∧ index τ 26=ptr+15*N ∧
      Shown C ctrl tab N ptr X₀ τ (slots+(addressPrice N+8)) ∧
      (∀i,Small b i→i≠7→i≠10→i≠25→i≠26→index τ i=index σ i) := by
  have low:=StencilQuiet.low tab
  have edge:=buf.live.rptr
  have shift:=buf.ptr
  have dim:=buf.live.dim
  have cap:Capped (index σ) slots:=by
    intro i
    have e:=state.low _ (idx b i).isLt
    rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e
    exact e
  have size:index σ (header tab)=N:=(state.keep _ (headerSmall.down (by omega))
    (by unfold pinned;omega)).trans dim
  have right:index σ (header tab+5)+N=ptr:=by rw [state.keep _ headerSmall (by unfold pinned;omega),←shift]
  obtain ⟨y,body,a,d,o,keep⟩:=route_run low right size call
  have bound:peak (routeTo (header tab) call)≤header tab+5:=by
    have left:=addresses_peak low
    have short:peak (linear seven)≤10:=by decide
    have tiny:peak (copy 10 10)≤10:=by decide
    cases call <;> simp only [routeTo,peak,ite_true,ite_false,Bool.false_eq_true,Nat.max_le] <;> omega
  obtain ⟨τ,fee,path,pay,after,eq,data,result⟩:=
    realize (C:=C) (I:=I) (H:=H) body L (headerSmall.down bound) start cap sm
  have ok(i:Nat)(le:i≤26):=eq i (headerSmall.down (by omega))
  have same(i:Nat)(si:Small b i)(x:i≠7)(z:i≠10)(p:i≠25)(q:i≠26): index τ i=index σ i:=
    (eq i si).trans (keep i x z p q)
  refine ⟨τ,fee,path,pay,after,(ok 10 (by decide)).trans a,(ok 25 (by decide)).trans d,
    (ok 26 (by decide)).trans o,⟨?_,data.trans state.data,result.trans state.out,?_⟩,same⟩
  · intro i si pin
    refine Eq.trans ?_ (state.keep i si pin)
    exact same i si (by unfold pinned at pin;omega) (by unfold pinned at pin;omega)
      (by unfold pinned at pin;omega) (by unfold pinned at pin;omega)
  intro i si
  obtain ⟨k,run,le⟩:=body
  rw [eq i si]
  exact Nat.le_trans (run.boundary cap i) (Nat.add_le_add_left le slots)

#print axioms wiredArgs
end WordAudit.Foreign.Weave
