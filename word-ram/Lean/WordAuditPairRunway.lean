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


def runway (h:Nat) := copy 7 9 ⋈ₛ shiftBy h 26 61 ⋈ₛ copy 19 h ⋈ₛ copy 9 7
def runwayCost (N:Nat):=244*N+127

theorem runway_run (lo:26<h) (start:s (h+5)+N=D) (size:s h=N):
    ∃v,Paint (runway h) s v (runwayCost N) ∧
      v 19=N ∧ v 26=D+60*N ∧ ∀i,i≠7→i≠19→i≠26→v i=s i:=by
  let x:=write s 7 (s 9)
  have push:Paint (copy 7 9) s x 1:=.act _ _
  have cap:x (h+5)+N=D:=by simp [x,write,show h+5≠7 by omega,start]
  have sc:x h=N:=by simp [x,write,show h≠7 by omega,size]
  obtain ⟨t,m,eq,fr⟩:=arrow lo (i:=26) (by decide) (by decide) cap sc 61
  let z:=write t 19 (t h)
  have put:Paint (copy 19 h) t z 1:=.act _ _
  let y:=write z 9 (z 7)
  have pop:Paint (copy 9 7) z y 1:=.act _ _
  refine ⟨y,push.join (m.join (put.join pop)) |>.le (by unfold runwayCost;omega),?_,?_,?_⟩
  · change t h=N
    rw [fr h (by omega) (by omega),sc]
  · change t 26=_
    omega
  intro i a b c
  by_cases d:i=9
  · subst i;change t 7=_
    rw [fr 7 (by decide) (by decide)]
    rfl
  simp [y,write,d,z,b,fr i c d,x,a]

theorem runwayArgs (state:Shown C ctrl tab N ptr X₀ σ slots)
    (buf:Buffer tab S N W ptr X₀)
    (narrow:27≤X₀.ix (header tab+1))
    (L:Lines b pc (emit (runway (header tab)) pc) prog) (start:σ.pc.val=pc)
    (sm:Small b (slots+(runwayCost N))) (headerSmall:Small b (header tab+5)) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤runwayCost N ∧
      τ.pc.val=pc+width (runway (header tab)) ∧
      index τ 19=N ∧ index τ 26=ptr+60*N ∧
      Shown C ctrl tab N ptr X₀ τ (slots+(runwayCost N)) ∧
      (∀i,Small b i→i≠7→i≠19→i≠26→index τ i=index σ i) := by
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
  obtain ⟨y,body,a,o,keep⟩:=runway_run low right size
  have bound:peak (runway (header tab))≤header tab+5:=by
    have short:=times_peak (i:=26) (by omega) low 61
    simp [runway,shiftBy,copy,peak,limit,bound,short]
    all_goals omega
  obtain ⟨τ,fee,path,pay,after,eq,data,result⟩:=
    realize (C:=C) (I:=I) (H:=H) body L (headerSmall.down bound) start cap sm
  have ok(i:Nat)(le:i≤26):=eq i (headerSmall.down (by omega))
  have same(i:Nat)(si:Small b i)(x:i≠7)(z:i≠19)(q:i≠26): index τ i=index σ i:=
    (eq i si).trans (keep i x z q)
  refine ⟨τ,fee,path,pay,after,(ok 19 (by decide)).trans a,
    (ok 26 (by decide)).trans o,⟨?_,data.trans state.data,result.trans state.out,?_⟩,same⟩
  · intro i si pin
    refine Eq.trans ?_ (state.keep i si pin)
    exact same i si (by unfold pinned at pin;omega) (by unfold pinned at pin;omega)
      (by unfold pinned at pin;omega)
  intro i si
  obtain ⟨k,run,le⟩:=body
  rw [eq i si]
  exact Nat.le_trans (run.boundary cap i) (Nat.add_le_add_left le slots)

#print axioms runwayArgs
end WordAudit.Foreign.Weave
