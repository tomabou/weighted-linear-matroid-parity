import WordClockTransient
namespace WordAudit.Clock.Agenda.Shelf.Transient
open WordAudit.Clock.Agenda.Primer
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}



open Shelf (height span lbuf rbuf mark links cells)
open WordAudit.Foreign.Agenda (seed)
open WordAudit.Clock.Template (plusBy addBy)
variable {g h z m p q:Nat}
set_option linter.unusedSectionVars false



open FieldCPU.Repair.Reseat.LabelMap (restoreLoop)
structure Keep (σ τ:State b f) (D N:Nat) :Prop where
  data:τ.data=σ.data
  out:τ.out=σ.out
  kept:∀i,Small b i→safe i→(i<D ∨ D+2*N≤i)→index τ i=index σ i

structure Vault (τ:State b f) (D N g:Nat):Prop where
  saved:∃σ:State b f,Atlas σ D N g ∧ ∀i<2*N,index τ (vault D N+i)=index σ (cells D N+i)

theorem Vault.keep (a:Vault σ D N g)
    (off:∀j,D+103*N≤j→j<D+105*N→index τ j=index σ j):Vault τ D N g:=by
  obtain ⟨v,a,r⟩:=a.saved
  exact ⟨v,a,fun i hi=>(off _ (by unfold vault;omega) (by unfold vault;omega)).trans (r i hi)⟩

def take (h:Nat):=script h 25 24
def put (h:Nat):=script h 24 25

theorem widthTake (h:Nat):width (take h)=551:=by rfl
theorem widthPut (h:Nat):width (put h)=551:=by rfl

theorem peaks (lo:26<h) : peak (take h)≤h+5 ∧ peak (put h)≤h+5:=by
  have x:peak (prep h)≤h+5:=by
    have w:peak (plusBy 25 24 1 61 ⋈ₛ copy 9 23 ⋈ₛ copy 21 10 ⋈ₛ copy 22 11)≤26:=by decide
    have y:peak (copy 23 9)≤26:=by decide
    have z:peak (times 24 1 43)≤26:=by decide
    have j:peak (copy 24 (h+5))≤h+5:=by simp [copy,peak,limit,bound];omega
    change max (peak (copy 23 9)) (max (max (peak (copy 24 (h+5))) (peak (times 24 1 43)))
      (peak (plusBy 25 24 1 61 ⋈ₛ copy 9 23 ⋈ₛ copy 21 10 ⋈ₛ copy 22 11)))≤_
    omega
  have a:peak (direct 25 24 ⋈ₛ restoreLoop ⋈ₛ finish)≤26:=by decide
  have b:peak (direct 24 25 ⋈ₛ restoreLoop ⋈ₛ finish)≤26:=by decide
  change max (peak (prep h)) (peak (direct 25 24 ⋈ₛ restoreLoop ⋈ₛ finish))≤_ ∧
    max (peak (prep h)) (peak (direct 24 25 ⋈ₛ restoreLoop ⋈ₛ finish))≤_
  omega

theorem capture (L:Lines b pc (emit (take h) pc) prog) (here:σ.pc.val=pc)
    (lo:26<h) (base:index σ (h+5)+N=D) (size:index σ 1=N)
    (cap:Small b (h+5)) (lim:Small b (D+105*N)) (bound:Capped (index σ) n)
    (sm:Small b (n+cost N)) (a:Atlas σ D N g):
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤cost N ∧
      τ.pc.val=pc+width (take h) ∧ Keep σ τ (vault D N) N ∧
      Vault τ D N g ∧ Atlas τ D N g:=by
  have pos:=a.okay
  have small:=a.small
  obtain ⟨v,P,B,E⟩:=block (dst:=25) (src:=24) (p:=vault D N) (q:=cells D N)
    (by decide) (by decide) size base lo (by unfold vault;omega) (by unfold cells;omega)
    (by unfold cells vault;omega) (fun _ _ y=>y) (fun _ y _=>y)
  obtain ⟨τ,c,path,pay,done,eq,data,out⟩:=realize (C:=C) (I:=I) (H:=H) P L
    (cap.down (peaks lo).1) here bound sm
  have kept:Keep σ τ (vault D N) N:=⟨data,out,fun i si s m=>(eq _ si).trans (E _ s m)⟩
  refine ⟨τ,c,path,pay,done,kept,⟨σ,a,?_⟩,a.keep ?_⟩
  · intro i l
    exact (eq _ (lim.down (by unfold vault;omega))).trans (B i l)
  intro i l h
  have bound:=(Shelf.small g pos).2.1
  unfold links at h
  unfold cells at l h
  exact kept.kept _ (lim.down (by omega)) (by unfold safe;omega) (by unfold vault;omega)

theorem recover (L:Lines b pc (emit (put h) pc) prog) (here:σ.pc.val=pc)
    (lo:26<h) (base:index σ (h+5)+N=D) (size:index σ 1=N)
    (cap:Small b (h+5)) (lim:Small b (D+105*N)) (bound:Capped (index σ) n)
    (sm:Small b (n+cost N)) (a:Vault σ D N g):
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤cost N ∧
      τ.pc.val=pc+width (put h) ∧ Keep σ τ (cells D N) N ∧ Atlas τ D N g:=by
  obtain ⟨old,oldView,saved⟩:=a.saved
  have pos:=oldView.okay
  have small:=oldView.small
  obtain ⟨v,P,B,E⟩:=block (dst:=24) (src:=25) (p:=cells D N) (q:=vault D N)
    (by decide) (by decide) size base lo (by unfold cells;omega) (by unfold vault;omega)
    (by unfold cells vault;omega) (fun _ y _=>y) (fun _ _ y=>y)
  obtain ⟨τ,c,path,pay,done,eq,data,out⟩:=realize (C:=C) (I:=I) (H:=H) P L
    (cap.down (peaks lo).2) here bound sm
  have kept:Keep σ τ (cells D N) N:=⟨data,out,fun i si s m=>(eq _ si).trans (E _ s m)⟩
  refine ⟨τ,c,path,pay,done,kept,oldView.keep ?_⟩
  intro i l h
  have bound:=(Shelf.small g pos).2.1
  unfold links at h
  obtain ⟨j,r,rfl⟩:∃j,j<2*N ∧ i=cells D N+j:=⟨i-cells D N,by omega,by omega⟩
  exact (eq _ (lim.down (by unfold cells;omega))).trans ((B j r).trans (saved j r))

#print axioms capture
#print axioms recover
end WordAudit.Clock.Agenda.Shelf.Transient
