import WordClockSelector
import WordGiftLanes
namespace WordAudit.Clock.Agenda
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open StencilPort (header)
open StencilRelink (Buffer)
open RollCode (pack Tape)
open WordRAM.FieldCPU (Start)
open WordRAM.Native.Consult (Display)
open ParityCode Lean.Grind
set_option maxHeartbeats 820000
set_option maxRecDepth 6200
variable {b f pc n D N i j k w p h:Nat} {s t:Slots}
    {F P:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {x : Ctrl F P} {X : RollCode.Tape F} {S : FiveStore.Store F} {T : TensorBlocks.Table} {inp : Input F P}

namespace Selector

def headerAt (h : Nat):= copy 19 1 ⋈ₛ load 17 (h+5) 12 ⋈ₛ find
def warm (N : Nat):= 125*N+26
def safe (i : Nat) := outside i ∧ i≠17 ∧ i≠19

theorem ceiling (low : 30<h) : peak (headerAt h)≤h+5:=by
  have f:peak find=26:=by decide
  have l:peak (advance 17 12)=22:=by decide
  simp only [headerAt,peak,f,load,l,copy,limit,bound];omega

theorem draw (low : 30<h) (base : s (h+5)+N=D) (one : s 1=N):
    ∃t,Paint (headerAt h) s t (warm N) ∧ t 17=D+11*N ∧ t 19=N ∧ t 20=shift D N ∧
      ∀i,safe i→t i=s i:=by
  let u:=write s 19 (s 1)
  have r : Paint (copy 19 1) s u 1:=.act _ _
  have count : u 19=N:=by simp [u,write,one]
  have start : u (h+5)+N=D:=by simp [u,write,show h+5≠19 by omega,base]
  obtain ⟨y,v,a,q⟩:=plus u 17 (h+5) 12 (by decide) (by decide)
  rw [count] at v a
  have y₁ : y 17=D+11*N:=by omega
  have y₂ : y 19=N:=(q _ (by decide) (by decide)).trans count
  obtain ⟨t,k,b,j⟩:=issue y y₁ y₂
  refine ⟨t,(r.join (v.join k)).le (by unfold warm cost;omega),
    (j 17 (.inl (by decide))).trans y₁,(j 19 (.inl (by decide))).trans y₂,b,?_⟩
  intro i z
  rw [j _ z.1,q _ z.2.1 (by have:=z.1;unfold outside at this;omega)]
  simp [u,write,z.2.2]

theorem warmRun (d : Display C x X σ n)
    (buf : Buffer T S N w D X)
    (a : Start prog inp (RollCode.pack x X pc) n) (head : Small b (header T+5))
    (site : Lines b p (emit (headerAt (header T)) p) prog) (pos : σ.pc.val=p)
    (room : Small b (n+warm N)) :
    ∃τ t,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) t ∧ t≤warm N ∧
      τ.pc.val=p+width (headerAt (header T)) ∧ index τ 17=D+11*N ∧ index τ 19=N ∧
      index τ 20=shift D N ∧ (∀i,Small b i→safe i→index τ i=index σ i) ∧ Display C x X τ (n+warm N):=by
  have low : 30<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have cap : Capped (index σ) n:=by
    intro i
    by_cases h:i<27
    · exact d.low i h
    have e : index σ i=index σ (idx b i).val:=by
      rw [index,index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)]
    rw [e]
    by_cases v:(idx b i).val<27
    · exact d.low _ v
    rw [d.fixed _ (idx b i).isLt (.inr (.inr (by omega)))]
    exact a.moves.2 _

  have base : index σ (header T+5)+N=D:=by
    rw [d.fixed _ head (.inr (.inr (by omega)))];exact buf.ptr.symm
  have one : index σ 1=N:=(d.fixed _ (head.down (by omega)) (.inl (by decide))).trans buf.live.factors.dim
  obtain ⟨y,ev,hi,hi',st,off⟩:=draw low base one
  obtain ⟨τ,t,r,pay,after,eq,dat,out⟩:=realize (C:=C) (I:=I) (H:=H)
    ev site (head.down (ceiling low)) pos cap room
  have sm (i : Nat) (li : i≤26):Small b i:=head.down (by omega)
  have fixed (i : Nat) (si : Small b i) (z : safe i):=(eq i si).trans (off i z)
  refine ⟨τ,t,r,pay,after,(eq _ (sm _ (by decide))).trans hi,(eq _ (sm _ (by decide))).trans hi',
    (eq _ (sm _ (by decide))).trans st,fixed,?_,dat.trans d.data,out.trans d.out,?_⟩
  · intro i si v
    exact (fixed i si (by unfold StencilQuiet.Fixed at v;unfold safe outside;omega)).trans (d.fixed i si v)
  intro i li
  rw [eq _ (sm i (by omega))]
  obtain ⟨q,p,le⟩:=ev
  exact (p.boundary cap i).trans (Nat.add_le_add_left le _)

#print axioms warmRun
end Selector
end WordAudit.Clock.Agenda
