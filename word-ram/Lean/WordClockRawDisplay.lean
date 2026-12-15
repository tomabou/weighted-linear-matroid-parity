import WordClockRawTriple
import WordClockTemplateBootstrap
namespace WordAudit.Clock.Raw
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


variable {xs:List Nat} {mark addr value:Nat→Nat} {p q low cap key:Nat} {packed:Bool}
set_option linter.unusedSimpArgs false

open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordClockMin (task role)
open FieldCPU
open Pane (address)
open Native.Alarm (ReadyClock)
open Native.Low32.Deck (flag)
open WordAudit.Clock.Agenda (Card)
open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
set_option linter.unusedSectionVars false
variable {P:Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Sheet F P} {shift:Nat} {name:Nat→Nat}
  {tab:TensorBlocks.Table}

def targets (x:Sheet F P) (lane:Bool):=(task x).xs.filter (fun i=>decide (role x i=if lane then .plus else .idle))
def line (D N:Nat) (r:Bool):=if r then D+82*N else D+86*N

structure Display (σ τ:State b f) (D N shift:Nat) (x:Sheet F P) (name:Nat→Nat):Prop where
  start:index τ 8=D+80*N
  stop:index τ 9=D+80*N+(targets x true).length
  raw:∀j i,(targets x true)[j]?=some i→index τ (D+80*N+j)=shift+name i
  endAt:index τ (D+80*N+(targets x true).length)=0
  entry:∀r j i,(targets x r)[j]?=some i→
    index τ (line D N r+3*j)=address D N (name i) ∧
    index τ (line D N r+3*j+1)=shift+name i ∧ index τ (line D N r+3*j+2)=shift+2*N
  sentinel:∀r,index τ (line D N r+3*(targets x r).length)=0
  reg:index τ 17=D+11*N
  count:index τ 18=(task x).xs.length
  num:index τ 19=N
  same:∀i,Small b i→kept i→(i<D+80*N ∨ D+90*N≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem cardTags (g:Card σ D N shift x name)
    (given:Vacant σ x name D N):
    Template.Census.Tags (index σ) D N ((task x).xs.map name):=by
  intro i h
  by_cases z:i∈(task x).xs.map name
  · obtain ⟨k,mem,rfl⟩:=List.mem_map.mp z
    have e:name k∈(task x).xs.map name:=List.mem_map.mpr ⟨k,mem,rfl⟩
    have value:=(g.slot k mem).2.1
    unfold Pane.address at value
    rw [value];exact ⟨fun _=>False.elim (by omega),fun v=>False.elim (v e)⟩
  have gap:¬ Pane.live x.line name i:=fun v=>z (List.mem_map.mpr v)
  have e:=given i h gap
  unfold Pane.address at e;rw [e];exact ⟨fun _=>z,fun _=>Nat.le_refl _⟩


theorem ordered (x:Sheet F P) (l:Bool):walk l (flag x.line) (task x).xs=targets x l:=by
  unfold walk targets
  congr 1
  funext i
  unfold enough flag role
  cases l <;>cases x.line.desk.s.g.role i <;>
    by_cases h:i∈x.line.desk.shelf.rows <;>simp [h]

theorem fromCard (card:Card σ D N shift x name):
    Table (index σ) (D+15*N) (D+80*N) (task x).xs
      (fun i=>address D N (name i)) (fun i=>shift+name i) (flag x.line):=by
  intro j i h
  have mn:=List.mem_of_getElem? h
  have e:=card.slot i mn
  have lim:=card.bound i mn
  have:=card.low;have:=card.size
  have q:=(List.getElem?_eq_some_iff.mp h).choose
  rw [e.2.1]
  exact ⟨by omega,by omega,card.addr _ _ h,by simp only [address];omega,by simp only [address];omega,
    e.1,by omega,by omega,e.2.2.2.1⟩

theorem counted (ok:ReadyClock sc u x) (card:Card σ D N shift x name)
    (vac:Vacant σ x name D N) (base:index σ (header tab+5)+N=D) (num:index σ 1=N)
    (zero:index σ 2=0) (ptr:index σ 20=shift+N) (pos:0<N):
    ∃s,Paint (script (header tab)) (index σ) s (price N) ∧ 
      Done s D N shift (task x).xs (fun i=>address D N (name i))
        (fun i=>shift+name i) (flag x.line) ∧
      ∀i,kept i → (i<D+80*N ∨ D+90*N≤i) → s i=index σ i:=by
  have low:=card.low
  have uniq:(task x).xs.Nodup:=ok.1.state.mounted.st.armed.ready.live.sparse.1
  have uniq':((task x).xs.map name).Nodup:=uniq.map_on card.inject
  have fit (i:Nat) (m:i∈(task x).xs.map name):i<N:=by
    obtain ⟨k,h,rfl⟩:=List.mem_map.mp m;exact card.bound _ h
  have hi:34<header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  obtain ⟨s,a,b,c,d,same⟩:=Template.Census.setup (index σ) _ uniq' fit (by omega)
    (cardTags card vac) (header tab) hi base num
  rw [List.length_map] at c
  have start:Ready s D N shift (task x).xs (fun i=>address D N (name i))
      (fun i=>shift+name i) (flag x.line):=by
    refine ⟨by omega,card.size,(same _ (by unfold Template.Census.free;decide)).trans zero,b,c,d,
      (same _ (by unfold Template.Census.free;decide)).trans ptr,?_⟩
    intro j i yes
    obtain ⟨q,w,e,r,t,y,u,v,g⟩:=fromCard card _ _ yes
    rw [same _ (by unfold Template.Census.free;omega),same _ (by unfold Template.Census.free;omega),
      same _ (by unfold Template.Census.free;omega),same _ (by unfold Template.Census.free;omega)]
    exact ⟨q,w,e,r,t,y,u,v,g⟩
  obtain ⟨z,m,k,f⟩:=batch start pos
  exact ⟨z,a.join m,k,fun i h y=>(f _ h y).trans (same _ (by unfold kept at h;unfold Template.Census.free;omega))⟩
#print axioms counted
end WordAudit.Clock.Raw
