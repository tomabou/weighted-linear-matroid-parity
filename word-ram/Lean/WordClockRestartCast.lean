import WordClockRestartSeed
namespace WordRAM.Native.Pane.Restart
open Ordinary Probe Lean.Grind ParityCode ForestLine.Executable
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortBill (physical)
open PortController (grand)
open WordRelative.Source
open WordOrbit.Address (axes initial)
open Low32 Low32.Chrono Low32.Chrono.Tint
open Consult.Track Consult.Track.Flow
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {sc:Scalars P} {u:Input F P} {c:Cursor sc u}
  {D N n b f i j k l pc:Nat} {T:TensorBlocks.Table} {H G J:File b} {h:Mem b}
  {σ τ υ:State b f} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {X Y:RollCode.Tape F}

open WordAudit.Foreign.Weave
variable {s t z:Slots} {g w d r:Nat}

namespace Plant
open WordAudit.Clock.Agenda
open WordAudit.Foreign
open StencilPort (header)
open FieldCPU FieldCPU.Arena
open RollCode (pack Tape)
open StencilRelink (Buffer)
variable {B:Ctrl F P} {S:FiveStore.Store F}

open ParityPriceDigits (count)
local notation "NN" => physical u.n
local notation "GG" => grand u

def runCode (d pc:Nat):=Stamp.program pc++emit (combined d) (pc+17)
def finishAt (d pc:Nat):=pc+17+width (combined d)
def charge (N g:Nat):=Stamp.fee N+expense N g

theorem codeLen (d pc:Nat):pc+(runCode d pc).length=finishAt d pc:=by
  rw [runCode,List.length_append,Weave.span,←Nat.add_assoc];rfl

theorem cast (site:Lines b pc (runCode d pc) prog)
    (hd:36<d) (base:index σ (d+5)+NN=D) (num:index σ d=NN) (low:d+5<D)
    (dim:index σ 1=NN) (capped₀:Capped (index σ) n)
    (lim:D+64*NN≤n) (cap:Small b (n+charge NN GG))
    (legal:u.Legal) (cfg:Const H.env) (r:atReg H.env .ti (after c).line.desk.shelf.rows.length)
    (t:atReg H.env .tj (axes (after c)).length):
    ∃υ G q,Run C I prog (atPC σ H pc) (.step (atPC υ G (finishAt d pc))) q ∧ q≤charge NN GG ∧
      Keep H G ∧ atReg G.env .terms NN ∧ υ.data=σ.data ∧ υ.out=σ.out ∧
      Capped (index υ) (n+charge NN GG) ∧ Shelf.Atlas υ D NN GG ∧
      index υ (D+63*NN)=u.g ∧ index υ (D+63*NN+1)=count u ∧
      ∀i,Small b i→freeAt D NN i→index υ i=index σ i:=by
  unfold runCode at site
  obtain ⟨p₀,p₁⟩:=Sweep.split site
  obtain ⟨τ,G,j,step₁,fee₁,k,terms,f⟩:=Stamp.pulse (I:=I) (C:=C) (c:=c) p₀ legal dim cfg r t
  obtain ⟨pos,smallg,_⟩:=WordAudit.sizes legal
  have space:Small b n:=cap.down (Nat.le_add_right _ _)
  have range:Small b (D+48*NN):=space.down (by omega)
  have between (i:Nat) (si:Small b i) (off:i≠10 ∧ i≠11):index τ i=index σ i:=
    f.same i si (by simp [Stamp.targets,off])
  have fit:Capped (index τ) n:=by
    apply capped
    intro i si
    by_cases x:i=10
    · subst i
      have e:index τ 10=u.g:=f.val _ (.head _)
      rw [e];unfold grand ParityPriceDigits.count at smallg;omega
    by_cases y:i=11
    · subst i
      have e:index τ 11=count u:=f.val _ (.tail _ (.head _))
      rw [e];unfold grand at smallg;omega
    rw [between i si ⟨x,y⟩];exact capped₀ i
  have even:=((WordRelative.Source.cycle c).2.2.2.2.1).state.even
  obtain ⟨s,e,a,gg,last,other⟩:=seed hd (u:=u)
    (show index τ (d+5)+NN=D by rw [between _ (space.down (by omega)) (by omega),base])
    ((between d (space.down (by omega)) (by omega)).trans num) low
    ((between 1 (space.down (by omega)) (by decide)).trans dim) (f.val _ (.head _))
    (f.val _ (.tail _ (.head _))) even pos smallg range
  obtain ⟨υ,o,step₂,fee₂,v,data,out,cp⟩:=film (σ:=τ) (C:=C) (I:=I) (H:=G)
    (pc:=pc+17) p₁ e (space.down ((fits hd).trans (by omega))) fit
    (cap.down (by unfold charge;omega))
  have high:Small b (D+63*NN+1):=space.down (by omega)
  refine ⟨υ,G,_,step₁.append step₂,Nat.add_le_add fee₁ fee₂,k,terms,
    data.trans f.data,out.trans f.out,fun i=>(cp i).trans (by unfold charge;omega),
    ⟨pos,smallg,range,?_⟩,(v _ (high.down (by omega))).trans gg,(v _ high).trans last,?_⟩
  · intro j i h
    have sz:=WordAudit.Clock.Agenda.agenda_size (Shelf.height GG) (Shelf.lbuf D NN GG)
      (Shelf.rbuf D NN GG) (Shelf.span GG)
    have l:=(List.getElem?_eq_some_iff.mp h).choose
    have sl:=Shelf.small GG pos
    rw [←Shelf.pattern_eq] at h
    exact (v _ (range.down (by unfold Shelf.cells;unfold Shelf.span at sl;omega))).trans (a _ _ h)
  intro i si free₁
  exact (v i si).trans ((other i free₁).trans (between i si (by unfold freeAt frame retain at free₁;omega)))

#print axioms cast
end Plant

end WordRAM.Native.Pane.Restart

