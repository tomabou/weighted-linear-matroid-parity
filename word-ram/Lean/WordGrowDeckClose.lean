import WordGrowDeckPrime
namespace WordAudit.Foreign.Weave.Decking
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRAM WordRAM.Native WordRAM.Ordinary
open Probe (index Lines)
open WordOrbit.Address (axes)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open FieldCPU.Repair.Reseat (At)
open StencilPort (header)
open StencilRelink (Buffer)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8300
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {x:Sheet F P} {pc top b f k h D N n B g:Nat}
  {σ τ υ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {X:RollCode.Tape F} {name:Nat→Nat} {xs:List Nat} {c:Plot} {s:Slots}
variable {T:TensorBlocks.Table} {G:Ctrl F P} {S:FiveStore.Store F} {w:Nat}
variable {η:State b f} {o:Nat}

def finalStep:=Clock.Bind.raise ⋈ₛ copy 26 25
def finalAt (pc:Nat):=emit finalStep pc
theorem finalLen (pc:Nat):(finalAt pc).length=7:=by rw [finalAt,span];rfl

theorem raised (s:Slots):
    ∃t,Paint finalStep s t 7 ∧ (∀i,Clock.Bind.low i→t i=s (Clock.Bind.slot i)) ∧
      t 26=s 25 ∧ ∀i,¬Clock.Bind.low i→i≠26→t i=s i:=by
  obtain ⟨v,r,read,h⟩:=Clock.Bind.resume s
  let t:=write v 26 (v 25)
  have a:Paint (copy 26 25) v t 1:=.act _ _
  refine ⟨t,r.join a,?_,h 25 (by unfold Clock.Bind.low;decide),?_⟩
  · intro i mi
    have ne:i≠26:=by unfold Clock.Bind.low at mi;omega
    simp [t,write,ne,read i mi]
  intro i mi j
  simp [t,write,j,h i mi]

theorem close (C:Codec F f) (I:InputROM b f) (H:File b)
    (site:At pc (finalAt pc) prog) (sm:Small b (pc+7)) (start:υ.pc.val=pc)
    (st:Clock.Bind.Primed C G T D N u X n k σ)
    (low:40<header T) (hd:header T≤D) (high:D+64*N≤X.ix (header T+1))
    (saved:Clock.Bind.Saved (index σ) (index τ)) (addr:index τ 25=D+60*N)
    (keep:∀i,Small b i→wide D N i→index τ i=index σ i)
    (data:τ.data=σ.data) (out:τ.out=σ.out)
    (after:Exact.Pane.Held τ υ D N)
    (atlas:Atlas υ D N (grand u)) (num:index υ 19=N)
    (pre:Capped (index υ) o) (cap:Small b (o+7)):
    ∃η j,Run C I prog ⟨υ,H⟩ (.step ⟨η,H⟩) j ∧ j≤7 ∧ η.pc.val=pc+7 ∧
      FieldCPU.Arena.Shown C G T N D X η (o+7) ∧ OnHeader η X D N ∧ Atlas η D N (grand u) ∧
      index η 19=N ∧ index η 26=D+60*N ∧ index η 25=D+60*N ∧
      (∀i,Small b i→(i=14∨i=15∨i=16∨i=24∨i=25∨i=30∨i=31)→index η i=index τ i):=by
  have thin:=atlas.small
  have pos:=atlas.okay
  have small (i:Nat) (le:i≤40):Small b i:=atlas.room.down (by omega)
  obtain ⟨t,r,rest,put,held⟩:=raised (index υ)
  obtain ⟨η,j,step,fee,pc₀,eq,dd,oo⟩:=realize (C:=C) (I:=I) (H:=H) r
    (site.lines (finalLen _) sm) (small _ (by decide)) start pre cap
  have live (i:Nat) (si:Small b i) (ok:¬Clock.Bind.low i) (ne:i≠26):
      index η i=index υ i:=(eq _ si).trans (held _ ok ne)
  have bound:=capAfter r pre eq
  have resident:Atlas η D N (grand u):=covered atlas (by omega) (fun i si g=>
    live _ si (by unfold Clock.Bind.low;unfold wide at g;omega) (by unfold wide at g;omega))
  have fixed (i:Nat) (si:Small b i) (ok:wide D N i) (away:i<D+42*N ∨ D+48*N≤i):
      index η i=index σ i:=by
    have w:=ok.1
    exact (live _ si (by unfold Clock.Bind.low;omega) (by omega)).trans
      ((after.keep _ si ⟨by unfold Exact.Pane.guard;omega,away⟩).trans (keep i si ok))
  have carry (i:Nat) (si:Small b i) (v:Clock.Bind.low i):index η i=index σ i:=by
    have lim:=Clock.Bind.range v
    rw [eq _ si,rest i v,after.keep _ (small _ lim.2) (by unfold Exact.Pane.fence Exact.Pane.guard;omega)]
    exact saved i v
  have extra (i:Nat) (si:Small b i) (v:i=14∨i=15∨i=16∨i=24∨i=25∨i=30∨i=31):
      index η i=index τ i:=
    (live _ si (by unfold Clock.Bind.low;omega) (by omega)).trans
      (after.keep _ si (by unfold Exact.Pane.fence Exact.Pane.guard;omega))
  have last: index η 25=D+60*N:=(extra 25 (small _ (by decide)) (by omega)).trans addr
  refine ⟨η,j,step,fee,pc₀,⟨?_,dd.trans (after.data.trans (data.trans st.shown.data)),
    oo.trans (after.out.trans (out.trans st.shown.out)),fun i _=>bound i⟩,?_,resident,
    (live 19 (small _ (by decide)) (by unfold Clock.Bind.low;decide) (by decide)).trans num,?_,last,extra⟩
  · intro i si pin
    refine Eq.trans ?_ (st.shown.keep _ si pin)
    unfold FieldCPU.Arena.pinned at pin
    by_cases h:Clock.Bind.low i
    · exact carry i si h
    unfold Clock.Bind.low at h
    exact fixed i si (by unfold wide;omega) (by omega)
  · intro i lo hi
    exact (fixed _ (atlas.room.down (by omega)) (by unfold wide;omega) (by omega)).trans (st.live i lo hi)
  rw [eq 26 (small _ (by decide)),put,←live 25 (small _ (by decide)) (by unfold Clock.Bind.low;decide) (by decide)]
  exact last

#print axioms close
end WordAudit.Foreign.Weave.Decking
