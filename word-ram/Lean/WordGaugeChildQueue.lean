import WordGaugeChildLoop
import WordAuditQueue
namespace WordAudit.Foreign.Exact.Pane.Children
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortEpoch.Physical.Sparse (bitReal)
open WordRAM Native Ordinary
open WordRAM.Native.Low32.Chrono
open Probe (Lines index)
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv captureAt captured)
open WordBootWeightInit (litAt)
open WordOrbit.Address (axes)
open WordRAM.GaugeRelocated (computeAt)
open WordWide (lit)
open WordAudit.Foreign.Exact.Select
open WordRAM.Native.Low32 (Const)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open WordRAM.FieldCPU.Arena (Low bound)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {x y z:Sheet F P}
  {b f pc m r w k j i a top N h D n stop g:Nat} {buf:Nat→Nat→Int}
  {name:Nat→Nat} {mapping:Coord→Option Nat}
  {σ τ υ:State b f} {H Y Z U:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {V:Store} {xs:List Nat} {t:WordAudit.Tick F P}


variable {A:Ready sc u x} {D₀ E:PortLedger.Record} {bill:Bill} {δ:ParityPrice.Lex P}

def full (h pc stop:Nat):List Code:=Nest.queue 1 ++ code h (pc+5) stop
def total (N g r w cnt:Nat):=5000*N*(1+cnt)+visitPrice N g r w*cnt
theorem full_size:(full h pc stop).length=120+Weave.width (socket h):=by
  simp only [full,List.length_append,code_size]
  change 5+_=_
  omega

theorem bill_bound {cnt l:Nat} (keys:l≤N) (pos:0<N):
    9+Nest.budget N l cnt + fee N g r w cnt ≤ total N g r w cnt:=by
  have a:cnt*(Nest.fee N+item N g r w)≤cnt*(5000*N+visitPrice N g r w):=
    Nat.mul_le_mul_left cnt (by unfold Nest.fee item;omega)
  rw [Nat.mul_add,Nat.mul_add cnt (5000*N),Nat.mul_comm cnt (5000*N),
      Nat.mul_comm cnt (visitPrice N g r w)] at a
  unfold Nest.budget fee total
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem run
    (track:Tracked u x D₀) (paid:Debit A D₀ y E bill) (issue:Issued u x bill D₀ E t)
    (key:t.key=some (k,δ))
    (L:Lines b pc (full h pc stop) prog) (atPc:σ.pc.val=pc)
    (lo:34<h) (hi:h+5<D+42*N) (cap:Small b (D+63*N+1)) (fin:Small b stop)
    (space:Small b 66) (sz:Small b (n+total N (grand u) r w t.children.length))
    (low:Low σ n) (lit:Address.static (WordRAM.FieldCPU.erase prog)≤n)
    (s:Setup σ h D N (grand u) k name (axes x))
    (bank:WordOrbit.Raw.LowBank sc (grand u) z.book buf) (pin:WordOrbit.Raw.Stable z.book x)
    (orig:Ready sc u z)
    (fa:Family sc u z x buf k t H name mapping top r w N a m V)
    (entry:index σ 16=name (Notify.entry x k)) (dim:index σ 19=N)
    (tab:Nest.Tabs H.main N x.book) (keys:x.book.cs.length≤N):
    ∃τ Y q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧
      τ.pc.val=stop ∧ q≤total N (grand u) r w t.children.length ∧ Held σ τ D N ∧
      Setup τ h D N (grand u) k name (axes x) ∧ Nest.Kept H.main Y.main ∧
      (∀j∈t.children,get Y.main .gram 8 22 j=Nest.encode (Weave.response u x j k t name)) ∧
      Aux H.aux Y.aux ∧ index τ 19=N:=by
  have data:k∈x.book.cs ∧ t.children=x.book.cs.reverse.filter (asks x.book k):=by
    rcases issue.origin with ⟨rfl,_⟩|⟨l,d,rfl,_,won,_⟩
    · contradiction
    cases Option.some.inj key
    refine ⟨?_,rfl⟩
    cases paid.event with
    | release _ _ _ _ _ _ _ old _ =>
      have eq:=Option.some.inj (old.selected.symm.trans won)
      rw [←eq]
      exact old.mature.1
    | _=>contradiction
  obtain ⟨scan,drive⟩:=Notify.segments L
  have docket:=Slice.docket A.state.mounted.st A.state.mounted.stock.cab
  obtain ⟨Y,q,path,frame,aux,out,charge⟩:=
    Nest.assemble (C:=C) (I:=I) (S:=H) scan atPc tab docket data.1 space s.orig s.key
  rw [←data.2] at out charge
  have pass₀:Held σ (go σ (pc+5)) D N:=⟨fun _ _ _=>rfl,rfl,rfl⟩
  have setup:=move s pass₀ (s.atlas.keep (fun _ _ _=>rfl)) lo hi cap
  have stable:Aux H.aux Y.aux:=by rw [aux];exact .refl
  have pos:=s.atlas.okay
  have scale:=s.atlas.small
  have fee₀:=bill_bound (g:=grand u) (r:=r) (w:=w) (cnt:=t.children.length) keys (by omega)
  obtain ⟨τ,Z,cost,endRun,done,sum,hold,final,res,unchanged,ix⟩:=
    native (C:=C) (I:=I) (σ:=go σ (pc+5)) (H:=Y) track paid issue key drive (idx_eq scan.cap)
      lo hi cap fin space (sz.down (by omega)) low lit setup bank pin orig
      (fa.next space frame stable) entry dim (List.Subset.refl _) out
  exact ⟨τ,Z,_,path.append endRun,done,by omega,chain pass₀ hold,final,frame.trans res.toKept,
     res.now,stable.trans unchanged,ix⟩

#print axioms run
end WordAudit.Foreign.Exact.Pane.Children

