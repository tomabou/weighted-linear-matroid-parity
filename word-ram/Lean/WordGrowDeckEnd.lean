import WordGrowDeckPoint
import WordAuditEntry
import WordAuditBindLoadedThin
import WordAuditBindSlots
import WordAuditReview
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

def primeAt (h pc:Nat):List Code:=
  Low32.Flat.Switch.preface pc ++ (emit Clock.Bind.lower (pc+10) ++
    (emit (populate h) (pc+17) ++ emit (copy 19 1) (pc+1175)))
def primeFee (N:Nat):=7000*(N+1)
def wide (D N i:Nat):= (i≤1∨41≤i) ∧ (i<D+60*N ∨ D+61*N≤i)

theorem primeLen (h pc:Nat):(primeAt h pc).length=1176:=by
  simp only [primeAt,List.length_append,span,popLen];rfl

theorem primeSites (site:At pc (primeAt h pc) prog) (cap:Small b (pc+1176)):
    Lines b pc (Low32.Flat.Switch.preface pc) prog ∧
    Lines b (pc+10) (emit Clock.Bind.lower (pc+10)) prog ∧
    Lines b (pc+17) (emit (populate h) (pc+17)) prog ∧
    Lines b (pc+1175) (emit (copy 19 1) (pc+1175)) prog:=by
  have l:=site.lines (primeLen _ _) cap
  unfold primeAt at l
  obtain ⟨a,t⟩:=Notify.segments l
  rw [show (Low32.Flat.Switch.preface pc).length=10 by rfl] at t
  obtain ⟨c,d⟩:=Notify.segments t
  rw [span,show width Clock.Bind.lower=7 by rfl] at d
  obtain ⟨e,f⟩:=Notify.segments d
  rw [span,popLen] at f
  exact ⟨a,c,e,f⟩

theorem shifted (m:∀i,Small b i→index τ i≤n):Capped (index τ) n:=by
  intro i
  have v:=m _ (idx b i).isLt
  rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at v
  exact v

theorem capAfter (h:Paint c (index σ) s k) (size:Capped (index σ) n)
    (e:∀i,Small b i→index τ i=s i):Capped (index τ) (n+k):=by
  obtain ⟨j,actual,le⟩:=h
  apply shifted
  intro i si
  rw [e i si]
  exact Nat.le_trans (actual.boundary size i) (Nat.add_le_add_left le _)

theorem covered (a:Atlas σ D N g) (lo:40<D)
    (f:∀i,Small b i→wide D N i→index τ i=index σ i):Atlas τ D N g:=by
  have box:=WordAudit.Clock.Agenda.Shelf.layout (D₀:=D) a.okay a.small
  unfold WordAudit.Clock.Agenda.Shelf.rbuf WordAudit.Clock.Agenda.Shelf.lbuf WordAudit.Clock.Agenda.Shelf.mark at box
  apply a.keep
  intro i l k
  unfold WordAudit.Clock.Agenda.Shelf.cells at l
  exact f i (a.room.down (by omega)) (by unfold wide;omega)

theorem closing (a:Exact.Pane.Setup σ h D N g k name xs) (pt:index σ 25=D+60*N)
    (low:40<h) (high:h≤D) (cap:Small b (D+64*N)) (pre:Capped (index σ) n)
    (room:Small b (n+1)) (loc:Lines b pc (emit (copy 19 1) pc) prog) (start:σ.pc.val=pc):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤1 ∧ τ.pc.val=pc+1 ∧
      Exact.Pane.Setup τ h D N g k name xs ∧ Capped (index τ) (n+1) ∧
      index τ 19=N ∧ index τ 25=D+60*N ∧ (∀i,Small b i→i≠19→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out:=by
  let v:=write (index σ) 19 (index σ 1)
  have run:Paint (copy 19 1) (index σ) v 1:=.act _ _
  have pos:=a.atlas.okay
  have thin:=a.atlas.small
  have size:=a.size
  obtain ⟨τ,j,r,price,after,e,dat,out⟩:=realize (C:=C) (I:=I) (H:=H) run loc
    (cap.down (by change 19≤_;omega)) start pre room
  have keep (i:Nat) (s:Small b i) (ne:i≠19):index τ i=index σ i:=
    (e _ s).trans (by simp [v,write,ne])
  have skip (i:Nat) (le:i≤D+64*N) (ne:i≠19):index τ i=index σ i:=keep _ (cap.down le) ne
  have screen:Atlas τ D N g:=covered a.atlas (by omega)
    (fun i s h=>keep i s (by unfold wide at h;omega))
  have eq:=skip 25 (by omega) (by decide)
  refine ⟨τ,j,r,price,after,⟨screen,size,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,capAfter run pre e,
    (e 19 (cap.down (by omega))).trans a.orig,eq.trans pt,keep,dat,out⟩
  · rw [skip _ (by omega) (by omega),a.ptr]
  · rw [skip _ (by omega) (by omega),a.width]
  · rw [skip _ (by omega) (by decide),a.orig]
  · rw [skip _ (by omega) (by decide),a.key]
  · rw [skip _ (by omega) (by decide),a.count]
  · rw [skip _ (by omega) (by decide),a.lo]
  · obtain ⟨z,m,first,last,l,q⟩:=a.dim
    exact ⟨z,m,(skip _ (by omega) (by omega)).trans first,(skip _ (by omega) (by omega)).trans last,l,q⟩
  · rw [eq];exact a.address
  · rw [eq,skip 24 (by omega) (by decide)];exact a.edge
  · intro j i hit
    have l:j<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [eq,skip _ (by omega) (by omega)]
    exact a.list _ _ hit

#print axioms closing
end WordAudit.Foreign.Weave.Decking
