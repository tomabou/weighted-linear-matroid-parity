import WordFieldReturnGather
import WordAuditRoomBasic
import WordGiftBank
import WordGiftFeed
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

structure Paper (x:Sheet F P) (N:Nat) (h:Mem b):Prop where
  nd:(axes x).Nodup
  limit:(axes x).length≤N
  dense:∀i,i∈axes x ↔ i<(axes x).length
  block:∀i<N,x.line.desk.s.g.block i<2*N
  active:Present h N (axes x)
  pins:tracks h 0 N (number x.line.desk)
  rows:∀i∈axes x,Decode.Data h x.line (initial x) i

theorem paper (legal:u.Legal) (r:Reach T sc u (after c))
    (a:Tint.Return.Flags h (physical u.n) c):
    Paper (after c) (physical u.n) h:=by
  have ids:=WordOrbit.Stamp.capacity legal r
  obtain ⟨_,_,p⟩:=r
  have rd:=p.valid.1
  obtain ⟨_,v⟩:=p.valid.2.1
  obtain ⟨_,wide,_⟩:=WordAudit.sizes legal
  have sz:(axes (after c)).length≤6*grand u:=(rd.state.bounded v).2
  refine ⟨rd.state.mounted.st.armed.ready.table.sparse.1,by omega,
    Chrono.dense rd (WordOrbit.Packed.renew c),?_,a.active,a.pins,a.rows⟩
  intro i mi
  exact Nat.lt_of_lt_of_le (WordAudit.Room.fresh (u:=u) (w:=(after c).book)
    (fun j m=>(ids.2 j m).1) mi) (by omega)

/-- Restrict the restarted axis permutation to the active prefix, extend by
the identity.  Dummy writes to the dead tail cannot spoil active keys. -/
def axis (x:Sheet F P) (j:Nat):=((axes x)[j]?).getD j
def block (x:Sheet F P) (j:Nat):=
  if j<(axes x).length then x.line.desk.s.g.block (axis x j) else 0
def side (x:Sheet F P) (j:Nat):=
  if j<(axes x).length then Decode.side x.line (axis x j) else 0
def token (x:Sheet F P) (N j:Nat):=if j<(axes x).length then j else N+1

theorem Paper.slot (a:Paper x N h) (m:j<(axes x).length):
    axis x j∈axes x ∧ initial x (axis x j)=j:=by
  simp only [axis,List.getElem?_eq_getElem m,Option.getD_some]
  exact ⟨List.getElem_mem _,a.nd.idxOf_getElem _ m⟩

theorem Paper.under (a:Paper x N h) (m:j<N):axis x j<N:=by
  by_cases e:j<(axes x).length
  · exact Nat.lt_of_lt_of_le ((a.dense _).mp (a.slot e).1) a.limit
  simpa only [axis,List.getElem?_eq_none (Nat.le_of_not_gt e),Option.getD_none] using m

theorem Paper.distinct (a:Paper x N h) (m:i<j):axis x i≠axis x j:=by
  intro eq
  by_cases e:j<(axes x).length
  · have z:=(a.slot (Nat.lt_trans m e)).2
    rw [eq,(a.slot e).2] at z;omega
  have d:axis x j=j:=by simp [axis,List.getElem?_eq_none (Nat.le_of_not_gt e)]
  by_cases p:i<(axes x).length
  · have w:=(a.dense _).mp (a.slot p).1
    omega
  have v:axis x i=i:=by simp [axis,List.getElem?_eq_none (Nat.le_of_not_gt p)]
  omega

theorem position (m:i∈axes x):axis x (initial x i)=i:=by
  have w:=List.idxOf_lt_length_iff.mpr m
  change ((axes x)[(axes x).idxOf i]?).getD ((axes x).idxOf i)=i
  simp only [List.getElem?_eq_getElem w,Option.getD_some,List.getElem_idxOf w]

#print axioms paper
#print axioms Paper.distinct

end WordRAM.Native.Pane.Restart

