import WordClockRestartPull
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

theorem capped {σ:State b f} (s:∀i,Small b i→index σ i≤n):
    Capped (index σ) n:=by
  intro i
  have e:idx b (idx b i).val=idx b i:=Fin.ext (idx_eq (idx b i).isLt)
  have z:=s _ (idx b i).isLt
  unfold index at *
  rwa [e] at z

theorem capPull (a:Paper x N H.main) (m:j<N)
    (lim:D+16*N≤n)
    (u:Capped (index σ) n)
    (f:Bank.Filled σ τ (answer x D N j) jobs):
    Capped (index τ) n:=by
  apply capped
  intro i si
  by_cases e:∃c∈jobs,i=c.dst
  · obtain ⟨c,z,rfl⟩:=e
    rw [f.val _ z]
    have l:=a.under m
    have q:=a.block _ l
    simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl|rfl|rfl
    · change block x j≤n;unfold block;split <;>omega
    · change side x j≤n;unfold side Decode.side;split_ifs<;>omega
    · change token x N j≤n;unfold token;split <;>omega
    change key D N (axis x j)≤n;unfold key;omega
  rw [f.same i si (fun c z q=>e ⟨c,z,q⟩)];exact u i

theorem asPC (pos:σ.pc.val=pc):Ordinary.go σ pc=σ:=by
  have p:idx b pc=σ.pc:=Fin.ext (by rw [←pos];exact idx_eq σ.pc.isLt)
  unfold Ordinary.go;rw [p]

theorem film {p:Plot} (site:Lines b pc (emit p pc) prog) (ev:Paint p (index σ) s k)
    (pfit:Small b (peak p)) (lim:Capped (index σ) n) (room:Small b (n+k)):
    ∃τ j,Run C I prog (atPC σ H pc) (.step (atPC τ H (pc+width p))) j ∧ j≤k ∧
      (∀i,Small b i→index τ i=s i) ∧ τ.data=σ.data ∧ τ.out=σ.out ∧
      Capped (index τ) (n+k):=by
  have z:Paint p (index (Ordinary.go σ pc)) s k:=ev
  have h:(Ordinary.go σ pc).pc.val=pc:=idx_eq (site.cap.down (Nat.le_add_right _ _))
  obtain ⟨τ,j,v,c,q,r,d,o⟩:=realize (C:=C) (I:=I) (H:=H) z site pfit h lim room
  refine ⟨τ,j,?_,c,r,d,o,?_⟩
  · unfold atPC;rw [asPC q];exact v
  apply capped
  obtain ⟨_,t,w⟩:=ev
  intro i si;rw [r _ si]
  exact Nat.le_trans (t.boundary lim i) (Nat.add_le_add_left w n)

theorem Sent.transfer (q:Sent x s D N j)
    (e:∀i,free i→D+11*N≤i→i<D+16*N→t i=s i) (lo:42≤D+11*N) (m:j<N)
    (logical:axis x j<N):Sent x t D N j:=by
  obtain ⟨r,p,v,z,w⟩:=q
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (e (address D N j) (by unfold free address;omega)
      (by unfold address;omega) (by unfold address;omega)).trans r
  · exact (e (address D N j+1) (by unfold free address;omega)
      (by unfold address;omega) (by unfold address;omega)).trans p
  · exact (e (address D N j+2) (by unfold free address;omega)
      (by unfold address;omega) (by unfold address;omega)).trans v
  · exact (e (key D N (axis x j)) (by unfold free key;omega)
      (by unfold key;omega) (by unfold key;omega)).trans z
  exact (e (order D N j) (by unfold free order;omega)
      (by unfold order;omega) (by unfold order;omega)).trans w

theorem Sent.next (q:Sent x s D N i)
    (e:∀y,Small b y→free y→apart x D N j y→t y=s y)
    (sm:Small b (D+16*N)) (lo:42≤D+11*N) (m:j<N) (old:i<j) (a:Paper x N h):
    Sent x t D N i:=by
  have hi:=a.under m
  have li:=a.under (Nat.lt_trans old m)
  have ne:=a.distinct old
  obtain ⟨r,p,v,z,w⟩:=q
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (e (address D N i) (sm.down (by unfold address;omega)) (by unfold free address;omega)
      (by unfold apart address key order;omega)).trans r
  · exact (e (address D N i+1) (sm.down (by unfold address;omega)) (by unfold free address;omega)
      (by unfold apart address key order;omega)).trans p
  · exact (e (address D N i+2) (sm.down (by unfold address;omega)) (by unfold free address;omega)
      (by unfold apart address key order;omega)).trans v
  · exact (e (key D N (axis x i)) (sm.down (by unfold key;omega)) (by unfold free key;omega)
      (by unfold apart address key order;omega)).trans z
  exact (e (order D N i) (sm.down (by unfold order;omega)) (by unfold free order;omega)
      (by unfold apart address key order;omega)).trans w
#print axioms film
#print axioms Sent.next

end WordRAM.Native.Pane.Restart

