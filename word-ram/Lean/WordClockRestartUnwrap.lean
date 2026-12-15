import WordClockRestartInit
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

open FieldCPU FieldCPU.Arena
open RollCode (pack Tape)
open StencilPort (header)
open StencilRelink (Buffer)
variable {B:Ctrl F P} {S:FiveStore.Store F}

theorem Paper.complete (a:Paper x N h) (lo:42≤D+11*N)
    (hi:D+16*N≤n) (sm:Small b n)
    (seen:∀j<N,Sent x X.ix D N j):Directory b n D N X x.line (initial x):=by
  have fit:=a.limit
  have ready (i:Nat) (mi:i∈axes x):initial x i<N:=
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr mi) fit
  refine ⟨lo,hi,sm,?_,?_,?_,?_⟩
  · intro i mi
    have z:=ready i mi
    have t:=seen _ z
    have e:initial x i<(axes x).length:=List.idxOf_lt_length_iff.mpr mi
    refine ⟨by unfold address;omega,by unfold address;omega,sm.down (by unfold address;omega),
      ?_,?_,?_,by omega⟩
    · rw [t.blk,Restart.block,ite_eq_left e,position mi]
    · rw [t.dir,side,ite_eq_left e,position mi]
      simp [Decode.side]
    rw [t.name,token,ite_eq_left e]
  · intro j mj dead
    have off:¬j<(axes x).length:=fun y=>dead ⟨_,(a.slot y).1,(a.slot y).2⟩
    rw [(seen _ mj).name,token,ite_eq_right off]
  · intro i mi
    have t:=(seen _ (ready i mi)).ptr
    rwa [position mi] at t
  intro j i e
  obtain ⟨lt,eq⟩:=List.getElem?_eq_some_iff.mp e
  have l:j<(axes x).length:=lt
  have p:axis x j=i:=by
    unfold axis;rw [show (axes x)[j]?=some i from e];rfl
  have id₀:initial x i=j:=by rw [←p];exact (a.slot l).2
  rw [id₀];exact (seen j (by omega)).ord

theorem capture (a:Paper x N h) (lo:42≤D+11*N)
    (hi:D+16*N≤n) (sm:Small b n)
    (seen:∀j<N,Sent x (index τ) D N j):
    Directory b n D N (liftTape X τ) x.line (initial x):=by
  refine a.complete lo hi sm ?_
  intro j l
  apply (seen _ l).transfer _ lo l (a.under l)
  exact fun _ _ _ z=>ite_eq_left (sm.down (show _≤n by omega))

theorem unwrap (wide:22<header T) (lo:42≤D+11*N)
    (high:D+16*N≤X.ix (header T+1))
    (init:Start prog u (pack B X pc) n)
    (buf:Buffer T S N w D X)
    (sm:Small b (n+cost N)) (last:pc+length (header T)≤n)
    (a:Paper x N h) (pass:Pass (lower b C (pack B X pc)) τ D N)
    (endAt:StateAt x τ D N (n+startCost N+11*N) N):
    let q:=pc+length (header T)
    let Y:=liftTape X τ
    lower b C (pack B Y q)=Ordinary.go τ q ∧
    Start prog u (pack B Y q) (n+cost N) ∧ Buffer T S N w D Y ∧
    Directory b (n+cost N) D N Y x.line (initial x) ∧
    Y.mem=X.mem ∧
    ∀i,free i→(i<D+11*N ∨ D+16*N≤i)→Y.ix i=X.ix i:=by
  intro q Y
  have paid:=prepaid N
  have lim: D+16*N≤n:=high.trans (init.moves.2 _)
  have bound:q≤n+cost N:=last.trans (Nat.le_add_right _ _)
  have same (i:Nat) (si:Small b i) (fi:free i) (di:i<D+11*N ∨ D+16*N≤i):
      index τ i=X.ix i:=by
    rw [pass.same _ si fi di]
    change (idx b (X.ix (idx b i).val)).val=_
    rw [idx_eq si];exact idx_eq (sm.down ((init.moves.2 i).trans (Nat.le_add_right _ _)))
  have showAt:Shown C B T N D X (Ordinary.go τ q) (n+cost N):=by
    refine ⟨?_,pass.data,pass.out,?_⟩
    · intro i si pin
      unfold pinned at pin
      exact same _ si (by unfold free;omega) (by omega)
    intro i _
    exact (endAt.cap i).trans (by omega)
  have parked:Start prog u (pack B X q) (n+cost N):=
    Consult.Track.startAt init (Nat.le_add_right _ _) bound
  obtain ⟨eq,start,next⟩:=Arena.unpack showAt (idx_eq (sm.down bound)) parked buf
  refine ⟨eq,start,next,capture a lo (by omega) sm endAt.past,rfl,?_⟩
  intro i f z
  unfold Y liftTape;dsimp only;split
  · exact same _ (by assumption) f z
  rfl

theorem enter (C:Codec F f) (I:InputROM b f)
    (site:Lines b pc (program (header T) pc) prog)
    (ng:22<header T) (lo:42≤D+11*N)
    (high:D+16*N≤X.ix (header T+1))
    (init:Start prog u (pack B X pc) n) (buf:Buffer T S N w D X)
    (sm:Small b (n+cost N)) (last:pc+length (header T)≤n)
    (a:Paper x N H.main) (cfg:Const H.env):
    let q:=pc+length (header T)
    ∃Y G j, Run C I prog (state C H (pack B X pc)) (.step (state C G (pack B Y q))) j ∧
      j≤cost N ∧ Keep H G ∧ Start prog u (pack B Y q) (n+cost N) ∧ Buffer T S N w D Y ∧
      Directory b (n+cost N) D N Y x.line (initial x) ∧
      Y.mem=X.mem ∧ ∀i,free i→(i<D+11*N ∨ D+16*N≤i)→Y.ix i=X.ix i:=by
  intro q
  let σ:=lower b C (pack B X pc)
  have eq (i:Nat) (si:Small b i):index σ i=X.ix i:=by
    change (idx b (X.ix (idx b i).val)).val=_
    rw [idx_eq si];exact idx_eq (sm.down ((init.moves.2 i).trans (Nat.le_add_right _ _)))
  have num:index σ 1=N:=(eq _ (cfg.space.down (by decide))).trans buf.live.factors.dim
  have limit:=high.trans (init.moves.2 _)
  have src:=buf.ptr
  have labels:=buf.directory.labels.1
  have lhs:X.ix (header T+4)≤n:=init.moves.2 (header T+4)
  have hhi:Small b (header T+5):=sm.down (by omega)
  have base:index σ (header T+5)+N=D:=by rw [eq _ hhi];exact src.symm
  have v:Capped (index σ) n:=capped (fun i si=>(eq i si).trans_le (init.moves.2 i))
  obtain ⟨τ,G,t,z,time,k,p,e⟩:=drive (C:=C) (I:=I) site ng hhi num base cfg a limit lo v sm
  obtain ⟨post,start,buf',dir,mem,keep⟩:=unwrap ng lo high init buf sm last a p e
  refine ⟨_,G,t,?_,time,k,start,buf',dir,mem,keep⟩
  unfold state;rw [post];exact z

#print axioms enter

end WordRAM.Native.Pane.Restart

