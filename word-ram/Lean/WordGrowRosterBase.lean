import WordGrowRosterRaw
import WordGiftCriterion
namespace WordAudit.Foreign.Weave.Roster
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open RollCode (pack)
open WordRAM.FieldCPU (state Start)
open StencilRelink (Buffer)
open Probe (Lines)
open StencilPort (header)
open WordBootGate (captureAt save)
open Consult.Track.Flow.Fuse.Stage (prepared Crossed moved)
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f pc n h N D w:Nat}
  {C:Codec F f} {I:InputROM b f} {H:File b} {u:Input F P} {T:TensorBlocks.Table}
  {Y X:RollCode.Tape F} {G:Ctrl F P} {S:FiveStore.Store F} {prog:List Code} {s:Slots}

def position (h:Nat):Plot:=copy 10 9 ⋈ₛ shiftBy h 16 12 ⋈ₛ copy 9 10

def cursorFee (N:Nat):=48*N+28

theorem posWidth (h:Nat):width (position h)=64:=by rfl
theorem posPeak (lo:26<h):peak (position h)≤h+5:=by
  have ht:=times_peak (h:=h) (i:=16) (by omega) lo 12
  unfold position
  simp only [shiftBy,copy,peak,limit,bound]
  omega

theorem locate (lo:26<h) (start:s (h+5)+N=D) (dim:s h=N):
    ∃t,Paint (position h) s t (cursorFee N) ∧ t 16=D+11*N ∧
      ∀i,i≠10→i≠16→t i=s i:=by
  let l:=write s 10 (s 9)
  have cp:Paint (copy 10 9) s l 1:=.act _ _
  obtain ⟨v,run,eq,p⟩:=arrow (s:=l) (D:=D) (N:=N) (i:=16) lo (by decide) (by decide)
    (by simp [l,write,show h+5≠10 by omega,start]) (by simp [l,write,show h≠10 by omega,dim]) 12
  let t:=write v 9 (v 10)
  have step:Paint (copy 9 10) v t 1:=.act _ _
  refine ⟨_,(cp.join (run.join step)).le (by unfold cursorFee;omega),?_,?_⟩
  · change v 16=_;omega
  intro i x y
  have a:v 10=s 9:=p 10 (by decide) (by decide)
  by_cases e:i=9
  · subst i;exact a
  simp [t,write,e,p i y e,l,x]

def anchor (T:TensorBlocks.Table) (p:Nat):List Code:=
  emit (position (header T)) p++[.capture .inner (.reg 16),.capture .outer (.reg 1)]

theorem anchorLen (T:TensorBlocks.Table) (p:Nat):(anchor T p).length=66:=by
  rw [anchor,List.length_append,span,posWidth];rfl

theorem anchorRun (C:Codec F f) (I:InputROM b f) (H:File b)
    (site:Lines b pc (anchor T pc) prog) (start:Start prog u (pack G X pc) n)
    (old:Buffer T S N w D X) (lo:26<D) (hi:D+49*N≤X.ix (header T+1))
    (headers:header T+5≤n) (cap:Small b (n+cursorFee N)) (endAt:pc+66≤n):
    ∃Y j,Run C I prog (state C H (pack G X pc))
        (.step (state C (prepared H D N) (pack G Y (pc+66)))) j ∧
        j≤cursorFee N+6 ∧ Start prog u (pack G Y (pc+66)) (n+cursorFee N) ∧
        Buffer T S N w D Y ∧ Y.mem=X.mem ∧ Y.ix 16=D+11*N ∧
        ∀i,i≠10→i≠16→Y.ix i=X.ix i:=by
  have low:=StencilQuiet.low T
  obtain ⟨v,run,v16,keep⟩:=locate low old.ptr.symm old.live.dim
  obtain ⟨l,r⟩:=Notify.segments site
  rw [span,posWidth] at r
  obtain ⟨j,path,le,boot⟩:=drawTape C I H run l start (cap.down (Nat.le_trans (posPeak low)
    (by omega))) cap (by rw [posWidth];omega)
  rw [posWidth] at path boot
  let Z:=shift X v
  let τ:=Ordinary.lower b C (pack G Z (pc+64))
  have wide:X.ix (header T+1)≤n:=start.moves.2 (header T+1)
  have i16:labelAt τ (.reg 16)=D+11*N:=by
    change (idx b (v (idx b 16).val)).val=_
    rw [idx_eq (cap.down (show 16≤_ by omega)),v16,idx_eq (cap.down (by omega))]
  have i1:labelAt τ (.reg 1)=N:=by
    change (idx b (v (idx b 1).val)).val=_
    rw [idx_eq (cap.down (show 1≤_ by omega)),keep 1 (by decide) (by decide),old.live.factors.dim,
      idx_eq (cap.down (by omega))]
  have h:=captureAt (σ:=τ) (C:=C) (I:=I) (H:=H) (dst:=.inner) (a:=.reg 16)
    (cap.down (show pc+64≤_ by omega)) (r.line 0 (by change 0<2;decide))
  have g:=captureAt (σ:=τ) (C:=C) (I:=I) (H:=save H .inner (D+11*N:Nat))
    (dst:=.outer) (a:=.reg 1) (cap.down (show pc+64+1≤_ by omega)) (r.line 1 (by change 1<2;decide))
  rw [i16] at h;rw [i1] at g
  have buf:Buffer T S N w D Z:=FieldCPU.Arena.preserve old (fun i v=>
    keep _ (by unfold FieldCPU.Arena.pinned at v;omega) (by unfold FieldCPU.Arena.pinned at v;omega)) rfl
  exact ⟨Z,_,path.append (.more h (.one g)),by omega,
    ⟨⟨by change pc+66≤n+cursorFee N;omega,boot.moves.2⟩,boot.prog,boot.rows,boot.pairs,boot.columns⟩,
    buf,rfl,v16,keep⟩

#print axioms anchorRun
end WordAudit.Foreign.Weave.Roster
