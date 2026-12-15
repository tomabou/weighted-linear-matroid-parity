import WordClockRestartSeed
import WordClockRestartFilm
import WordGiftTrackRun

namespace WordRAM.FieldCPU.Cold
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable
open PortBill (physical)
open PortController (grand)
open StencilPort (header)
open StencilStartup (directory)
open RollCode (Tape pack)
open Arena (Shown liftTape pinned)
open WordAudit.Foreign.Weave
open WordAudit.Foreign
open WordAudit.Clock.Agenda
open WordRAM.Native.Pane.Restart (film capped)
open WordRAM.Native.Pane.Restart.Plant (whole frame)
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : ParityCode.Input F P} {b f n pc w : Nat} {C : Codec F f} {I:InputROM b f}
  {prog : List Code} {T : TensorBlocks.Table} {B : Ctrl F P} {X : Tape F} {H:File b}
  {S : FiveStore.Store F}

theorem atlasPeak (d : Nat) (hd:36<d) : peak (whole d)≤d+5 := by
  have q:=WordRAM.Native.Pane.Restart.Plant.fits hd
  refine Nat.le_trans ?_ q
  exact le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem atlasAt (site:Probe.Lines b pc (emit (whole (header T)) pc) prog)
    (legal:u.Legal) (even:u.m%2=0)
    (st:Start prog u (pack B X pc) n)
    (buf:StencilRelink.Buffer T S (physical u.n) w (directory T u.n) X)
    (sealKeep:Seal.kept (directory T u.n) (physical u.n) u X)
    (high:directory T u.n+64*physical u.n≤X.ix (header T+1))
    (fit:pc+width (whole (header T))≤n)
    (room:Small b (n+WordRAM.Native.Pane.Restart.Plant.fee (physical u.n) (grand u))) :
    let D:=directory T u.n
    let N:=physical u.n
    let q:=pc+width (whole (header T))
    ∃Y k,Run C I prog (state C H (pack B X pc)) (.step (state C H (pack B Y q))) k ∧
      k≤WordRAM.Native.Pane.Restart.Plant.fee N (grand u) ∧ Start prog u (pack B Y q) (n+WordRAM.Native.Pane.Restart.Plant.fee N (grand u)) ∧
      StencilRelink.Buffer T S N w D Y ∧ Shelf.Atlas (lower b C (pack B Y q)) D N (grand u) ∧
      Y.mem=X.mem ∧ (∀i,frame D N i→Y.ix i=X.ix i) := by
  intro D N q
  let σ:=lower b C (pack B X pc)
  have hd:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have hi : D+64*N≤n:=high.trans (st.moves.2 _)
  have cap:=room.down (Nat.le_add_right n _)
  have eq (i:Nat) (si:Small b i):Probe.index σ i=X.ix i:=by
    change (idx b (X.ix (idx b i).val)).val=_
    rw [idx_eq si];exact idx_eq (cap.down (st.moves.2 i))
  have shelf : Small b (D+48*N):=cap.down (by omega)
  have substantial:2≤N:=by obtain ⟨_,_,_⟩:=WordAudit.sizes legal;unfold N;omega
  have ss : Small b (D+63*N+1):=cap.down (by omega)
  have d5 : Small b (header T+5) := cap.down (by unfold D directory at hi;omega)
  obtain ⟨pos,smallG,_⟩:=WordAudit.sizes legal
  have eqG : u.g+u.m/2+2*(u.m/2)=grand u := by unfold grand ParityPriceDigits.count;omega
  have mN : u.m/2≤N := by have l:=legal.2.1;unfold N physical Input.n;unfold Input.n at l;omega
  have low : header T<D:=by unfold D directory;omega
  obtain ⟨t,paint,holds,frameEq⟩:=WordRAM.Native.Pane.Restart.Plant.compile (m:=u.m/2) (z:=u.g) (g:=grand u) (d:=header T) (s:=Probe.index σ) (N:=N) (D:=D) hd
    (by rw [eq _ d5];exact buf.ptr.symm) ((eq _ (d5.down (by omega))).trans buf.live.dim) low
    ((eq _ (ss.down (by omega))).trans sealKeep.1)
    ((eq _ ss).trans sealKeep.2) mN eqG pos smallG shelf
  obtain ⟨v,j,run,le,idx,mem,blank,bound⟩:=film (σ:=σ) (C:=C) (I:=I) (H:=H) site paint
    (d5.down (atlasPeak _ hd)) (capped (fun i si=>(eq i si).trans_le (st.moves.2 i))) room
  have keep (i:Nat) (si:Small b i) (f:frame D N i):Probe.index v i=X.ix i:=
    (idx i si).trans ((frameEq i f).trans (eq i si))
  have obs : Shown C B T N D X (Ordinary.go v q) (n+WordRAM.Native.Pane.Restart.Plant.fee N (grand u)) := by
    refine ⟨?_,mem,blank,fun i _=>bound i⟩
    intro i si pin
    unfold pinned at pin
    exact keep i si (by unfold frame WordRAM.Native.Pane.Restart.Plant.retain;omega)
  have ini : Start prog u (pack B X q) (n+WordRAM.Native.Pane.Restart.Plant.fee N (grand u)):=
    Consult.Track.startAt st (Nat.le_add_right _ _) (fit.trans (Nat.le_add_right _ _))
  have loc : (Ordinary.go v q).pc.val=q:=idx_eq (room.down (fit.trans (Nat.le_add_right _ _)))
  obtain ⟨post,start,newBuf⟩:=Arena.unpack obs loc ini buf
  refine ⟨_,j,?_,le,start,newBuf,?_,rfl,?_⟩
  · unfold state;rw [post];exact run
  · rw [post]
    refine ⟨pos,smallG,shelf,?_⟩
    intro l i e
    have m:=(List.getElem?_eq_some_iff.mp e).choose
    have long:=WordAudit.Clock.Agenda.agenda_size (Shelf.height (grand u))
      (Shelf.lbuf D N (grand u)) (Shelf.rbuf D N (grand u)) (Shelf.span (grand u))
    have sl:=Shelf.small (grand u) pos
    rw [←Shelf.pattern_eq] at e
    exact (idx _ (shelf.down (by unfold Shelf.cells;unfold Shelf.span at sl;omega))).trans (holds _ _ e)
  intro i f
  unfold liftTape;dsimp only;split
  · exact keep _ (by assumption) f
  rfl

#print axioms atlasAt
end WordRAM.FieldCPU.Cold
