import WordClockRestartCast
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

open FieldCPU.ContactSeed.Returning (Fresh)
variable {R W K:Nat}

theorem plant (C:Codec F f) (I:InputROM b f)
    (site:Lines b pc (runCode (header T) pc) prog)
    (shape:D=header T+8+3*NN)
    (high:D+64*NN≤X.ix (header T+1))
    (init:Start prog u (pack B X pc) n)
    (buf:Buffer T S NN w D X)
    (sm:Small b (n+charge NN GG)) (last:finishAt (header T) pc≤n)
    (legal:u.Legal) (fresh:Fresh sc u c H R W K)
    (r:atReg H.env .ti (after c).line.desk.shelf.rows.length) (t:atReg H.env .tj (axes (after c)).length):
    let q:=finishAt (header T) pc
    ∃Y G j,Run C I prog (state C H (pack B X pc)) (.step (state C G (pack B Y q))) j ∧
      j≤charge NN GG ∧ Keep H G ∧ atReg G.env .terms NN ∧
      Start prog u (pack B Y q) (n+charge NN GG) ∧ Buffer T S NN w D Y ∧
      Shelf.Atlas (lower b C (pack B Y q)) D NN GG ∧ Seal.kept D NN u Y ∧
      Fresh sc u c G R W K ∧ Y.mem=X.mem ∧
      ∀i,freeAt D NN i→Y.ix i=X.ix i:=by
  intro q
  let σ:=lower b C (pack B X pc)
  have lim:D+64*NN≤n:=high.trans (init.moves.2 _)
  have hd:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have eq (i:Nat) (si:Small b i):index σ i=X.ix i:=by
    change (idx b (X.ix (idx b i).val)).val=_
    rw [idx_eq si];exact idx_eq (sm.down ((init.moves.2 i).trans (Nat.le_add_right _ _)))
  have num:index σ 1=NN:=(eq _ (sm.down (by omega))).trans buf.live.factors.dim
  have head:index σ (header T)=NN:=(eq _ (sm.down (by omega))).trans buf.live.dim
  have base:index σ (header T+5)+NN=D:=by rw [eq _ (sm.down (by omega))];exact buf.ptr.symm
  have v:Capped (index σ) n:=capped (fun i si=>(eq i si).trans_le (init.moves.2 i))
  obtain ⟨υ,G,j,run,fee,h,terms,data,out,bound,atlas,u₁,u₂,f⟩:=
    cast (I:=I) (C:=C) (c:=c) site hd base head (by omega) num v lim sm legal fresh.openAt.constants r t
  have fixed (i:Nat) (si:Small b i) (fi:freeAt D NN i):index υ i=X.ix i:=
    (f _ si fi).trans (eq _ si)
  have pos:2≤NN:=by obtain ⟨_,_,_⟩:=WordAudit.sizes legal;omega
  have showAt:Shown C B T NN D X (Ordinary.go υ q) (n+charge NN GG):=by
    refine ⟨?_,data,out,fun i _=>bound i⟩
    intro i si pin
    unfold pinned at pin
    exact fixed _ si (by unfold freeAt frame retain;omega)
  have pcBound:q≤n+charge NN GG:=last.trans (Nat.le_add_right _ _)
  have parked:Start prog u (pack B X q) (n+charge NN GG):=
    Consult.Track.startAt init (Nat.le_add_right _ _) pcBound
  obtain ⟨post,start,next⟩:=Arena.unpack showAt (idx_eq (sm.down pcBound)) parked buf
  refine ⟨_,G,j,?_,fee,h,terms,start,next,?_,⟨?_,?_⟩,h.prepared fresh,rfl,?_⟩
  · unfold state;rw [post];exact run
  · rw [post];exact ⟨atlas.okay,atlas.small,atlas.room,atlas.data⟩
  · exact (ite_eq_left (sm.down (show D+63*NN≤n+charge NN GG by omega))).trans u₁
  · exact (ite_eq_left (sm.down (show D+63*NN+1≤n+charge NN GG by omega))).trans u₂
  intro i f₀
  unfold liftTape;dsimp only;split
  · exact fixed _ (by assumption) f₀
  rfl
#print axioms plant
end Plant

end WordRAM.Native.Pane.Restart
