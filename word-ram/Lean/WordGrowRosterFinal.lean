import WordGrowRosterScore
namespace WordAudit.Foreign.Weave.Roster
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode ParityPrice
open ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RollCode (pack)
open WordRAM.FieldCPU (state Start)
open StencilRelink (Buffer)
open StencilPort (header)
open Low32 Low32.Chrono Low32.Chrono.Tint
open Consult.Track.Flow
open Consult.Track.Flow.Fuse.Stage (Crossed)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open FieldCPU.Repair.Reseat (At)
open PortBill (physical)
open WordOrbit.Address (axes)
open WordAudit.Pairs (Realized)
open WordAudit.Schur (parent)
open Sweeper (Pass)
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k j D w r₀ top seed t₀:Nat}
  {C:Codec F f} {I:InputROM b f} {H J:File b} {u:Input F P}
  {Y X Z:RollCode.Tape F} {G:Ctrl F P} {S:FiveStore.Store F} {prog:List Code}
  {sc:Scalars P} {x y:Sheet F P} {δ:ParityPrice.Lex P} {ticket:Pocket F P}
  {tx:WordAudit.Tick F P} {name:Nat→Nat} {a:RollKernel.Recipe .rect (2*seed) (4*seed+1)}
local notation "P₁" => parent x.pre.line x.book k
local notation "N₁" => physical u.n
local notation "lab" => oldLabels x y k name top
local notation "chosen" => WordOrbit.Address.advance x y name top

theorem installedMax
    (C:Codec F f) (I:InputROM b f) (H:File b)
    (site:At pc (rosterMaxAt a.tab pc) prog)
    (start:Start prog u (pack G X pc) n)
    (old:Buffer a.tab S N₁ (FiveBound.width u.n) D X)
    (hd:header a.tab+5≤D) (hi:D+49*N₁≤X.ix (header a.tab+1))
    (cap:Small b (maxRoom n N₁)) (endAt:pc+277≤n)
    (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old₀:RoundState.Release r.pre.state x.pre.log δ x.pre.stamp (x.pre.stamp+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line) (line:y.line=ticket.result.front)
    (bit:decide (x.book.cs.length=y.book.cs.length)=ticket.result.spent)
    (ok:Ready sc u x) (ready:Ready sc u y)
    (model:WordOrbit.Address.Fits x name top) (lo:top+2≤N₁) (tip:x.pre.stamp+1≤N₁)
    (nx:(axes x).length≤N₁) (ny:(axes y).length≤N₁)
    (dir:Pane.Directory b t₀ D N₁ X x.line name)
    (fixed:Const H.env) (nums:Numbers H.main x top)
    (saved:WordAudit.Schur.Scratch.Saved H.main x k P₁ j r₀)
    (fresh:get H.main .gram 5 0 9=y.book.cs.length)
    (alias₀:∀i∈axes x,get H.main .gram 27 13 i=name i)
    (parentSide:get H.main .gram 8 14 P₁=if P₁∈x.pre.line.desk.shelf.rows then 0 else 1):
    ∃Y J q,Run C I prog (state C H (pack G X pc))
        (.step (state C J (pack G Y (pc+277)))) q ∧ q≤maxFee N₁ ∧
        Start prog u (pack G Y (pc+277)) (maxRoom n N₁) ∧
        Buffer a.tab S N₁ (FiveBound.width u.n) D Y ∧ Crossed H J ∧
        Complete X Y lab D N₁ (rows D N₁ chosen (axes y)) ∧
        Y.ix 25=Desk.spare ((axes x).map x.line.desk.s.g.block):=by
  unfold rosterMaxAt at site
  obtain ⟨f,g⟩:=site.split (rosterLen _ _)
  obtain ⟨fit,intake,out⟩:=labels (X:=X) (D:=D) r event old₀ trail line bit ok ready model lo tip nx ny dir.list
  have src:=fromSaved (y:=y) r ok nums saved fresh alias₀ parentSide
  obtain ⟨V,J,q,path,fee,st,buf,cross,done⟩:=installed (a:=a) C I H f start old hd hi
    (cap.down (Nat.le_add_right _ _)) (by omega) fixed src fit intake
  rw [out] at done
  have high:D+49*N₁≤V.ix (header a.tab+1):=by
    have h₀:=StencilQuiet.low a.tab
    rw [done.frame _ (by omega) (by omega) (by omega)];exact hi
  have lim:∀i∈axes x,name i<N₁:=fun i m=>Nat.lt_trans (model.lt _ m) (by omega)
  obtain ⟨Z,j₂,run,charge,end₀,valid,complete,maxEq⟩:=
    score C I J g st buf hd high cap (by unfold room;omega) dir done lim
  refine ⟨Z,J,_,path.append run,?_,end₀,valid,cross,complete,maxEq⟩
  unfold amount at fee
  unfold Score.charge at charge
  unfold maxFee;omega

#print axioms installedMax
end WordAudit.Foreign.Weave.Roster
