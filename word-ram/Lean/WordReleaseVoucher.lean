import WordReleaseSensor
import WordFieldReturnAligned
import WordAuditPairDirect
import WordFieldReturnVault
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 690000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x y:Ctrl F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} {M:Nat→Nat}


theorem actualArgFlag (C:Codec F f) (weights:Ix b→Word b)
    (front back:List Native.Code) (c:Const H.env)
    (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (m:WordField.Model X name top S) (high:top≤N)
    (buf:Buffer t S N W D U) (cap:N≤64*W*W) (vis:Present H.main N X w k name)
    (ceiling:25<U.ix (StencilPort.header t+1))
    (pre:Start (onBoard t front back) u (pack ctrl U front.length) n)
    (stop:(resumeAt t front.length)+11≤n) (space:Small b (n+price t W))
    (answer:get H.main .gram 8 10 (w.tip k)=j)
    (same:l.desk=X.desk)
    (orientation:BoardCalendar.orient (a.shiftBoard δ) k p₀ g₀ j mk=(e,p))
    (track:Chrono.tracks H.main 0 N M)
    (covered:∀i,X.desk.s.g.role i=.plus→Chrono.Seen M N (X.desk.s.g.block i+1))
    (physical:Chrono.Trail.Narrow H.main q l.offset)
    (bound:w.stalk k<N) (len:q.units.length≤N)
    (cash:Station.Cascade (l.before (a.shiftBoard δ) δ) (a.shiftBoard δ)
      k g₀ p₀ mk sc δ q pool e p xs cells G t' d' out):
    let Z:=((l.before (a.shiftBoard δ) δ).openArm (a.shiftBoard δ) k mk δ q pool p₀ p xs).shade cells
    ∃ (y:Ctrl F P) (Y:File b) (fee:Nat),
      Native.Run C ⟨image b C u,weights⟩ (onBoard t front back)
        (state C H (pack ctrl U front.length)) (.step (state C Y (jump y ((resumeAt t front.length)+11)))) fee ∧
      fee≤price t W+943*N+6106 ∧ Kept U (tape y) ∧ Buffer t S N W D (tape y) ∧
      Start (onBoard t front back) u (jump y ((resumeAt t front.length)+11)) (n+price t W) ∧
      Chrono.Tint.Entry.Delta H.main Y.main ∧ Y.aux=H.aux ∧ Chrono.Trail.Args Y.env N e p₀ p ∧
      Inputs (tape y) X w k name ∧ pick (y.index 21) g₀ j=(e,p) ∧
      Chrono.Relay.Live Y.main N Z.desk.s ∧ Wired Y.main Z.desk.s:=by
  have nn:N≤n:=by
    have l:U.ix 1≤n:=pre.moves.2 1
    rw [buf.live.factors.dim] at l;exact l
  obtain ⟨y,l₀,first,cost,fresh,keep,inputs,right,done⟩:=retained C weights front (finish 1++back)
    (ret:=(resumeAt t front.length)) c a mk pay cab m high δ buf cap vis ceiling nn pre (by omega) (by unfold resumeAt at stop;omega) space
  let σ:=lower b C (jump y (resumeAt t front.length))
  let V:=save H .hit 0
  have ready:Const V.env:=⟨c.one,c.neg,c.space⟩
  have atIx (i:Nat) (si:Small b i):index σ i=y.index i:=by
    have low:Small b (y.index i):=space.down (done.moves.2 i)
    simp only [index,σ,lower,jump,idx_eq si,idx_eq low]
  have hw:index σ 1=N:=(atIx 1 (c.space.down (by decide))).trans keep.live.factors.dim
  have hv:=atIx 21 (c.space.down (by decide))
  have L:=finishLines t front back (space.down (by omega))
  obtain ⟨Y,q₁,path,fee,fr,aux,ok,live,wire⟩:=finishArgs (C:=C) (I:=⟨image b C u,weights⟩)
    (H:=V) L a mk pay ready hw hv vis answer same ((right j).trans orientation)
    track covered physical bound len cash
  have after:=resume (y:=y) path
  have cost₁:l₀+q₁≤price t W+943*N+6106:=by omega
  have started:=forward (y:=y) (pc:=resumeAt t front.length) done
    (Nat.le_trans stop (Nat.le_add_right _ _))
  change Native.Run _ _ (onBoard t front back) _ _ _ at first
  refine ⟨y,Y,l₀+q₁,?_,cost₁,fresh,keep,started,fr,aux,ok,inputs,(right j).trans orientation,live,wire⟩
  exact first.append after

#print axioms actualArgFlag
end WordAudit.Schur

namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n
local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver front back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt front t

theorem bridgeArgFlag (r:Realized sc u x k tx) (a:Aim A X₀ name nn)
    (low:2≤nn) (c:Const H.env) (dst:index σ 26=idx) (last:index σ 19=nn)
    (half:Half A H.main nn X₀ name Q l.offset) (fr:Frame A H.main)
    (vis:Present A nn X₀ x.book k name) (old:tracks A 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)

    (space:Small b (n+amt+price t W)) (fit:exitPC≤n)
    (pre:Start image₀ u (pack ctrl U (front.length+24)) n)
    (same:l.desk=(X₀).desk)
    (orientation:BoardCalendar.orient (r.pre.state.mounted.st.shiftBoard δ) k P₀ G₀ J₀ r.sites.mem=(e,p))
    (cash:Station.Cascade (l.before (r.pre.state.mounted.st.shiftBoard δ) δ)
      (r.pre.state.mounted.st.shiftBoard δ) k G₀ P₀ r.sites.mem sc δ Q pool e p xs cells G t' d' out):
    let a₀:=r.pre.state.mounted.st
    let B:=a₀.shiftBoard δ
    let Z:=((l.before B δ).openArm B k r.sites.mem δ Q pool P₀ p xs).shade cells
    ∃ (y:Ctrl F P) (Y:File b) (q₀ j:Nat),
      Native.Run C (env C u weights) image₀ (atPC σ H front.length)
        (.step (state C Y (jump y exitPC))) q₀ ∧
      q₀≤amt+price t W+1558*nn+6114 ∧ j≤amt ∧
      Start image₀ u (jump y exitPC) (n+j+price t W) ∧ Buffer t S nn W D (tape y) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→y.index i=index σ i) ∧
      (∀i,3≤i→i<y.index 2→y.field i=U.mem i) ∧ Chrono.Trail.Args Y.env nn e P₀ p ∧ Y.aux=H.aux ∧
      Inputs (tape y) X₀ x.book k name ∧ pick (y.index 21) G₀ J₀=(e,p) ∧
      Chrono.Relay.Live Y.main nn Z.desk.s ∧ Wired Y.main Z.desk.s ∧
      ∃M₁:Mem b,Reply.Residue H.main M₁ X₀ Q ∧ tracks M₁ 0 nn (mixed Q l.offset X₀) ∧
        Chrono.Tint.Entry.Delta M₁ Y.main:=by
  have fit':cut≤n:=Nat.le_trans (show cut≤exitPC by unfold endAt resumeAt;omega) fit
  obtain ⟨V,Z,f₁,j,run,fee,small,start',buffer,fixed,field,lit,aux,vis',track,res,done,ceiling⟩:=
    joined (weights:=weights) (front:=front) (back:=back) (l:=l) r a low c dst last half fr vis old le
      pos high shown buf cap model size hp ceil (space.down (Nat.le_add_right _ _)) fit' pre
  have a₀:=r.pre.state.mounted.st
  have bud:x.book.stalk k<nn:=a.live _ (a₀.armed.ready.live.live (a₀.flag r.sites.mem r.sites.pay).2)
  have room:Small b (n+j+price t W):=space.down (Nat.add_le_add_right (Nat.add_le_add_left small _) _)
  obtain ⟨y,Y,f₂,path,fee₂,keep,final,post,delta₂,aux₂,ready,inputs,face,newW,newG⟩:=
    actualArgFlag (ctrl:=ctrl) (U:=Z) (H:=V) (j:=J₀) C weights (prelude front t) back lit a₀ r.sites.mem
      r.sites.pay r.pre.state.mounted.stock.cab model ceil buffer cap vis' ceiling start'
      (Nat.le_trans fit (Nat.le_add_right _ _)) room done.tip same orientation track
      (Reply.covered r a.live l.offset) done.toNarrow bud (count r size) cash
  refine ⟨y,Y,f₁+f₂,j,run.append path,?_,small,post,final,?_,?_,ready,aux₂.trans aux,inputs,face,newW,newG,_,res,track,delta₂⟩
  · omega
  · intro i si hi m
    have floor:49≤Tab:=by unfold StencilPort.header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
    exact (keep.same _ (by omega)).trans (fixed i si hi m)
  intro i hi lt
  have z:y.index 2=Z.ix 2:=keep.same _ (by decide)
  exact (keep.mem _ hi (Nat.lt_of_lt_of_eq lt z)).trans (field i hi)

#print axioms bridgeArgFlag
end WordAudit.Schur

namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n
local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver front back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt front t

variable {ticket:Pocket F P}

theorem witnessedArgFlag (r:Realized sc u x k tx) (a:Aim A X₀ name nn)
    (low:2≤nn) (c:Const H.env) (dst:index σ 26=idx) (last:index σ 19=nn)
    (half:Half A H.main nn X₀ name Q l.offset) (fr:Frame A H.main)
    (vis:Present A nn X₀ x.book k name) (old:tracks A 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)

    (space:Small b (n+amt+price t W)) (fit:exitPC≤n)
    (pre:Start image₀ u (pack ctrl U (front.length+24)) n)
    (same:l.desk=(X₀).desk)
    (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state l δ t' d' k ticket):
    let a₀:=r.pre.state.mounted.st
    let B:=a₀.shiftBoard δ
    let pool:=Station.splitPool u x.book k x.routes
    let p:=(BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).2
    let xs:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
    let cells:=Station.dictionary X₀ x.book k Q pool
    let Z:=((l.before B δ).openArm B k r.sites.mem δ Q pool P₀ p xs).shade cells
    ticket.result.front.desk.s=(if Log.mustFold Z.desk p P₀
      then (Z.fold (conduit P₀ xs) t' d').desk.s else Z.desk.s) ∧
    ∃ (y:Ctrl F P) (Y:File b) (q₀ j:Nat),
      Native.Run C (env C u weights) image₀ (atPC σ H front.length)
        (.step (state C Y (jump y exitPC))) q₀ ∧
      q₀≤amt+price t W+1558*nn+6114 ∧ j≤amt ∧
      Start image₀ u (jump y exitPC) (n+j+price t W) ∧ Buffer t S nn W D (tape y) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→y.index i=index σ i) ∧
      (∀i,3≤i→i<y.index 2→y.field i=U.mem i) ∧ Chrono.Trail.Args Y.env nn
        (BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).1 P₀ p ∧ Y.aux=H.aux ∧
      Inputs (tape y) X₀ x.book k name ∧
      pick (y.index 21) G₀ J₀=BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem ∧
      Chrono.Relay.Live Y.main nn Z.desk.s ∧ Wired Y.main Z.desk.s ∧
      ∃M₁:Mem b,Reply.Residue H.main M₁ X₀ Q ∧ tracks M₁ 0 nn (mixed Q l.offset X₀) ∧
        Chrono.Tint.Entry.Delta M₁ Y.main:=by
  have rule:=open₀.releasedCascade event same
  let a₀:=r.pre.state.mounted.st
  let B:=a₀.shiftBoard δ
  let pool₀:=Station.splitPool u x.book k x.routes
  let pair:=BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem
  let xs₀:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q pool₀
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade (l.before B δ) B k G₀ P₀ r.sites.mem sc δ Q pool₀ pair.1 pair.2
      xs₀ cells₀ G₁ t' d' ticket.result.front.desk.s:=rule
  exact ⟨hand.post,bridgeArgFlag (front:=front) (back:=back) (weights:=weights) (l:=l) r a low c
    dst last half fr vis old le pos high shown buf cap model size hp ceil space fit pre same rfl hand⟩

#print axioms witnessedArgFlag
end WordAudit.Schur

namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n

open WordAudit.Pairs.Build (issueMatrix staged Arms)
def stagedAt (front : List Native.Code):=front++issueMatrix front.length

theorem stagedAt_length (front:List Native.Code):(stagedAt front).length=front.length+19:=by
  rw [stagedAt,List.length_append];rfl

theorem stagedAt_lines (m:Small b (stagedAt front).length):
    Lines b front.length (issueMatrix front.length) (receiver (stagedAt front) back t):=by
  refine ⟨by rw [stagedAt,List.length_append] at m;exact m,?_⟩
  intro i hi
  rw [splice,Reply.attach,Mating.link,Lane.scanned,List.append_assoc,List.append_assoc]
  exact WordBootCell.embedded front (issueMatrix front.length) _ i hi

theorem stagedAt_pass {V:File b} (m:passage C I σ prog front.length 0 19 H V n):
    Native.Run C I prog (atPC σ H front.length) (.step (atPC σ V (stagedAt front).length)) n:=by
  rw [stagedAt_length]
  exact m

local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver (stagedAt front) back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt (stagedAt front) t

variable {ticket:Pocket F P}

theorem issued (r:Realized sc u x k tx) (a:Aim H.main X₀ name nn)
    (low:2≤nn) (c:Arms H.env nn k (PortController.grand u)) (dst:index σ 26=idx) (last:index σ 19=nn)
    (pkt:Build.Pack H.main nn u x k tx name) (arch:Anchor.Witness sc u x k H.aux name)
    (width:2*PortController.grand u≤nn) (sz:Small b (l.offset+PortController.grand u))
    (room:∀j∈tx.children,Small b (l.offset+(PortController.grand u+j)+1))
    (vis:Present H.main nn X₀ x.book k name) (old:tracks H.main 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)

    (space:Small b (n+amt+price t W)) (fit:exitPC≤n)
    (pre:Start image₀ u (pack ctrl U ((stagedAt front).length+24)) n)
    (same:l.desk=(X₀).desk)
    (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state l δ t' d' k ticket):
    let a₀:=r.pre.state.mounted.st
    let B:=a₀.shiftBoard δ
    let pool:=Station.splitPool u x.book k x.routes
    let p:=(BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).2
    let xs:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
    let cells:=Station.dictionary X₀ x.book k Q pool
    let Z:=((l.before B δ).openArm B k r.sites.mem δ Q pool P₀ p xs).shade cells
    ticket.result.front.desk.s=(if Log.mustFold Z.desk p P₀
      then (Z.fold (conduit P₀ xs) t' d').desk.s else Z.desk.s) ∧
    ∃ (y:Ctrl F P) (Y:File b) (q₀ j:Nat),
      Native.Run C (env C u weights) image₀ (atPC σ H front.length)
        (.step (state C Y (jump y exitPC))) q₀ ∧
      q₀≤amt+price t W+1618*nn+10066+735*PortController.grand u+4803*tx.children.length ∧ j≤amt ∧
      Start image₀ u (jump y exitPC) (n+j+price t W) ∧ Buffer t S nn W D (tape y) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→y.index i=index σ i) ∧
      (∀i,3≤i→i<y.index 2→y.field i=U.mem i) ∧ Chrono.Trail.Args Y.env nn
        (BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).1 P₀ p ∧ Y.aux=H.aux ∧
      Chrono.Relay.Live Y.main nn Z.desk.s ∧ Wired Y.main Z.desk.s ∧
      ∃M₀ M₁:Mem b,Frame H.main M₀ ∧ Build.Hidden M₀ nn l.offset (PortController.grand u) k ∧
        Reply.Residue M₀ M₁ X₀ Q ∧ tracks M₁ 0 nn (mixed Q l.offset X₀) ∧
        Chrono.Tint.Entry.Delta M₁ Y.main:=by
  have hi:(stagedAt front).length+24≤n:=pre.moves.1
  have lines:Lines b front.length (issueMatrix front.length) image₀:=stagedAt_lines (space.down (by omega))
  have ix:U.ix 1≤n:=pre.moves.2 1
  rw [buf.live.factors.dim] at ix
  have ok:2≤price t W:=by unfold price;omega
  obtain ⟨V,m,begin₀,bound,fr,aux,lit,half,hid⟩:=staged (C:=C) (I:=env C u weights) (σ:=σ)
    lines a pkt r arch (space.down (by omega)) width sz c room vis old same
  obtain ⟨post,y,Y,q₀,j,run,fee,small,other,buf',r₁,r₂,const,aux',alive,wired,res⟩:=
    witnessedArg (front:=stagedAt front) (back:=back) (weights:=weights) (H:=V) r a low lit.toConst
      dst last half fr vis old le pos high shown buf cap model size hp ceil space fit pre same event open₀
  obtain ⟨M₁,residue,mixed₁,delta⟩:=res
  have begin':=stagedAt_pass (front:=front) begin₀
  exact ⟨post,y,Y,_,j,begin'.append run,by omega,small,other,buf',r₁,r₂,const,aux'.trans aux,alive,wired,_,_ ,fr,hid,residue,mixed₁,delta⟩
#print axioms issued
end WordAudit.Schur

namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Chrono.Tint (Reads load)
open WordWide (lit)
open WordAudit.Pairs.Build (at8 Gets pickLive linkAt back countLit)
open Nest (Tabs)
open Chrono.Tint.Entry (Wired)
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k N b d i j:Nat} {name:Nat→Nat} {ρ:Env b} {h:Mem b} {e:Expr}


open Chrono (tracks)
open Chrono.Tint (number)
open WordAudit.Foreign.Weave (response)
open Pairs (Realized)
open Pairs.Build (Aim Pack)
variable {x:Sheet F P} {t:Tick F P}



theorem receiptSaved (a:Aim h x.pre.line name N) (r:Realized sc u x k t)
    (st:Nest.State ρ N k) (alive:Chrono.Relay.Live h N x.pre.line.desk.s)
    (wired:Wired h x.pre.line.desk.s) (old:tracks h 0 N (number x.pre.line.desk))
    (tabs:Tabs h N x.book) (ids:∀j∈x.book.cs,j<N)
    (answers:∀j∈t.children,get h .gram 8 22 j=Nest.encode (response u x j k t name)):
    ∃h' q,Exec h ρ install h' q ∧ q≤104+214*N+Nest.budget N x.book.cs.length t.children.length ∧
      Aim h' x.pre.line name N ∧ Pack h' N u x k t name ∧
      Present h' N x.pre.line x.book k name ∧ tracks h' 0 N (number x.pre.line.desk) ∧
      ∀x,Small b x→∀y,Small b y→(x≠8 ∨ y<22)→∀i,get h' .gram x y i=get h .gram x y i:=by
  have sm:=a.lit
  let H:=put h .gram 8 27 0 k
  have key:get H .gram 8 27 0=k:=written (sm.down (by decide)) (sm.down (by decide)) small_zero st.parent.fit
  have entry:∃n,Exec h ρ (.store .gram (lit 8) (lit 27) .zero (.reg .dig)) H n ∧ n≤100:=
    ⟨_,.store (st.toConst.literal 8 (by decide)) (st.toConst.literal 27 (by decide)) zero_read
      (var_read st.parent),by decide⟩
  have tbl:Tabs H N x.book:=by
    have e:=Nest.outside (h:=h) 27 0 (k:Int)
    refine ⟨⟨?_,?_,?_⟩,tabs.sides,?_,?_⟩
    · intro j mj
      exact (e 2 (sm.down (by decide)) j (tabs.sm mj) (.inl (by decide)) 0).trans (tabs.all.first _ mj)
    · intro j mj
      exact (e 2 (sm.down (by decide)) j (tabs.sm mj) (.inl (by decide)) 1).trans (tabs.all.last _ mj)
    · intro j mj i mi
      exact (e 7 (sm.down (by decide)) j (tabs.sm mj) (.inl (by decide)) _).trans (tabs.all.bits _ mj _ mi)
    · exact (e 5 (sm.down (by decide)) 0 small_zero (.inl (by decide)) _).trans tabs.count
    intro i j hit
    exact (e 14 (sm.down (by decide)) 2 (sm.down (by decide)) (.inl (by decide)) _).trans
      (tabs.key i j hit)
  have id (j:Nat) (m:j∈t.children):j<N:=by
    rw [r.children] at m
    exact ids _ (List.mem_reverse.mp (List.mem_filter.mp m).1)
  have resp (j:Nat) (m:j∈t.children):get H .gram 8 22 j=Nest.encode (response u x j k t name):=
    (Nest.outside 27 0 (k:Int) 8 (sm.down (by decide)) 22 (sm.down (by decide)) (by decide) j).trans
      (answers _ m)
  obtain ⟨n,run,cost⟩:=entry
  obtain ⟨y,q,apply₀,⟨z,f,g⟩,pack,fee⟩:=Pairs.Build.refresh st tbl r id resp
  have copy (j:Nat) (hj:j≤27) (lo:j<22 ∨ 26<j) (i:Nat):
      get y .gram 8 j i=get H .gram 8 j i:=
    (g.block 8 (sm.down (by decide)) j (sm.down (by omega)) (by unfold Nest.safe;omega) i).trans
      (f.block 8 (sm.down (by decide)) j (sm.down (by omega)) (by omega) i)
  have step (j:Nat) (hj:j<22) (i:Nat):get y .gram 8 j i=get h .gram 8 j i:=
    (copy j (by omega) (.inl hj) i).trans
      (Nest.outside 27 0 (k:Int) 8 (sm.down (by decide)) j (sm.down (by omega)) (by omega) i)
  have line:tracks y 0 N (number x.pre.line.desk):=fun i hi=>(step 0 (by decide) i).trans (old i hi)
  refine ⟨y,_,.both run apply₀,by omega,⟨a.low,a.lit,a.live,a.dest,?_⟩,pack,
    ⟨(copy 27 (by decide) (by decide) _).trans key,pack.clock,⟨?_,?_,alive.room⟩,?_,?_,?_⟩,line,?_⟩
  · intro i mi
    exact ⟨(step 12 (by decide) _).trans (a.decode _ mi).inv,
      (step 13 (by decide) _).trans (a.decode _ mi).fwd,(step 14 (by decide) _).trans (a.decode _ mi).row⟩
  · intro i si
    rw [step 4 (by decide)];exact alive.toTable _ si
  · intro i plus
    unfold Chrono.Relay.parent Chrono.Relay.key
    rw [step 4 (by decide)];exact alive.valid _ plus
  · intro i plus
    exact (step 19 (by decide) _).trans (wired _ plus)
  · have on:=r.pre.state.mounted.st
    have live:x.book.stalk k∈x.pre.line.desk.shelf.axes:=on.armed.ready.live.live (on.flag r.sites.mem r.sites.pay).2
    rw [line _ (a.live _ live),number,ite_eq_left live]
  · intro i mi
    exact (step 13 (by decide) _).trans (a.decode _ mi).fwd
  intro x sx u su z i
  exact (g.block x sx u su (by unfold Nest.safe;omega) i).trans
    ((f.block x sx u su (by omega) i).trans (Nest.outside 27 0 (k:Int) x sx u su (by omega) i))

#print axioms receiptSaved
end WordAudit.Schur

namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n


open WordAudit.Pairs.Build (Arms)
open WordAudit.Foreign.Weave (response)
theorem inside_lines_issued (m:Small b (stagedAt (inside front)).length):
    Lines b front.length [.execute false install] (receiver (stagedAt (inside front)) back t):=by
  rw [stagedAt_length] at m
  refine ⟨m.down (by rw [inside_length];simp),?_⟩
  intro i hi
  rw [splice,Reply.attach,Mating.link,Lane.scanned,stagedAt,List.append_assoc,List.append_assoc,List.append_assoc]
  exact WordBootCell.embedded front [.execute false install] _ i hi

local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver (stagedAt (inside front)) back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt (stagedAt (inside front)) t

variable {ticket:Pocket F P}

theorem writtenLive (r:Realized sc u x k tx) (a:Aim H.main X₀ name nn)
    (low:2≤nn) (c:Arms H.env nn k (PortController.grand u)) (dst:index σ 26=idx) (last:index σ 19=nn)
    (arch:Anchor.Witness sc u x k H.aux name)
    (width:2*PortController.grand u≤nn) (sz:Small b (l.offset+PortController.grand u))
    (room:∀j∈tx.children,Small b (l.offset+(PortController.grand u+j)+1))
    (alive:Chrono.Relay.Live H.main nn (X₀).desk.s)
    (wired:Wired H.main (X₀).desk.s) (tabs:Nest.Tabs H.main nn x.book)
    (ids:∀j∈x.book.cs,j<nn)
    (answers:∀j∈tx.children,get H.main .gram 8 22 j=Nest.encode (response u x j k tx name))
    (old:tracks H.main 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)

    (space:Small b (n+amt+price t W)) (fit:exitPC≤n)
    (pre:Start image₀ u (pack ctrl U ((stagedAt (inside front)).length+24)) n)
    (same:l.desk=(X₀).desk)
    (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state l δ t' d' k ticket):
    let a₀:=r.pre.state.mounted.st
    let B:=a₀.shiftBoard δ
    let pool:=Station.splitPool u x.book k x.routes
    let p:=(BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).2
    let xs:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
    let cells:=Station.dictionary X₀ x.book k Q pool
    let Z:=((l.before B δ).openArm B k r.sites.mem δ Q pool P₀ p xs).shade cells
    ticket.result.front.desk.s=(if Log.mustFold Z.desk p P₀
      then (Z.fold (conduit P₀ xs) t' d').desk.s else Z.desk.s) ∧
    ∃ (y:Ctrl F P) (Y:File b) (q₀ j:Nat),
      Native.Run C (env C u weights) image₀ (atPC σ H front.length)
        (.step (state C Y (jump y exitPC))) q₀ ∧
      q₀≤amt+price t W+1832*nn+10171+735*PortController.grand u+4803*tx.children.length+
        Nest.budget nn x.book.cs.length tx.children.length ∧ j≤amt ∧
      Start image₀ u (jump y exitPC) (n+j+price t W) ∧ Buffer t S nn W D (tape y) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→y.index i=index σ i) ∧
      (∀i,3≤i→i<y.index 2→y.field i=U.mem i) ∧ Chrono.Trail.Args Y.env nn
        (BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).1 P₀ p ∧ Y.aux=H.aux ∧
      Chrono.Relay.Live Y.main nn Z.desk.s ∧ Wired Y.main Z.desk.s ∧
      ∃M₀ M₁ M₂:Mem b,
        (∀x,Small b x→∀y,Small b y→(x≠8 ∨ y<22)→∀i,get M₂ .gram x y i=get H.main .gram x y i) ∧
        Build.Pack M₂ nn u x k tx name ∧
        Frame M₂ M₀ ∧ Build.Hidden M₀ nn l.offset (PortController.grand u) k ∧
        Reply.Residue M₀ M₁ X₀ Q ∧ tracks M₁ 0 nn (mixed Q l.offset X₀) ∧
        Chrono.Tint.Entry.Delta M₁ Y.main:=by
  have hi:(stagedAt (inside front)).length+24≤n:=pre.moves.1
  have lines:Lines b front.length [.execute false install] image₀:=inside_lines_issued (space.down (by omega))
  obtain ⟨M,m,begin₀,bound,a',pkt,vis,old',keep⟩:=receiptSaved a r c.toState alive wired old tabs ids answers
  let V:File b:={H with main:=M}
  obtain ⟨post,y,Y,q₀,j,run,fee,small,other,buf',r₁,r₂,const,aux',alive',wired',M₀,M₁,fr,hid,res⟩:=
    issued (front:=inside front) (back:=back) (weights:=weights) (H:=V) r a' low c
      dst last pkt arch width sz room vis old' le pos high shown buf cap model size hp ceil space fit pre same event open₀
  have begin':=inside_pass (front:=front) (C:=C) (I:=env C u weights) (σ:=σ) (H:=H) lines begin₀
  exact ⟨post,y,Y,_,j,begin'.append run,by omega,small,other,buf',r₁,r₂,const,aux',alive',wired',M₀,M₁,M,keep,pkt,fr,hid,res⟩
#print axioms writtenLive
end WordAudit.Schur

namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n

open WordAudit.Pairs.Build (issueMatrix staged Arms)
local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver (stagedAt front) back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt (stagedAt front) t

variable {ticket:Pocket F P}

theorem issuedFlag (r:Realized sc u x k tx) (a:Aim H.main X₀ name nn)
    (low:2≤nn) (c:Arms H.env nn k (PortController.grand u)) (dst:index σ 26=idx) (last:index σ 19=nn)
    (pkt:Build.Pack H.main nn u x k tx name) (arch:Anchor.Witness sc u x k H.aux name)
    (width:2*PortController.grand u≤nn) (sz:Small b (l.offset+PortController.grand u))
    (room:∀j∈tx.children,Small b (l.offset+(PortController.grand u+j)+1))
    (vis:Present H.main nn X₀ x.book k name) (old:tracks H.main 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)

    (space:Small b (n+amt+price t W)) (fit:exitPC≤n)
    (pre:Start image₀ u (pack ctrl U ((stagedAt front).length+24)) n)
    (same:l.desk=(X₀).desk)
    (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state l δ t' d' k ticket):
    let a₀:=r.pre.state.mounted.st
    let B:=a₀.shiftBoard δ
    let pool:=Station.splitPool u x.book k x.routes
    let p:=(BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).2
    let xs:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
    let cells:=Station.dictionary X₀ x.book k Q pool
    let Z:=((l.before B δ).openArm B k r.sites.mem δ Q pool P₀ p xs).shade cells
    ticket.result.front.desk.s=(if Log.mustFold Z.desk p P₀
      then (Z.fold (conduit P₀ xs) t' d').desk.s else Z.desk.s) ∧
    ∃ (y:Ctrl F P) (Y:File b) (q₀ j:Nat),
      Native.Run C (env C u weights) image₀ (atPC σ H front.length)
        (.step (state C Y (jump y exitPC))) q₀ ∧
      q₀≤amt+price t W+1618*nn+10066+735*PortController.grand u+4803*tx.children.length ∧ j≤amt ∧
      Start image₀ u (jump y exitPC) (n+j+price t W) ∧ Buffer t S nn W D (tape y) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→y.index i=index σ i) ∧
      (∀i,3≤i→i<y.index 2→y.field i=U.mem i) ∧ Chrono.Trail.Args Y.env nn
        (BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).1 P₀ p ∧ Y.aux=H.aux ∧
      Inputs (tape y) X₀ x.book k name ∧
      pick (y.index 21) G₀ J₀=BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem ∧
      Chrono.Relay.Live Y.main nn Z.desk.s ∧ Wired Y.main Z.desk.s ∧
      ∃M₀ M₁:Mem b,Frame H.main M₀ ∧ Build.Hidden M₀ nn l.offset (PortController.grand u) k ∧
        Reply.Residue M₀ M₁ X₀ Q ∧ tracks M₁ 0 nn (mixed Q l.offset X₀) ∧
        Chrono.Tint.Entry.Delta M₁ Y.main:=by
  have hi:(stagedAt front).length+24≤n:=pre.moves.1
  have lines:Lines b front.length (issueMatrix front.length) image₀:=stagedAt_lines (space.down (by omega))
  have ix:U.ix 1≤n:=pre.moves.2 1
  rw [buf.live.factors.dim] at ix
  have ok:2≤price t W:=by unfold price;omega
  obtain ⟨V,m,begin₀,bound,fr,aux,lit,half,hid⟩:=staged (C:=C) (I:=env C u weights) (σ:=σ)
    lines a pkt r arch (space.down (by omega)) width sz c room vis old same
  obtain ⟨post,y,Y,q₀,j,run,fee,small,other,buf',r₁,r₂,const,aux',inputs,face,alive,wired,res⟩:=
    witnessedArgFlag (front:=stagedAt front) (back:=back) (weights:=weights) (H:=V) r a low lit.toConst
      dst last half fr vis old le pos high shown buf cap model size hp ceil space fit pre same event open₀
  obtain ⟨M₁,residue,mixed₁,delta⟩:=res
  have begin':=stagedAt_pass (front:=front) begin₀
  exact ⟨post,y,Y,_,j,begin'.append run,by omega,small,other,buf',r₁,r₂,const,aux'.trans aux,inputs,face,alive,wired,_,_ ,fr,hid,residue,mixed₁,delta⟩
#print axioms issuedFlag
end WordAudit.Schur
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Chrono.Tint (Reads load)
open WordWide (lit)
open WordAudit.Pairs.Build (at8 Gets pickLive linkAt back countLit)
open Nest (Tabs)
open Chrono.Tint.Entry (Wired)
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k N b d i j:Nat} {name:Nat→Nat} {ρ:Env b} {h:Mem b} {e:Expr}


open Chrono (tracks)
open Chrono.Tint (number)
open WordAudit.Foreign.Weave (response)
open Pairs (Realized)
open Pairs.Build (Aim Pack)
variable {x:Sheet F P} {t:Tick F P}



theorem receiptIndexed (a:Aim h x.pre.line name N) (r:Realized sc u x k t)
    (st:Nest.State ρ N k) (alive:Chrono.Relay.Live h N x.pre.line.desk.s)
    (wired:Wired h x.pre.line.desk.s) (old:tracks h 0 N (number x.pre.line.desk))
    (tabs:Tabs h N x.book) (ids:∀j∈x.book.cs,j<N)
    (answers:∀j∈t.children,get h .gram 8 22 j=Nest.encode (response u x j k t name)):
    ∃h' q,Exec h ρ install h' q ∧ q≤104+214*N+Nest.budget N x.book.cs.length t.children.length ∧
      Aim h' x.pre.line name N ∧ Pack h' N u x k t name ∧
      Present h' N x.pre.line x.book k name ∧ tracks h' 0 N (number x.pre.line.desk) ∧
      (∀r,r≠.gram→h' r=h r) ∧
      ∀x,Small b x→∀y,Small b y→(x≠8 ∨ y<22)→∀i,get h' .gram x y i=get h .gram x y i:=by
  have sm:=a.lit
  let H:=put h .gram 8 27 0 k
  have key:get H .gram 8 27 0=k:=written (sm.down (by decide)) (sm.down (by decide)) small_zero st.parent.fit
  have entry:∃n,Exec h ρ (.store .gram (lit 8) (lit 27) .zero (.reg .dig)) H n ∧ n≤100:=
    ⟨_,.store (st.toConst.literal 8 (by decide)) (st.toConst.literal 27 (by decide)) zero_read
      (var_read st.parent),by decide⟩
  have tbl:Tabs H N x.book:=by
    have e:=Nest.outside (h:=h) 27 0 (k:Int)
    refine ⟨⟨?_,?_,?_⟩,tabs.sides,?_,?_⟩
    · intro j mj
      exact (e 2 (sm.down (by decide)) j (tabs.sm mj) (.inl (by decide)) 0).trans (tabs.all.first _ mj)
    · intro j mj
      exact (e 2 (sm.down (by decide)) j (tabs.sm mj) (.inl (by decide)) 1).trans (tabs.all.last _ mj)
    · intro j mj i mi
      exact (e 7 (sm.down (by decide)) j (tabs.sm mj) (.inl (by decide)) _).trans (tabs.all.bits _ mj _ mi)
    · exact (e 5 (sm.down (by decide)) 0 small_zero (.inl (by decide)) _).trans tabs.count
    intro i j hit
    exact (e 14 (sm.down (by decide)) 2 (sm.down (by decide)) (.inl (by decide)) _).trans
      (tabs.key i j hit)
  have id (j:Nat) (m:j∈t.children):j<N:=by
    rw [r.children] at m
    exact ids _ (List.mem_reverse.mp (List.mem_filter.mp m).1)
  have resp (j:Nat) (m:j∈t.children):get H .gram 8 22 j=Nest.encode (response u x j k t name):=
    (Nest.outside 27 0 (k:Int) 8 (sm.down (by decide)) 22 (sm.down (by decide)) (by decide) j).trans
      (answers _ m)
  obtain ⟨n,run,cost⟩:=entry
  obtain ⟨y,q,apply₀,⟨z,f,g⟩,pack,fee⟩:=Pairs.Build.refresh st tbl r id resp
  have copy (j:Nat) (hj:j≤27) (lo:j<22 ∨ 26<j) (i:Nat):
      get y .gram 8 j i=get H .gram 8 j i:=
    (g.block 8 (sm.down (by decide)) j (sm.down (by omega)) (by unfold Nest.safe;omega) i).trans
      (f.block 8 (sm.down (by decide)) j (sm.down (by omega)) (by omega) i)
  have step (j:Nat) (hj:j<22) (i:Nat):get y .gram 8 j i=get h .gram 8 j i:=
    (copy j (by omega) (.inl hj) i).trans
      (Nest.outside 27 0 (k:Int) 8 (sm.down (by decide)) j (sm.down (by omega)) (by omega) i)
  have line:tracks y 0 N (number x.pre.line.desk):=fun i hi=>(step 0 (by decide) i).trans (old i hi)
  refine ⟨y,_,.both run apply₀,by omega,⟨a.low,a.lit,a.live,a.dest,?_⟩,pack,
    ⟨(copy 27 (by decide) (by decide) _).trans key,pack.clock,⟨?_,?_,alive.room⟩,?_,?_,?_⟩,line,?_,?_⟩
  · intro i mi
    exact ⟨(step 12 (by decide) _).trans (a.decode _ mi).inv,
      (step 13 (by decide) _).trans (a.decode _ mi).fwd,(step 14 (by decide) _).trans (a.decode _ mi).row⟩
  · intro i si
    rw [step 4 (by decide)];exact alive.toTable _ si
  · intro i plus
    unfold Chrono.Relay.parent Chrono.Relay.key
    rw [step 4 (by decide)];exact alive.valid _ plus
  · intro i plus
    exact (step 19 (by decide) _).trans (wired _ plus)
  · have on:=r.pre.state.mounted.st
    have live:x.book.stalk k∈x.pre.line.desk.shelf.axes:=on.armed.ready.live.live (on.flag r.sites.mem r.sites.pay).2
    rw [line _ (a.live _ live),number,ite_eq_left live]
  · intro i mi
    exact (step 13 (by decide) _).trans (a.decode _ mi).fwd
  · intro m ne
    exact (g.others m ne).trans ((f.other m ne).trans (by funext x y j;simp [H,WordRAM.put,ne]))
  intro x sx u su z i
  exact (g.block x sx u su (by unfold Nest.safe;omega) i).trans
    ((f.block x sx u su (by omega) i).trans (Nest.outside 27 0 (k:Int) x sx u su (by omega) i))

#print axioms receiptIndexed
end WordAudit.Schur


namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n


open WordAudit.Pairs.Build (Arms)
open WordAudit.Foreign.Weave (response)
theorem inside_lines_issuedFlag (m:Small b (stagedAt (inside front)).length):
    Lines b front.length [.execute false install] (receiver (stagedAt (inside front)) back t):=by
  rw [stagedAt_length] at m
  refine ⟨m.down (by rw [inside_length];simp),?_⟩
  intro i hi
  rw [splice,Reply.attach,Mating.link,Lane.scanned,stagedAt,List.append_assoc,List.append_assoc,List.append_assoc]
  exact WordBootCell.embedded front [.execute false install] _ i hi

local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver (stagedAt (inside front)) back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt (stagedAt (inside front)) t

variable {ticket:Pocket F P}

theorem writtenLiveFlag (r:Realized sc u x k tx) (a:Aim H.main X₀ name nn)
    (low:2≤nn) (c:Arms H.env nn k (PortController.grand u)) (dst:index σ 26=idx) (last:index σ 19=nn)
    (arch:Anchor.Witness sc u x k H.aux name)
    (width:2*PortController.grand u≤nn) (sz:Small b (l.offset+PortController.grand u))
    (room:∀j∈tx.children,Small b (l.offset+(PortController.grand u+j)+1))
    (alive:Chrono.Relay.Live H.main nn (X₀).desk.s)
    (wired:Wired H.main (X₀).desk.s) (tabs:Nest.Tabs H.main nn x.book)
    (ids:∀j∈x.book.cs,j<nn)
    (answers:∀j∈tx.children,get H.main .gram 8 22 j=Nest.encode (response u x j k tx name))
    (old:tracks H.main 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)

    (space:Small b (n+amt+price t W)) (fit:exitPC≤n)
    (pre:Start image₀ u (pack ctrl U ((stagedAt (inside front)).length+24)) n)
    (same:l.desk=(X₀).desk)
    (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state l δ t' d' k ticket):
    let a₀:=r.pre.state.mounted.st
    let B:=a₀.shiftBoard δ
    let pool:=Station.splitPool u x.book k x.routes
    let p:=(BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).2
    let xs:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
    let cells:=Station.dictionary X₀ x.book k Q pool
    let Z:=((l.before B δ).openArm B k r.sites.mem δ Q pool P₀ p xs).shade cells
    ticket.result.front.desk.s=(if Log.mustFold Z.desk p P₀
      then (Z.fold (conduit P₀ xs) t' d').desk.s else Z.desk.s) ∧
    ∃ (y:Ctrl F P) (Y:File b) (q₀ j:Nat),
      Native.Run C (env C u weights) image₀ (atPC σ H front.length)
        (.step (state C Y (jump y exitPC))) q₀ ∧
      q₀≤amt+price t W+1832*nn+10171+735*PortController.grand u+4803*tx.children.length+
        Nest.budget nn x.book.cs.length tx.children.length ∧ j≤amt ∧
      Start image₀ u (jump y exitPC) (n+j+price t W) ∧ Buffer t S nn W D (tape y) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→y.index i=index σ i) ∧
      (∀i,3≤i→i<y.index 2→y.field i=U.mem i) ∧ Chrono.Trail.Args Y.env nn
        (BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).1 P₀ p ∧ Y.aux=H.aux ∧
      Inputs (tape y) X₀ x.book k name ∧
      pick (y.index 21) G₀ J₀=BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem ∧
      Chrono.Relay.Live Y.main nn Z.desk.s ∧ Wired Y.main Z.desk.s ∧
      ∃M₀ M₁ M₂:Mem b,
        (∀r,r≠.gram→M₂ r=H.main r) ∧
        (∀x,Small b x→∀y,Small b y→(x≠8 ∨ y<22)→∀i,get M₂ .gram x y i=get H.main .gram x y i) ∧
        Build.Pack M₂ nn u x k tx name ∧
        Frame M₂ M₀ ∧ Build.Hidden M₀ nn l.offset (PortController.grand u) k ∧
        Reply.Residue M₀ M₁ X₀ Q ∧ tracks M₁ 0 nn (mixed Q l.offset X₀) ∧
        Chrono.Tint.Entry.Delta M₁ Y.main:=by
  have hi:(stagedAt (inside front)).length+24≤n:=pre.moves.1
  have lines:Lines b front.length [.execute false install] image₀:=inside_lines_issuedFlag (space.down (by omega))
  obtain ⟨M,m,begin₀,bound,a',pkt,vis,old',otherM,keep⟩:=receiptIndexed a r c.toState alive wired old tabs ids answers
  let V:File b:={H with main:=M}
  obtain ⟨post,y,Y,q₀,j,run,fee,small,other,buf',r₁,r₂,const,aux',inputs,face,alive',wired',M₀,M₁,fr,hid,res⟩:=
    issuedFlag (front:=inside front) (back:=back) (weights:=weights) (H:=V) r a' low c
      dst last pkt arch width sz room vis old' le pos high shown buf cap model size hp ceil space fit pre same event open₀
  have begin':=inside_pass (front:=front) (C:=C) (I:=env C u weights) (σ:=σ) (H:=H) lines begin₀
  exact ⟨post,y,Y,_,j,begin'.append run,by omega,small,other,buf',r₁,r₂,const,aux',inputs,face,alive',wired',M₀,M₁,M,otherM,keep,pkt,fr,hid,res⟩
#print axioms writtenLiveFlag
end WordAudit.Schur

