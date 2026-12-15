import WordSpotInvoke
import WordHighCross
import WordFieldCapLedger
import WordAuditCampus
import WordGaugeRecord
import WordSpotLast





namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)

variable {q W maxRows:Nat}

open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (tag fetchTag)
open Consult.Track.Flow.Grow (baseAt)
open Bias.Pay.Cycle (headCode)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open WordWide (lit)
variable {G:File b} {a₀:Virtual.Feed.Map}

local notation "sz" => physical u.n
local notation "sh" => baseAt tab u.n
local notation "num" => rows (baseAt tab u.n) (physical u.n)

theorem headAgain  (front tail:List Code) (pc:Small b (front.length+2))
    (hist:History H sc u x V M m d)
    (tb:TripleTable H V M m r w K) (space:Small b 66):
    ∃B,Run C I (front++headCode++tail) (atPC σ H front.length)
      (.step (atPC σ B (front.length+3))) 44 ∧
      TripleTable B V M m r w K ∧ atReg B.env .hit m ∧ Const B.env ∧ Keeps H B:=by
  let J:=save H .labels 1
  let G:=save J .scale (-1)
  have ent (j:Nat) (hj:j<3):=WordBootCell.embedded front headCode tail j hj
  have one:Fits b 1:=space.down (by decide)
  have neg:Fits b (-1):=space.down (by decide)
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels) (pc:=front.length)
    (pc.down (by omega)) (ent 0 (by decide)) one
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=J) (dst:=.scale) (pc:=front.length+1)
    (pc.down (by omega)) (ent 1 (by decide)) neg
  have cfg:Const G.env:=⟨ownEnv H .labels one,ownEnv J .scale neg,space⟩
  have layer:Eval G.main G.env (.load .gram (lit 13) .zero (lit 5)) m 40:=by
    rw [←hist.head]
    exact .load (cfg.literal _ (by decide)) .zero (cfg.literal _ (by decide))
  have fits:Fits b m:=by rw [←hist.head];exact Subtype.property _
  have t₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=.hit) pc (ent 2 (by decide)) layer fits
  exact ⟨save G .hit m,.more t₀ (.more t₁ (.one t₂)),
    ⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,tb.size⟩,ownEnv G .hit fits,⟨cfg.one,cfg.neg,space⟩,⟨rfl,rfl,rfl,rfl⟩⟩


theorem Remaining.surface (a:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (routes:Chrono.Record.Data H.main sz x) :
    WordAudit.Foreign.Weave.Surface H.main sz x name:=by
  have b:=a.post.bank
  have l:=(WordOrbit.Packed.high a.post.en.legal a.post.en.reached).2
  refine ⟨⟨b.mask,a.active,a.decoded,fun j hj i hi=>routes j hj i (l _ hi)⟩,
    ⟨b.ordered.count,b.ordered.keys⟩,?_,a.flags.gate⟩
  intro i hi
  rw [a.flags.rows _ (l _ hi),Tint.number,ite_eq_left hi,Int.natCast_add,Int.natCast_one]

theorem Remaining.receivers (a:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (book:Quoted sc u x a₀ G (digits u) m (highRows u) (highWidth u) K sh sz V M L U):
    Supply H.main sz x (fetchTag H.main 1) (fetchTag H.main 0) ∧
    Accounts sc u x (Virtual.vector V L U) (Virtual.prices M L U)
      (digits u) num (fetchTag H.main 1) (fetchTag H.main 0):=by
  have en:=a.post.en
  obtain ⟨rd,_,_,_,tr⟩:=en.reached.authorized
  have lim:=WordSize.tickets rd tr
  have size:2*grand u≤physical u.n:=by have:=(WordAudit.sizes en.legal).2.1;omega
  have z:=a.hist.ledger
  refine ⟨⟨a.post.bank.ordered,a.flags.role,a.flags.rows,a.post.bank.mask,
    (WordOrbit.Packed.high en.legal en.reached).2,
    fun k mk=>((WordOrbit.Stamp.capacity en.legal en.reached).2 k mk).1,lim.trans size,
    fun i _ p=>(tag (z.send i p (by simp)).1).1,fun k mk=>(tag (z.price k mk)).1⟩,⟨?_,?_⟩⟩
  · intro i _ p
    exact book.direct _ _ (tag (z.send i p (by simp)).1).2
  intro k mk
  exact book.direct _ _ (tag (z.price k mk)).2

#print axioms headAgain
#print axioms Remaining.receivers
end WordAudit.Clock.Agenda.Send



namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)

variable {q W maxRows:Nat}

open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (tag fetchTag)
open Consult.Track.Flow.Grow (baseAt)
open Bias.Pay.Cycle (headCode)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open WordWide (lit)
variable {G:File b} {a₀:Virtual.Feed.Map}

open Consult.Track.Flow.Grow (postKeep Across)
open Virtual.Feed (Quoted)
open WordBootAuxCPU (atPC)

theorem postedVisit (en:Weak recipe.tab u sc x name S X H n top Q V M D₀ m K)
    (cfg:ReadyFile H m) (roles:Flags H.main (physical u.n) x.line.desk)
    (mark:Marker.Stored H.main x.line) (live:Standing H sc u x V M m Q.origin)
    (hcap:Small b (header recipe.tab+5))
    (max:Small b (8*K)) (lim:Room b 8 1 16 (highWidth u))
    (size:Small b (rows (baseAt recipe.tab u.n) (physical u.n))) (lo:m≤baseAt recipe.tab u.n)
    (root:Rooted recipe.tab sc u x V M m H) (weights:Ix b→Word b)
    (d₀:Display C control X σ n)
    (bf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) (directory recipe.tab u.n) X)
    (start:Start prog u (pack control X pc) n)
    (hi:directory recipe.tab u.n+120*physical u.n≤X.ix (header recipe.tab+1))
    (atlas:Shelf.Atlas σ (directory recipe.tab u.n) (physical u.n) (grand u))
    (pos:σ.pc.val=pc)
    (site:At pc (mounted recipe pc meet rise) prog)
    (step:probePc recipe.tab pc≤n)
    (fit:closedPc recipe (probePc recipe.tab pc)≤n) (yes:meet≤n) (no:rise≤n)
    (room:Small b (n+mountedMax recipe u x)):
    let D:=directory recipe.tab u.n
    let N:=physical u.n
    let dest:=readyPc x meet rise (closedPc recipe (probePc recipe.tab pc))
    ∃J Z j z L U,Run C (env C u weights) prog ⟨σ,H⟩
        (.step (FieldCPU.state C J (pack control Z dest))) j ∧ j≤mountedCost recipe u x m ∧
      n≤z ∧ z≤n+mountedMax recipe u x ∧
      Buffer recipe.tab S N (FiveBound.width u.n) D Z ∧
      (∀i,surviving D N i→Z.ix i=X.ix i) ∧ D+120*N≤Z.ix (header recipe.tab+1) ∧
      Start prog u (pack control Z dest) z ∧ Across H.main J.main ∧
      Roots J x name Z z (selected x) ∧
      Shelf.Atlas (lower b C (pack control Z dest)) D N (grand u) ∧
      Display C control Z (lower b C (pack control Z dest)) z ∧
      Remaining recipe.tab u sc x name S Z J z top Q V M D₀ m K L U ∧
      (∃A,∃G:File b,A.name=name ∧ Quoted sc u x A G (digits u) m (highRows u) (highWidth u) K
        (baseAt recipe.tab u.n) N V M L U):=by

  obtain ⟨L₁,L₂,⟨front,tail,len,eq⟩,L₃⟩:=mount site (room.down (step.trans (Nat.le_add_right ..)))
  have pre:Small b (front.length+17):=room.down (by
    rw [len]
    unfold probePc at step
    omega)
  unfold mountedMax at room
  obtain ⟨τ,G,j,L,R,A,r,v,d₁,k₁,k₂,k₃,issued,gr⟩:=postKeep (I:=env C u weights)
    L₁ L₂ len eq pre en d₀ bf cfg roles mark live hcap start max lim size lo (room.down (by omega))
  have e:atPC σ H pc=⟨σ,H⟩:=by
    have t:idx b pc=σ.pc:=Fin.ext (pos ▸ idx_eq σ.pc.isLt)
    simp only [atPC,Ordinary.go,t]
  rw [e,len] at r
  let dest:=probePc recipe.tab pc
  let moved:=Ordinary.go τ dest
  have move:Display C control X moved (n+warm (physical u.n)):=⟨d₁.fixed,d₁.data,d₁.out,d₁.low⟩
  have here:moved.pc.val=dest:=idx_eq (room.down (step.trans (Nat.le_add_right _ _)))
  have ready:Rooted recipe.tab sc u x V M m G:=root.carry (fun k hk=>gr.high k (.inl (by omega)))
  have le:n≤n+warm (physical u.n):=Nat.le_add_right .. 
  have go:Start prog u (pack control X dest) (n+warm (physical u.n)):=
    ⟨⟨step.trans le,fun i=>(start.moves.2 i).trans le⟩,start.prog.trans le,start.rows.trans le,
      start.pairs.trans le,start.columns.trans le⟩
  obtain ⟨J,Z,u₁,z,run,cost,nz,bnd,buf,old,h₁,run₁,same,pin,book,valid,active⟩:=
    drive issued ready weights move bf go hi (carryAtlas atlas d₀ move) k₁ k₂ k₃ here L₃
      (fit.trans le) (yes.trans le) (no.trans le) (by rwa [Nat.add_assoc])
  refine ⟨J,Z,_,z,L,R,r.append run,Nat.add_le_add v cost,le.trans nz,by
    unfold mountedMax;omega,buf,old,h₁,run₁,?_,pin,book,valid,active,⟨A,G,issued.names,issued.quoted⟩⟩
  exact ⟨fun k hk i=>by unfold WordRAM.get; rw [same]; exact gr.high k hk i,
    fun j sj a b c d i k=>by unfold WordRAM.get;rw [same];exact gr.other j sj a b c d i k,
    fun j l ne ok i=>by unfold WordRAM.get;rw [same];exact gr.low j l ne ok i⟩


#print axioms postedVisit
end WordAudit.Clock.Agenda.Send


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)

variable {q W maxRows:Nat}

open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (tag fetchTag)
open Consult.Track.Flow.Grow (baseAt)
open Bias.Pay.Cycle (headCode)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open WordWide (lit)
variable {G:File b} {a₀:Virtual.Feed.Map}

open Virtual.Feed (Quoted)
local notation "sz" => physical u.n
local notation "sh" => baseAt tab u.n
local notation "num" => rows (baseAt tab u.n) (physical u.n)

theorem awaken (a:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (book:Quoted sc u x a₀ G (digits u) m (highRows u) (highWidth u) K sh sz V M L U)
    (names:a₀.name=name)
    (rt:Chrono.Record.Data H.main sz x)
    (st:Start prog u (pack control X p) n)
    (live:Shelf.Atlas (lower b C (pack control X p)) (directory tab u.n) sz (grand u))
    (loc:At p headCode prog) (fit:p+3≤n) (space:Small b 66):
    ∃B,Run C I prog (FieldCPU.state C H (pack control X p))
        (.step (FieldCPU.state C B (pack control X (p+3)))) 44 ∧
      Start prog u (pack control X (p+3)) n ∧
      atReg B.env .hit m ∧ Const B.env ∧ Keeps H B ∧
      Virtual.StateOf B V M m (highRows u) (highWidth u) K L U num ∧
      Shelf.Atlas (lower b C (pack control X (p+3))) (directory tab u.n) sz (grand u) ∧
      WordAudit.Foreign.Weave.Surface B.main sz x a₀.name ∧
      Supply B.main sz x (fetchTag B.main 1) (fetchTag B.main 0) ∧
      Accounts sc u x (Virtual.vector V L U) (Virtual.prices M L U)
        (digits u) num (fetchTag B.main 1) (fetchTag B.main 0) ∧
      Remaining tab u sc x name S X B n top Q V M D₀ m K L U:=by
  obtain ⟨front,tail,hp,eq⟩:=loc
  have cap:Small b (front.length+2):=a.post.dir.cap.down (by omega)
  obtain ⟨B,run,_,hit,c,kp⟩:=headAgain (C:=C) (I:=I) (σ:=lower b C (pack control X p))
    front tail cap a.hist a.prices.tags.store space
  rw [List.append_assoc,←eq,←hp] at run
  have start:Start prog u (pack control X (p+3)) n:=
    ⟨⟨fit,st.moves.2⟩,st.prog,st.rows,st.pairs,st.columns⟩
  have ready:=a.restore kp
  have surf:=a.surface rt
  obtain ⟨supply,acc⟩:=a.receivers book
  exact ⟨B,run,start,hit,c,kp,ready.prices.tags,live.keep (fun _ _ _=>rfl),by rw [kp.main,names];exact surf,
    by rw [kp.main];exact supply,by rw [kp.main];exact acc,ready⟩

#print axioms awaken
end WordAudit.Clock.Agenda.Send


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)

variable {q W maxRows:Nat}

open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (tag fetchTag)
open Consult.Track.Flow.Grow (baseAt)
open Bias.Pay.Cycle (headCode)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open WordWide (lit)
variable {G:File b} {a₀:Virtual.Feed.Map}

open Consult.Track.Flow.Grow (Across)

/-- Both misses, then restore the physical live counter for the clock. -/
theorem missed (en:Weak recipe.tab u sc x name S X H n top Q V M D₀ m K)
    (cfg:ReadyFile H m) (roles:Flags H.main (physical u.n) x.line.desk)
    (mark:Marker.Stored H.main x.line) (live:Standing H sc u x V M m Q.origin)
    (hcap:Small b (header recipe.tab+5))
    (max:Small b (8*K)) (lim:Room b 8 1 16 (highWidth u))
    (size:Small b (rows (baseAt recipe.tab u.n) (physical u.n))) (lo:m≤baseAt recipe.tab u.n)
    (root:Rooted recipe.tab sc u x V M m H) (weights:Ix b→Word b)
    (d₀:Display C control X σ n)
    (bf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) (directory recipe.tab u.n) X)
    (start:Start prog u (pack control X pc) n)
    (hi:directory recipe.tab u.n+120*physical u.n≤X.ix (header recipe.tab+1))
    (atlas:Shelf.Atlas σ (directory recipe.tab u.n) (physical u.n) (grand u))
    (pos:σ.pc.val=pc)
    (site:At pc (mounted recipe pc meet rise) prog)
    (fit:closedPc recipe (probePc recipe.tab pc)+3≤n) (yes:meet≤n) (no:rise≤n)
    (room:Small b (n+mountedMax recipe u x))

    (neg:x.line.desk.meet=none) (none:x.line.desk.discover=none)
    (loc:At (closedPc recipe (probePc recipe.tab pc)) headCode prog)
    (routes:Chrono.Record.Data H.main (physical u.n) x):
    let D:=directory recipe.tab u.n
    let N:=physical u.n
    let tag:=baseAt recipe.tab u.n
    let dest:=closedPc recipe (probePc recipe.tab pc)+3
    ∃B Z j z L U A,∃G:File b,Run C (env C u weights) prog ⟨σ,H⟩
        (.step (FieldCPU.state C B (pack control Z dest))) j ∧ j≤visit recipe u x ∧
      n≤z ∧ z≤n+mountedMax recipe u x ∧
      Buffer recipe.tab S N (FiveBound.width u.n) D Z ∧
      (∀i,surviving D N i→Z.ix i=X.ix i) ∧ D+120*N≤Z.ix (header recipe.tab+1) ∧
      Start prog u (pack control Z dest) z ∧ Across H.main B.main ∧
      atReg B.env .hit m ∧ Const B.env ∧
      Virtual.StateOf B V M m (highRows u) (highWidth u) K L U (rows tag N) ∧
      Shelf.Atlas (lower b C (pack control Z dest)) D N (grand u) ∧
      A.name=name ∧ Quoted sc u x A G (digits u) m (highRows u) (highWidth u) K tag N V M L U ∧
      WordAudit.Foreign.Weave.Surface B.main N x A.name ∧
      Supply B.main N x (fetchTag B.main 1) (fetchTag B.main 0) ∧
      Accounts sc u x (Virtual.vector V L U) (Virtual.prices M L U)
        (digits u) (rows tag N) (fetchTag B.main 1) (fetchTag B.main 0) ∧
      Remaining recipe.tab u sc x name S Z B z top Q V M D₀ m K L U:=by
  have step:probePc recipe.tab pc≤n:=by
    rw [←driverLen _ _ meet rise] at fit
    omega
  obtain ⟨J,Z,j,z,L,U,run,cost,ge,le,buf,high,up,st,across,_,next,display,r,A,G,names,book⟩:=
    postedVisit en cfg roles mark live hcap max lim size lo root weights d₀ bf start hi atlas pos
      site step (by omega) yes no room
  have dest:readyPc x meet rise (closedPc recipe (probePc recipe.tab pc))=
      closedPc recipe (probePc recipe.tab pc):=by
    simp only [readyPc,neg,none,Option.isSome_none,Bool.false_eq_true,ite_false]
  rw [dest] at run st next
  have space:=cfg.constants.space
  have e:=across.other 15 (space.down (by decide)) (by decide) (by decide) (by decide) (by decide)
  have rt:Chrono.Record.Data J.main (physical u.n) x:=fun k hk i hi=>(e _ _).trans (routes k hk i hi)
  obtain ⟨B,ev,ok,hit,config,keep,table,grid,surf,supply,act,ready⟩:=
    awaken (I:=env C u weights) r book names rt st next loc (fit.trans ge) space
  have bound:=visit_upper (x:=x) recipe lo
  exact ⟨B,Z,_,z,L,U,A,G,run.append ev,by omega,ge,le,buf,high,up,ok,by rw [keep.main];exact across,
    hit,config,table,grid,names,book,surf,supply,act,ready⟩

#print axioms missed
end WordAudit.Clock.Agenda.Send
