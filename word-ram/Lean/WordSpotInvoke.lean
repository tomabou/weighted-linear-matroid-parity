import WordSpotLiteral
import WordSpotRetain
import WordSpotRoute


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
open Consult.Track.Flow.Grow (Standing postAll prepare prompt baseAt prebill)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


def quotePc (tab:TensorBlocks.Table) (pc:Nat):=pc+37+Consult.Track.Flow.Grow.depth tab
def probePc (tab:TensorBlocks.Table) (pc:Nat):=quotePc tab pc+18

def mounted (a:Recipe .rect (2*k) (4*k+1)) (pc meet rise:Nat):List Code:=
  Consult.Track.Flow.Grow.prepare a.tab pc ++ (prompt a.tab (pc+37) ++
    (Virtual.Feed.script (quotePc a.tab pc) ++ driver a (probePc a.tab pc) meet rise))

theorem mount (site:At pc (mounted recipe pc meet rise) prog) (cap:Small b (probePc recipe.tab pc)):
    Lines b pc (Consult.Track.Flow.Grow.prepare recipe.tab pc) prog ∧
    Lines b (pc+37) (prompt recipe.tab (pc+37)) prog ∧
    (∃front tail:List Code,front.length=quotePc recipe.tab pc ∧
      prog=front++Virtual.Feed.script front.length++tail) ∧
    At (probePc recipe.tab pc) (driver recipe (probePc recipe.tab pc) meet rise) prog:=by
  unfold mounted at site
  have a:=site.split (n:=37) rfl
  have len:(prompt recipe.tab (pc+37)).length=Consult.Track.Flow.Grow.depth recipe.tab:=
    WordAudit.Foreign.Weave.span .. 
  have b':=a.2.split len
  have c:=b'.2.split (n:=18) rfl
  unfold probePc quotePc at cap
  refine ⟨a.1.lines (n:=37) rfl (cap.down (by omega)),b'.1.lines len (cap.down (by omega)),?_,c.2⟩
  obtain ⟨front,tail,pos,eq⟩:=c.1
  refine ⟨front,tail,pos.symm,?_⟩
  rw [←pos,eq,List.append_assoc]
  rfl

theorem carryAtlas (a:Shelf.Atlas σ D N g) (d₀:Display C control X σ n)
    (d₁:Display C control X τ z):Shelf.Atlas τ D N g:=by
  apply a.keep
  intro i l h
  have :=Shelf.small _ a.okay
  have :=a.small
  have :=a.okay
  unfold Shelf.links at h
  unfold Shelf.cells at l h
  have si:=a.room.down (show i≤D+48*N by omega)
  rw [d₁.fixed _ si (.inr (.inr (by omega))),d₀.fixed _ si (.inr (.inr (by omega)))]

#print axioms mount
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
open Consult.Track.Flow.Grow (Standing postAll prepare prompt baseAt prebill)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


def mountedMax (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P) (x:Sheet F P):=
  warm (physical u.n)+tripMax a u x

def mountedCost (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P) (x:Sheet F P) (m:Nat):=
  prebill a.tab u.n m+(tripFee a u x+1)

/-- Prepares the live history, quotes both price families, and executes both
ordered probes on the same physical file, including both false-hit resumes. -/
theorem invokeFrom (en:Weak recipe.tab u sc x name S X H n top Q V M D₀ m K)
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
      Start prog u (pack control Z dest) z ∧ (∀k,(k≤4 ∨ 6≤k ∧ k≤8)→∀i,get J.main .gram 13 i k=get H.main .gram 13 i k) ∧
      Roots J x name Z z (selected x) ∧
      Shelf.Atlas (lower b C (pack control Z dest)) D N (grand u) ∧
      Display C control Z (lower b C (pack control Z dest)) z ∧
      Remaining recipe.tab u sc x name S Z J z top Q V M D₀ m K L U:=by

  obtain ⟨L₁,L₂,⟨front,tail,len,eq⟩,L₃⟩:=mount site (room.down (step.trans (Nat.le_add_right ..)))
  have pre:Small b (front.length+17):=room.down (by
    rw [len]
    unfold probePc at step
    omega)
  unfold mountedMax at room
  obtain ⟨τ,G,j,L,R,A,r,v,d₁,k₁,k₂,k₃,issued,gr⟩:=postAll (I:=env C u weights)
    L₁ L₂ len eq pre en d₀ bf cfg roles mark live hcap start max lim size lo (room.down (by omega))
  have e:atPC σ H pc=⟨σ,H⟩:=by
    have t:idx b pc=σ.pc:=Fin.ext (pos ▸ idx_eq σ.pc.isLt)
    simp only [atPC,Ordinary.go,t]
  rw [e,len] at r
  let dest:=probePc recipe.tab pc
  let moved:=Ordinary.go τ dest
  have move:Display C control X moved (n+warm (physical u.n)):=⟨d₁.fixed,d₁.data,d₁.out,d₁.low⟩
  have here:moved.pc.val=dest:=idx_eq (room.down (step.trans (Nat.le_add_right _ _)))
  have ready:Rooted recipe.tab sc u x V M m G:=root.carry (fun k hk=>gr k (.inl (by omega)))
  have le:n≤n+warm (physical u.n):=Nat.le_add_right .. 
  have go:Start prog u (pack control X dest) (n+warm (physical u.n)):=
    ⟨⟨step.trans le,fun i=>(start.moves.2 i).trans le⟩,start.prog.trans le,start.rows.trans le,
      start.pairs.trans le,start.columns.trans le⟩
  obtain ⟨J,Z,u₁,z,run,cost,nz,bnd,buf,old,h₁,run₁,same,pin,book,valid,active⟩:=
    drive issued ready weights move bf go hi (carryAtlas atlas d₀ move) k₁ k₂ k₃ here L₃
      (fit.trans le) (yes.trans le) (no.trans le) (by rwa [Nat.add_assoc])
  refine ⟨J,Z,_,z,L,R,r.append run,Nat.add_le_add v cost,le.trans nz,by
    unfold mountedMax;omega,buf,old,h₁,run₁,?_,pin,book,valid,active⟩
  intro k hk i
  unfold WordRAM.get
  rw [same]
  exact gr k hk i

#print axioms invokeFrom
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

open WordBootAuxCPU (atPC)
open Gift.Restore (Keeps)
open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Cross (forkAt)
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}

open WordOrbit WordRelative.Source WordAudit
open Spot.Tariff (mass factor)
open PortChart.Exit.Chronicle
open ParityGuard
variable {a:Sheet F P} {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}


open Consult.Track.Flow.Grow (prebill baseAt)
open Virtual.Feed (quoteBill)
open Selector (warm)

/-- One complete visit, including a uniform upper envelope for every
admissible live-label count, and the optional same-ancestor dispatch. -/
def visit (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P) (x:Sheet F P):=
  mountedCost a u x (baseAt a.tab u.n)+(180*physical u.n+584)

theorem visit_upper (a:Recipe .rect (2*k) (4*k+1)) (h:m≤baseAt a.tab u.n):
    mountedCost a u x m+(180*physical u.n+584)≤visit a u x:=by
  unfold visit mountedCost prebill quoteBill
  omega

theorem visitBound (recipe:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (len:(WordClockMin.task x).xs.length≤6*grand u):
    visit recipe u x≤(factor recipe+3000000)*mass (grand u):=by
  have h:=ticketBound recipe legal len
  obtain ⟨pos,_,size⟩:=WordAudit.sizes legal
  have le:grand u≤mass (grand u):=Nat.le_mul_of_pos_right _ (Nat.mul_pos (blockDims pos).1 (Nat.succ_pos _))
  have hi:baseAt recipe.tab u.n≤52*physical u.n:=by
    unfold baseAt shift
    split <;> omega
  unfold ticket at h
  unfold visit mountedCost prebill quoteBill Virtual.Feed.rows warm
  rw [Nat.add_mul] at h ⊢
  omega

def probeBill (recipe:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (t:Sheet F P) (ls:List (Invoice F P)) :=
  (ls.map (fun i=>visit recipe u i.tick.base)).sum + visit recipe u t

 theorem visitsAll {D E:PortLedger.Record} {z:Sheet F P} {r:Ready sc u a}
    {bs:List Bill} {ts:List (WordAudit.Tick F P)}
    (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (chain:Chain r D z E bs ts ls) (track:Tracked u a D):
    probeBill tab u z ls≤(ls.length+1)*((factor tab+3000000)*mass (grand u)):=by
  induction chain with
  | @stop x a D _ _=>
    simpa [probeBill] using visitBound (x:=x) tab legal (WordClockMin.length a track).1
  | @cons x a D y z E G b bs r ts m ls δ step pay issued act fee price rest ih =>
    have bound:=visitBound (x:=x) tab legal (WordClockMin.length a track).1
    have tail:=ih pay.next
    unfold probeBill at tail ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,issued.whereAt]
    rw [Nat.succ_mul (ls.length+1)]
    omega

theorem probePhase (tab:RollKernel.Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (p:Phase c ls):
    probeBill tab u (contactAt c).x ls ≤ 33*(factor tab+3000000)*
      (grand u*(grand u*(((grand u).sqrt+1)*((6*grand u).log2+2)))):=by
  obtain ⟨D,E,bs,ts,t,chain⟩:=p.trace
  have count:=p.bound.1
  have pos:=(sizes legal).1
  refine (visitsAll tab legal chain t).trans ((Nat.mul_le_mul_right _
    (show ls.length+1≤33*grand u by omega)).trans ?_)
  unfold mass blockWidth height
  exact le_of_eq (by ring)


#print axioms probePhase
end WordAudit.Clock.Agenda.Send
