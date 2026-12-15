import WordSpotMiss
import WordSpotBoundary
import WordGiftWatermark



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
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}


structure Lanes (a:Recipe .rect (2*k) (4*k+1)) (b:Nat) (prog:List Code)
    (front:List Code) (ex:FieldCPU.Joined.Exits) (exit alt q:Nat):Prop where
  names:Lines b q unpack prog
  route:Lines b (q+5) (Consult.Track.Flow.block a front ex exit (q+5) alt) prog

def Armoured (C:Codec F f) (prog:List Code) (tab:TensorBlocks.Table)
    (sc:Scalars P) (u:ParityCode.Input F P) (pc K:Nat)
    (x:Sheet F P) (s:Machine b f) (m n:Nat):Prop:=
  ∃control H X name S Q V M D₀ top,
    s=FieldCPU.state C H (pack control X pc) ∧
    Packet C prog tab sc u pc K x control H X name S Q V M D₀ top m n ∧ Numbers H.main x top

theorem Armoured.on (p:Armoured C prog tab sc u pc K x s m n):
    PresentAt C prog tab sc u pc K x s m n:=by
  obtain ⟨c,H,X,name,S,Q,V,M,D₀,top,e,p,_⟩:=p
  exact ⟨c,H,X,name,S,Q,V,M,D₀,top,e,p⟩

structure Dock (C:Codec F f) (prog:List Code) (tab:TensorBlocks.Table)
    (u:ParityCode.Input F P) (sc:Scalars P) (x:Sheet F P)
    (ctrl:Ctrl F P) (X:RollCode.Tape F) (p:Nat) (H:File b) (name:Nat → Nat)
    (S:FiveStore.Store F) (Q:Consult.Roster.Slots) (V:Store) (M:Nat → Int)
    (D₀ L U:Nat → Nat) (z top m K:Nat):Prop where
  res:Remaining tab u sc x name S X H z top Q V M D₀ m K L U
  start:Start prog u (pack ctrl X p) z
  blank:ctrl.result=[]
  fits:prog.length≤z
  buf:Buffer tab S (physical u.n) (FiveBound.width u.n) (directory tab u.n) X
  space:directory tab u.n+physical u.n*physical u.n≤X.ix (header tab+1)
  atlas:Shelf.Atlas (lower b C (pack ctrl X p)) (directory tab u.n) (physical u.n) (grand u)
  history:CopyMap.History H.main x.book (physical u.n)
  routes:Chrono.Record.Data H.main (physical u.n) x
  counter:Numbers H.main x top

theorem Dock.move (a:Dock C prog tab u sc x control X p H name S Q V M D₀ L U z top m K)
    (keep:Keeps H B):
    Dock C prog tab u sc x control X p B name S Q V M D₀ L U z top m K:=by
  exact ⟨a.res.restore keep,a.start,a.blank,a.fits,a.buf,a.space,a.atlas,
    by rw [keep.main];exact a.history,by rw [keep.main];exact a.routes,by rw [keep.main];exact a.counter⟩

theorem Packet.dock
    (a:Packet C prog tab sc u pc K x control H X name S Q V M D₀ top m n)
    (nums:Numbers H.main x top)
    (res:Remaining tab u sc x name S Z B z top Q V M D₀ m K L U)
    (len:n≤z) (start:Start prog u (pack control Z p) z)
    (buf:Buffer tab S (physical u.n) (FiveBound.width u.n) (directory tab u.n) Z)
    (same:∀i,surviving (directory tab u.n) (physical u.n) i→ Z.ix i=X.ix i)
    (atlas:Shelf.Atlas (lower b C (pack control Z p)) (directory tab u.n) (physical u.n) (grand u))
    (f:Across H.main B.main):
    Dock C prog tab u sc x control Z p B name S Q V M D₀ L U z top m K:=by
  have sm:=a.cfg.constants.space
  have h:=f.other 2 (sm.down (by decide)) (by decide) (by decide) (by decide) (by decide)
  have g:=f.other 15 (sm.down (by decide)) (by decide) (by decide) (by decide) (by decide)
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  refine ⟨res,start,a.blank,a.fits.trans len,buf,?_,atlas,
    ⟨fun j hj=>(h _ _).trans (a.history.left j hj),fun j hj=>(h _ _).trans (a.history.right j hj),
      a.history.bound⟩,fun k hk i hi=>(g _ _).trans (a.routes k hk i hi),
    ⟨(f.high 6 (by decide) _).trans nums.topAt,(f.high 7 (by decide) _).trans nums.basis,
      (f.high 8 (by decide) _).trans nums.reals⟩⟩
  rw [same _ (by unfold surviving directory;omega)]
  exact a.baseHigh

structure Quiet (tab:TensorBlocks.Table) (sc:Scalars P) (u:ParityCode.Input F P)
    (x:Sheet F P) (name:Nat → Nat) (B G:File b) (A:Virtual.Feed.Map)
    (V:Store) (M:Nat → Int) (L U:Nat → Nat) (m K:Nat):Prop where
  head:atReg B.env .hit m
  constants:Const B.env
  state:Virtual.StateOf B V M m (highRows u) (highWidth u) K L U
    (rows (baseAt tab u.n) (physical u.n))
  names:A.name=name
  quote:Quoted sc u x A G (digits u) m (highRows u) (highWidth u) K
    (baseAt tab u.n) (physical u.n) V M L U
  surf:WordAudit.Foreign.Weave.Surface B.main (physical u.n) x A.name
  supply:Supply B.main (physical u.n) x (fetchTag B.main 1) (fetchTag B.main 0)
  accounts:Accounts sc u x (Virtual.vector V L U) (Virtual.prices M L U)
    (digits u) (rows (baseAt tab u.n) (physical u.n)) (fetchTag B.main 1) (fetchTag B.main 0)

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
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}


def Reaction (C:Codec F f) (a:Recipe .rect (2*k) (4*k+1)) (prog:List Code)
    (front:List Code) (ex:FieldCPU.Joined.Exits) (exit alt pc meet rise K:Nat)
    (sc:Scalars P) (u:ParityCode.Input F P) (x y:Sheet F P)
    (control:Ctrl F P) (X:RollCode.Tape F) (p:Nat) (J:File b)
    (name:Nat → Nat) (V:Store) (M:Nat → Int) (L U:Nat → Nat)
    (z m:Nat) (s:Machine b f):Prop:=
  let field:=lower b C (pack control X p)
  let here:=FieldCPU.state C J (pack control X p)
  (x.line.desk.meet=none ∧ x.line.desk.discover=none ∧
    p=closedPc a (probePc a.tab pc)+3 ∧ s=here ∧
    ∃A G,Quiet a.tab sc u x name J G A V M L U m K) ∨
  (∃i j,x.line.desk.meet=none ∧ x.line.desk.discover=some (i,j) ∧
    p=rise ∧ s=here ∧ y=x.next (x.line.rising i j) ∧ Roots J x name X z x.line.desk.discover) ∨
  (∃i j,x.line.desk.meet=some (i,j) ∧ x.line.desk.ancestorAt i=x.line.desk.ancestorAt j ∧
    p=meet ∧ y=x.next (x.line.joining i j) ∧ Names J x X name z i j ∧
    ((s=atPC field J alt ∧ arc x.line i j=.fuse) ∨
      ∃p',s=atPC field J p' ∧ Directed x i j name J a front ex exit p' prog))

theorem splitEdge
    (plan:ProbePlan recipe prog pc meet rise q)
    (side:Lanes recipe b prog front ex exit alt q)
    (allow:Allow b recipe.tab u W K)
    (pkt:Packet C prog recipe.tab sc u pc K x control H X name S Q V M D₀ top m n)
    (nums:Numbers H.main x top)
    {ok:Ready sc u x} (edge:ok.step=some y)
    (lo:m≤baseAt recipe.tab u.n) (room:Small b (n+visit recipe u x)):
    ∃t j z L U Z J p,Run C (env C u weights) prog (FieldCPU.state C H (pack control X pc)) (.step t) j ∧
      j≤visit recipe u x ∧ n≤z ∧ z≤n+visit recipe u x ∧
      Dock C prog recipe.tab u sc x control Z p J name S Q V M D₀ L U z top m K ∧
      Reaction C recipe prog front ex exit alt pc meet rise K sc u x y control Z p J name V M L U z m t:=by
  obtain ⟨hi,_,hcap⟩:=pkt.bounds pkt.en.en
  have d₀:=Spot.lowered C pkt.start pkt.en.dir.cap pc
  have pos:(lower b C (pack control X pc)).pc.val=pc:=
    idx_eq (pkt.en.dir.cap.down (show pc≤n from pkt.start.moves.1))
  have fits:=pkt.fits
  have len:=plan.bound.trans fits
  have yes:=plan.yes.trans fits
  have no:=plan.no.trans fits
  have lim:=maxCost recipe u x m
  have bill:=visit_upper (x:=x) recipe lo
  have small:Small b (n+mountedMax recipe u x):=room.down (by omega)
  have on:probePc recipe.tab pc≤n:=by rw [←driverLen _ _ meet rise] at len;omega
  have prob:=probe pkt.en pkt.cfg pkt.roles pkt.mark pkt.live hcap allow.max allow.wide allow.size
    lo pkt.root weights d₀ pkt.bf pkt.start hi pkt.atlas pos plan.site on (by omega) (by omega) no small
  cases h : x.line.desk.meet with
  | none=>
    cases j : x.line.desk.discover with
    | none=>
      obtain ⟨B,Z,j₀,z,L,U,A,G,ev,cost,le,sz,bf,keep,_,st,f,head,cn,tab,atlas,eq,quote,surf,sup,acc,res⟩:=
        missed pkt.en pkt.cfg pkt.roles pkt.mark pkt.live hcap allow.max allow.wide allow.size
          lo pkt.root weights d₀ pkt.bf pkt.start hi pkt.atlas pos plan.site len (by omega) no small
          h j plan.miss pkt.routes
      exact ⟨_,_,z,L,U,Z,B,_,ev,cost,le,by omega,pkt.dock nums res le st bf keep atlas f,
        .inl ⟨h,j,rfl,rfl,A,G,head,cn,tab,eq,quote,surf,sup,acc⟩⟩
    | some ij=>
      obtain ⟨r,t⟩:=ij
      have next:x.line.next=some (x.line.rising r t):=by rw [Frontline.next,h];simp [j]
      have yy:y=x.next (x.line.rising r t):=Option.some.inj (edge.symm.trans (ok.stepEdit next))
      obtain ⟨J,Z,c,z,L,U,ev,cost,le,sz,bf,keep,_,st,f,roots,atlas,_,res⟩:=prob
      have a:readyPc x meet rise (closedPc recipe (probePc recipe.tab pc))=rise:=by simp [readyPc,h,j]
      rw [a] at ev st atlas
      rw [show selected x=x.line.desk.discover by unfold selected;rw [h];rfl] at roots
      exact ⟨_,_,z,L,U,Z,J,_,ev,by omega,le,by omega,pkt.dock nums res le st bf keep atlas f,
        .inr (.inl ⟨r,t,h,j,rfl,rfl,yy,roots⟩)⟩
  | some ij=>
    obtain ⟨r,t⟩:=ij
    have eq:x.line.desk.ancestorAt r=x.line.desk.ancestorAt t:=by
      by_contra nh
      have next:x.line.next=none:=by rw [Frontline.next,h];simp [nh]
      exact absurd (edge.symm.trans (ok.stepDone next h)) (by simp)
    have next:x.line.next=some (x.line.joining r t):=by rw [Frontline.next,h];simp [eq]
    have yy:y=x.next (x.line.joining r t):=Option.some.inj (edge.symm.trans (ok.stepEdit next))
    obtain ⟨J,Z,c,z,L,U,ev,cost,le,sz,bf,keep,_,st,f,roots,atlas,disp,res⟩:=prob
    have a:readyPc x meet rise (closedPc recipe (probePc recipe.tab pc))=meet:=by simp [readyPc,h]
    rw [a] at ev st atlas disp
    have site:=plan.hit
    unfold crossCode closeCode at site
    rw [List.append_assoc] at site
    obtain ⟨fork,_⟩:=site.split (n:=4) rfl
    have beg:(lower b C (pack control Z meet)).pc.val=meet:=
      idx_eq (pkt.en.dir.cap.down (show meet≤n by omega))
    obtain ⟨B,c',p₁,rn,fee,tracks,_,pins,act⟩:=
      matched (I:=env C u weights) res disp bf roots h eq (fork.lines (n:=4) rfl
        (pkt.en.dir.cap.down (show meet+4≤n by omega))) side.names side.route beg pkt.cfg.constants.space
    refine ⟨_,_,z,L,U,Z,B,_,ev.append rn,by omega,le,by omega,
      (pkt.dock nums res le st bf keep atlas f).move tracks,.inr (.inr ⟨r,t,h,eq,rfl,yy,pins,?_⟩)⟩
    rcases act with ⟨rfl,ef⟩|d
    · exact .inl ⟨rfl,ef⟩
    exact .inr ⟨p₁,rfl,d⟩

#print axioms splitEdge
end WordAudit.Clock.Agenda.Send
