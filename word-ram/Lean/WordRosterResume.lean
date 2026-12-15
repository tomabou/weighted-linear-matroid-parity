import WordRosterPost
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}

open Carry.Switch.Residual (complete reviveMore)
variable {dir : Nat→Nat}

def resume : List Code:=stage++[.execute false complete,.execute false Carry.refresh]
theorem resumeLength : resume.length=11:=rfl

def tariff (u : Input F P) (k l : Nat) :=
  charge (span u) k+76+
    (Carry.Switch.Residual.fee (span u) k+1+Carry.fee u k l)

structure Done (file out : File b) (c : Cursor sc u) (dir : Nat→Nat) : Prop where
  hit : out.env .hit=file.env .hit
  width : out.env .width=file.env .width
  blocks : out.env .blocks=file.env .blocks
  config : Good out.env u (Source.after c)
  aux : out.aux=file.aux
  digit : out.main .digit=file.main .digit
  prices : InputAt sc (grand u) (Source.after c) out.main Ingest.dir (PortBill.physical u.n+1) 0
  index : Flat.Index out.main (Source.after c).book (axes (Source.after c)) Ingest.dir (PortBill.physical u.n+1)
  view : Carry.Viewer out.main (contactAt c).x.harvest u dir
  pages : ∀p,Small b p→7≤p→∀i j,get out.main .gram p i j=get file.main .gram p i j
  labels : ∀j<(reserve (contactAt c).x.harvest.board).cs.length,
    get out.main .gram 5 (j+1) 5=WordOrbit.Packed.old (contactAt c).x.harvest j
  turns : ∀j<(reserve (contactAt c).x.harvest.board).cs.length,
    get out.main .gram 5 (j+1) 7=Ingest.sw (contactAt c).x.harvest j
  roster : ∀j<(axes (Source.after c)).length,
    get out.main .gram 5 (j+1) 6=Ingest.dir (Flat.atAxis (axes (Source.after c)) j)

theorem run (front tail : List Code) (space : Small b (front.length+10))
    (a : Cold file (contactAt c).x.harvest u) (src : SourceAt file.main (contactAt c).x.harvest u N)
    (en : Enabled T sc u (contactAt c).x)
    (source : Source.Reach T sc u (Source.after c))
    (ptr : Cash.Dir file.main (axes (contactAt c).x) dir)
    (high : ∀i∈axes (contactAt c).x,(axes (Source.after c)).length<dir i)
    (raw : InputAt sc (grand u) (contactAt c).x file.main dir r 0) :
    ∃g fee,Run C I (front++resume++tail)
      (atPC σ file front.length) (.step (atPC σ g (front.length+11))) fee ∧
      fee≤tariff u (Source.after c).book.cs.length (axes (Source.after c)).length ∧
      Done file g c dir := by
  let pr:=front++resume++tail
  obtain ⟨A,p,rp,lp,z⟩:=startup (C:=C) (I:=I) (σ:=σ) front
    ([Code.execute false complete,.execute false Carry.refresh]++tail)
    (space.down (by omega)) a src
  have entr (j : Nat) (l : j<11):=WordBootCell.embedded front resume tail j l
  have pc₁:=space.down (show front.length+9≤front.length+10 by omega)
  have jump (i : Nat) (m : Small b i) : next (go σ i)=go σ (i+1):=by simp [next,go,idx_eq m]
  have first : Native.fetch pr (go σ (front.length+9))=.execute false complete:=by
    unfold Native.fetch go
    rw [idx_eq pc₁];exact entr 9 (by decide)
  have last : Native.fetch pr (next (go σ (front.length+9)))=.execute false Carry.refresh:=by
    rw [jump _ pc₁];unfold Native.fetch go
    rw [idx_eq space];exact entr 10 (by decide)
  obtain ⟨dr,b₀⟩:=stableSalary a.toConst z.saved ptr raw
  obtain ⟨Y,q,rq,ix,rows,main,view,keep,lq⟩:=
    reviveMore (C:=C) (I:=I) en source z.reuse z.config.1 z.config.2 z.ready.dues dr high b₀ first last
  rw [jump _ pc₁,jump _ space] at rq
  simp only [pr,resume,List.append_assoc] at rp rq ⊢
  refine ⟨{A with main:=Y},_,rp.append rq,?_,z.hit,z.width,z.blocks,z.config,z.aux,
    main.trans (z.saved.other _ (by decide)),rows,ix,view,?_,?_,?_,?_⟩
  · rw [←(dims c).1] at lp;exact Nat.add_le_add lp lq
  · intro n sn hi i j
    rw [keep.pages n sn hi]
    simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)]
      using z.saved.gr n sn i (idx b j).val (idx b j).isLt (.inl (by omega))
  · intro i mi;exact (keep.cells _ 5 (a.space.down (by decide)) (by decide)).trans (z.reuse.labels i mi)
  · intro i mi;exact (keep.cells _ 7 (a.space.down (by decide)) (by decide)).trans (z.reuse.turns i mi)
  intro i mi;exact (keep.cells _ 6 (a.space.down (by decide)) (by decide)).trans (z.reuse.roster i mi)

#print axioms run

end Roster
end Salary
end WordRAM.Native.Low32

