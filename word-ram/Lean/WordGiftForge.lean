import WordGiftStep
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (Weak Light)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

variable {pc₁ pc₂ : Nat}

abbrev entryKey (s:Sheet F P) (i j r : Nat):=spec (plan s.line i j r)
abbrev aim (s:Sheet F P) (i j : Nat):=s.line.desk.s.tipKey (cell s.line i j)
abbrev body (s:Sheet F P) (i j r : Nat) (name:Nat→Nat) (top:Nat):=
  (entryKey s i j r).op s.line (s.line.joining i j) (next s i j name top)
def chargeAt (a : Recipe .rect (2*k) (4*k+1)) (m lost t : Nat) :=
  maskCharge m+prep a m+rankBill a m t+4+sweepRate a m (physical m) lost 0

theorem invoice (a : Recipe .rect (2*k) (4*k+1)) (m lost i j : Nat):
   maskCharge m+prep a m+rankBill a m i+4+sweepRate a m (physical m) lost j=
    chargeAt a m lost (i+j):=by
  unfold chargeAt sweepRate tariffs rankBill
  rw [Nat.add_mul i j,Nat.zero_mul];omega


theorem fromRig (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled a.tab sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (v : Double.Valid (physical inp.n) (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest H.main (physical inp.n) (event s.line i j r))
    (mk : Marker.Stored H.main s.line) (con : Const H.env)
    (data : ∀y∈axes s, Decode.Data H.main s.line name y)
    (model : Model s.line name top S) (st : Start prog inp (pack x X pc) n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (dir : Directory b n D (physical inp.n) X (s.line.joining i j) (next s i j name top))
    (rig : Rig X a.tab (physical inp.n) D top (aim s i j) (next s i j name top) (entryKey s i j r))
    (hd : X.ix 22=name (entryKey s i j r).row) (hr : X.ix 23=name (entryKey s i j r).col)
    (put : Site prog (WordField.Painter.cmd (Job.attach (revAt s.line r)).mode) pc pc₁)
    (site : Site prog (WordField.Gate.blockCmd a.tab (entryKey s i j r).rev (entryKey s i j r).border) pc₁ pc₂)
    (rank : Site prog (edit a (body s i j r name top)) pc₂ resume)
    (loc : Dispatch a b prog resume p q ret)
    (low : resume+6≤n) (hp : p+5≤n) (hq : q+5≤n) (hr₀ : ret≤n)
    (h₁ : pc₁≤n) (h₂ : pc₂≤n)
    (room : ∀z,z*width inp.n≤FiveStore.width S+1+2*(marks (physical inp.n) s.line i j).length →
      Small b (n+chargeAt a inp.n (marks (physical inp.n) s.line i j).length z)) :
    ∃Z B U t cost, Run C (env C inp weights) prog (state C H (pack x X pc))
        (.step (state C B (pack x Z ret))) cost ∧
      cost≤chargeAt a inp.n (marks (physical inp.n) s.line i j).length t ∧
      t*width inp.n+FiveStore.width U+reward D₁≤FiveStore.width S+1+reward E₅ ∧
      Visit H B (physical inp.n) (physical inp.n) ∧
      Start prog inp (pack x Z ret) (n+cost) ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧
      Model (s.line.joining i j) (next s i j name top) (top+2) U ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀u,D+11*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u:=by
  have small:=(WordOrbit.Packed.high en.legal en.reached).2
  obtain ⟨action,loss⟩:=detachments ch small
  have sp:=en.reached.authorized.1.state.mounted.st.armed.ready.live.sparse
  obtain ⟨U,r₀,mdl⟩:=WordField.Gate.execute model sp ch.agree action (width inp.n)
  obtain ⟨_,t,path,bill₀⟩:=r₀.width buf.small
  obtain ⟨T,i₁,i₂,tick₀,path',rfl⟩:=splitRun path
  have space:=room (i₁+i₂) (by omega)
  rw [←invoice] at space
  have quo:=Flow.bill a inp.n i₁ (entryKey s i j r) s.line (s.line.joining i j) (next s i j name top)
  obtain ⟨Y,k,r₁,h₁',u₁,v₁,up,kept⟩:=Portal.Track.commit sc C H weights put site rank
    sp model ch.agree ch.safe ch.fit dir rig buf ch.space hd hr st h₁ h₂ tick₀ (by omega)
    (by rw [quo];exact space.down (by omega))
  rw [quo] at h₁'
  obtain ⟨Z,B,k',r₂,h₂',vi,st',buf',fr⟩:=retire sc C weights en v d mk con data model.toIndexed
    (by have:=ch.space;omega) v₁ u₁ path' loc (by omega) (by omega) (by omega) (by omega)
    (space.down (by omega))
  refine ⟨Z,B,U,i₁+i₂,_,r₁.append r₂,?_,by omega,vi,Track.startAt st' (by omega) (by omega),
    buf',mdl,up.trans fr.base,fun u lu hu=>(fr.free u (by omega) (hu.trans_le up)).trans (kept _ lu hu)⟩
  rw [←invoice];omega

#print axioms fromRig

end Fuse
end Flow
end WordRAM.Native.Consult.Track

