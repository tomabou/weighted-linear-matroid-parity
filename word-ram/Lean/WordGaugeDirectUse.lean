import WordGaugeDirectOpen
import WordGaugeDirectImage
namespace WordRAM.Native.Consult.Track
open ParityRectRun (jump)
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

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

open FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart contactStart meeting)
variable {resume halt alt : Nat} {init extra : List Code} {ex₀ : Exits}
set_option maxRecDepth 9500


open Cross (FrameIn)
open WordRelative.Source (contactAt after account)
open WordSize (maxPrice)
open PortController (grand)
open Linear (RoomFor)
open FieldCPU.Gift.Restore (ceiling allowance)
open FieldCPU.Gift (Charged)
variable {c : PortChart.Exit.RoundState.Rotor.Cursor sc inp} {W : Nat}

open Low32.Chrono.Tint.Alumni (Hints src)
open FieldCPU.DonorScan (stateIndex)
open Low32.Chrono.Tint.Alumni



open FieldCPU.ContactSeed (rebaseCode rebased rebaseFee rebasePocket Pocket HighAt)


open FieldCPU.Gift.Restore (visit regenerateSaved Open)


open WordAudit.Clock.Agenda
open Bias.Pay.Cycle (closeCount)
variable {maxRows dest:Nat} {L U:Nat→Nat}

structure Sent (T:TensorBlocks.Table) (C:Codec F f) (inp:Input F P)
    (sc:Scalars P) (s:Sheet F P) (name:Nat→Nat) (S:FiveStore.Store F)
    (x:Ctrl F P) (X:Tape F) (σ:State b f) (H:File b)
    (n m K:Nat) (prog front:List Code):Prop where
  pos:σ.pc.val=front.length
  openAt:∃Q V M D₀,Open T C inp sc s name S x X σ H n Q V M D₀ m K
  rows:tracks H.main 0 (physical inp.n) (number s.line.desk)
  start:Start prog inp (pack x X front.length) n
  display:Display C x X σ n
  copy:∀i<physical inp.n,get H.main .gram 7 (physical inp.n+1) i=
    (s.book.copied s.line.desk.vacant i:Int)+1
  history:ContactSeed.CopyMap.History H.main s.book (physical inp.n)
  routes:Chrono.Record.Data H.main (physical inp.n) s

theorem sendOpen (weights:Ix b→Word b) (a:Recipe .rect (2*k) (4*k+1))
    (d:Nat) (ex:Exits) (resume halt alt q dest:Nat) (init extra back:List Code)
    (r:Send.Remaining a.tab inp sc s name S X H n top Q V M D₀ m K L U)
    (disp:Display C x X σ n)
    (bf:Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (pins:Roots H s name X n (Send.selected s))
    (hit:Contact s)
    (room:Small b 66)
    (wt:WordSize.Axis.Integers sc inp W) (fit:WordSize.maxPrice inp W≤K)
    (words:RoomFor b 2 1 K (highWidth inp) 1 1) (sm:Small b maxRows)
    (free:m+closeCount s (physical inp.n)≤maxRows)
    (stamp:Small b (slot (directory a.tab inp.n) (physical inp.n)+1))
    (history:ContactSeed.CopyMap.History H.main s.book (physical inp.n))
    (routes:Chrono.Record.Data H.main (physical inp.n) s):
    let head:=zone a ex resume halt alt init extra
    let front:=crossed a.tab head q
    let prog:=sendBinary a d ex resume halt alt q dest init extra back
    σ.pc.val=head.length → prog.length≤n → Start prog inp (pack x X head.length) n →
    ∃B t,Run C (env C inp weights) prog ⟨σ,H⟩ (.step (atPC σ B front.length)) t ∧
      t≤Send.terminalFee inp s maxRows+preFee inp.n ∧
      Sent a.tab C inp sc s name S x X (Ordinary.go σ front.length) B n
        (m+closeCount s (physical inp.n)) K prog front:=by
  intro head front prog pos len st
  have site:=sendSite a d ex resume halt alt q dest init extra back
  have size:front.length=head.length+46:=crossedLen .. 
  have fitPC:head.length+46≤n:=by
    obtain ⟨sf,eq⟩:=site.2.2
    obtain ⟨tail,pf⟩:=prefixVisit a.tab front sf
    rw [←size]
    apply Nat.le_trans _ len
    rw [show prog=front++tail from eq.trans pf,List.length_append]
    exact Nat.le_add_right ..
  obtain ⟨B,t,V',M',Q',D',ev,cost,here,z,rows,st',de,copy,hist,rt⟩:=
    Send.copied (I:=env C inp weights) r disp bf pins hit site.1 pos room fitPC wt fit words sm
      free st stamp history routes
  change Run _ _ prog _ (.step (atPC σ B (head.length+46))) _ at ev
  rw [←size] at ev
  refine ⟨B,t,ev,cost,?_⟩
  have e:head.length+46=front.length:=size.symm
  change (Ordinary.go σ (head.length+46)).pc.val=head.length+46 at here
  rw [e] at here
  refine ⟨here,⟨Q',V',M',D',?_⟩,rows,?_,?_,copy,hist,rt⟩
  all_goals rw [size];assumption

theorem Sent.rebase (r:Sent T C inp sc (contactAt c).x name S x X σ H n m K prog front)
    (weights:Ix b→Word b) (site:∃suffix,prog=sendAt T front++suffix) (le:prog.length≤n)
    (room:Small b 66)
    (space₁:Small b (ceiling T inp front n m+8484*inp.n+154+Flag.charge T c+rebaseFee T inp.n))
    (head₁:Small b (header T+5)) (busy:0<(after c).debt inp)
    (input:WordSize.Axis.Integers sc inp W)
    (room₁:grand inp*(maxPrice inp W+maxPrice inp W)≤K)
    (baseHigh:directory T inp.n+physical inp.n*physical inp.n≤X.ix (header T+1))
    (safe:RoomFor b 3 1 K (highWidth inp) 1 1):
    let fuel:=ceiling T inp front n m
    let R:=sendAt T front
    ∃(B:File b) (Y:Ctrl F P) (i j t:Nat) (L₀:Nat→Nat→Int),
      Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C B (jump Y R.length))) (i+j+t) ∧
      i≤allowance inp m+350000*(grand inp*grand inp*highWidth inp)+Signals.cap c ∧
      j≤Flag.charge T c ∧ t≤rebaseFee T inp.n+11 ∧
      Start prog inp (jump Y R.length) (fuel+8484*inp.n+154+Flag.charge T c+rebaseFee T inp.n) ∧
      PortClip.Live T inp (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      HighAt T inp Y ∧ X.ix (header T+1)+physical inp.n*physical inp.n≤Y.index (header T+1) ∧
      Pocket T c Y B name L₀ (highRows inp) (highWidth inp) K ∧
      Chrono.Index H.main (physical inp.n) (src c).ledger ∧
      ContactSeed.CopyMap.History H.main (src c).ledger (physical inp.n) ∧
      (∀i j,get B.main .gram 7 i j=get H.main .gram 7 i j) ∧
      (∀i<physical inp.n,get B.main .gram 7 (physical inp.n+1) i=
        ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1):=by
  intro fuel R
  obtain ⟨_,_,_,_,z⟩:=r.openAt
  obtain ⟨tail,eq⟩:=site
  have st:=r.start
  rw [eq] at st le
  rw [List.length_append] at le
  obtain ⟨B,Y,i,j,t,L₀,ev,b₁,b₂,b₃,h,live,high,h₁,pack₁,same⟩:=
    directRebased (back:=tail) z weights r.pos r.rows r.routes st (Nat.le_trans (Nat.le_add_right ..) le)
      room space₁ head₁ busy input room₁ baseHigh safe
  rw [eq]
  refine ⟨B,Y,i,j,t,L₀,ev,b₁,b₂,b₃,h,live,high,h₁,pack₁,z.bank.mask,r.history,same,?_⟩
  intro i hi
  exact (same _ _).trans (r.copy _ hi)

theorem Sent.terminal (r:Sent T C inp sc (contactAt c).x name S x X σ H n m K prog front)
    (weights:Ix b→Word b) (site:∃suffix,prog=visit T front suffix) (blank:σ.out=[])
    (sp:Small b (ceiling T inp front n m+14400*(inp.n*inp.n)+35))
    (head:Small b (header T+5)) (done:(after c).debt inp=0):
    ∃o j,Run C (env C inp weights) prog ⟨σ,H⟩ (.finish o) j ∧
      reveal o=(src c).result sc inp ∧ j≤allowance inp m+22400*(inp.n*inp.n)+22 ∧
      inp.right (reveal o):=by
  obtain ⟨_,_,_,_,z⟩:=r.openAt
  obtain ⟨tail,eq⟩:=site
  have st:=r.start
  rw [eq] at st ⊢
  exact Gift.Restore.terminal z r.pos blank st sp head weights done

#print axioms sendOpen
#print axioms Sent.rebase
#print axioms Sent.terminal
end WordRAM.Native.Consult.Track
