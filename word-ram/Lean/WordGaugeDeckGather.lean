import WordGaugeDeckControl
import WordGaugeScalarShape
import WordGaugeScalarComplete
import WordGaugeRelocatedLast
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open Reopen.Gauge.Device
open WordRAM.FieldCPU.DonorScan (RawReady Labels)
variable {g₁:Tray F} {ks:List Nat} {X:Ctrl F P}

open WordRAM.FieldCPU (state)
open ParityRectRun (jump)
open WordRAM.FieldCPU.DonorScan (archiveFront stateIndex activeQuery liveOpposite)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more reached)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live Returned)
open PortChart (tape)
open RollKernel (Recipe)
variable {S:FiveStore.Store F} {Y:Ctrl F P} {l halt:Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (InputMap startAt Unchanged)
open WordBootWeightInit (litAt)
open WordBootGate (ownEnv captureAt)
open WordRAM.FieldCPU.Gift (Charged)

structure Sources (h:Mem b) (c:Cursor sc u) : Prop where
  primed: get h .gram 13 0 1=(totalT c+1:Nat)
  names: Found h c
  routes: InputMap h c
  flat: Flat.Index h (after c).book (Flat.axes (after c)) dir (physical u.n+1)

theorem fetchData (z:Charged c H B L₀ R₀ w₀ K) (m:Hints H.main (src c))
    (d:Record.Data H.main (physical u.n) (contactAt c).x)
    {J G:Mem b}
    (lo:Flat.Balanced.Protected B.main G (grand u) (physical u.n+1))
    (hi:Flat.Main.Protected G J) (f:GaugeRelocated.FinalFrame J h) (sm:Small b 66):
    Sources h c:=by
  have e (p:Nat) (a:2≤p) (b':p≤16) (i k:Nat):get h .gram p i k=get B.main .gram p i k:=by
    have s:=sm.down (show p≤66 by omega)
    rw [←lo.rest _ s a,←hi.page _ s (by omega) (by omega) (by omega) (by omega)]
    unfold get;rw [f.keep _ _ _ _ (.inr (by rw [idx_eq s];omega))]
  have names:=found z m
  have p:Found h c:=⟨fun j mj=>(e 15 (by decide) (by decide) _ _).trans (names.anchors _ mj),
    fun j mj=>(e 5 (by decide) (by decide) _ _).trans (names.key _ mj),
    fun j mj=>(e 5 (by decide) (by decide) _ _).trans (names.turn _ mj),
    fun j mj=>(e 5 (by decide) (by decide) _ _).trans (names.copy _ mj),
    fun j mj=>(e 5 (by decide) (by decide) _ _).trans (names.roster _ mj)⟩
  have idx:=z.index
  refine ⟨(e 13 (by decide) (by decide) _ _).trans z.address,p,⟨p.copy,p.key,?_⟩,
    idx.dim,fun i mi=>(e 2 (by decide) (by decide) _ _).trans (idx.lhs _ mi),
    fun i mi=>(e 2 (by decide) (by decide) _ _).trans (idx.rhs _ mi),
    fun i mi=>(e 2 (by decide) (by decide) _ _).trans (idx.tipAt _ mi),
    fun i mi=>(e 3 (by decide) (by decide) _ _).trans (idx.ptr _ mi),
    fun i mi j mj=>(e 4 (by decide) (by decide) _ _).trans (idx.mask _ mi _ mj)⟩
  intro j mj i mi
  unfold Record.Cell
  rw [e 15 (by decide) (by decide),z.history _ (.inr rfl)]
  exact d _ mj _ mi

def sizeE:=Expr.add (.load .gram (lit 13) .zero (.reg .labels)) (.reg .scale)
def halfE:=Expr.add (.quot (.reg .terms) (.add (.reg .labels) (.reg .labels)))
    (.mul (.reg .scale) (.reg .width))
def gather :List Code:=[.lit .labels 1,.capture .width (.reg 16),
  .compute false .terms sizeE, .compute false .old (.add (.reg .width) (.reg .width)),
  .compute false .tj halfE]

structure Counts (ρ:Env b) (c:Cursor sc u) :Prop extends Ingest.Config ρ (span u) (totalC c) (totalT c) where
  grandAt:atReg ρ .width (grand u)
  plane:atReg ρ .seen 22

theorem gatherRun (loc:Site prog b n gather) (s:Sources file.main c)
    (plane:atReg file.env .seen 22) (neg:atReg file.env .scale (-1))
    (g:read σ 16=grand u) (sm:Small b 66) (fit:Small b (totalT c+1)):
    ∃Y,Run codec I prog (atPC σ file n) (.step (atPC σ Y (n+5))) 54 ∧
      Counts Y.env c ∧ Y.main=file.main ∧ Y.aux=file.aux:=by
  have cap (i:Nat)(mi:i<5):Small b (n+i):=loc.cap.down (by change n+i≤n+5;omega)
  have e:=PortController.totalColumns u (WordRelative.Source.cycle c).1.restart.contact.phase.even
  have dims:totalT c=2*(grand u+totalC c):=by
    change span u+2*totalC c=_
    omega
  have sg:=fit.down (show grand u≤totalT c+1 by omega)
  have ss:=fit.down (show span u≤totalT c+1 by omega)
  have st:=fit.down (show totalT c≤totalT c+1 by omega)
  have sk:=fit.down (show totalC c≤totalT c+1 by omega)
  let A:=save file .labels 1
  let E:=save A .width (grand u)
  let F':=save E .terms (totalT c)
  let J:=save F' .old (span u)
  let Y:=save J .tj (totalC c)
  have a:=litAt (C:=codec) (I:=I) (σ:=σ) (H:=file) (dst:=.labels)
    (cap 0 (by decide)) (loc.line 0 (by decide)) (z:=1) (sm.down (by decide))
  have b₁:=captureAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (dst:=.width) (a:=.reg 16)
    (cap 1 (by decide)) (loc.line 1 (by decide))
  change labelAt σ (.reg 16)=_ at g
  rw [g] at b₁
  have cfg:Const E.env:=⟨ownEnv file .labels (sm.down (show (1:Int).natAbs≤66 by decide)),neg,sm⟩
  have pos:atReg E.env .width (grand u):=ownEnv A _ (nat_fits sg)
  have v:=Eval.load (a:=.gram) (h:=E.main) (cfg.literal 13 (by decide)) zero_read (var_read cfg.one)
  change Eval _ _ _ (get file.main .gram 13 0 1) _ at v
  rw [s.primed] at v
  have val:Eval E.main E.env sizeE (totalT c) 32:=by
    have z:=Eval.add v (var_read cfg.neg)
      (by rw [show ((totalT c+1:Nat):Int)+ -1=totalT c by omega];exact nat_fits st)
    rwa [show ((totalT c+1:Nat):Int)+ -1=totalT c by omega] at z
  have b₂:=compute (C:=codec) (I:=I) (σ:=σ) (H:=E) (dst:=.terms)
    (cap 2 (by decide)) (loc.line 2 (by decide)) val (nat_fits st)
  have spanEv:=Flat.Main.added (h:=F'.main) (ρ:=F'.env)
    (var_read (show atReg F'.env .width (grand u) from pos))
    (var_read (show atReg F'.env .width (grand u) from pos)) (show grand u+grand u=span u by omega) ss
  have b₃:=compute (C:=codec) (I:=I) (σ:=σ) (H:=F') (dst:=.old)
    (cap 3 (by decide)) (loc.line 3 (by decide)) spanEv (nat_fits ss)
  have cf:Const J.env:=⟨cfg.one,cfg.neg,sm⟩
  have nr:atReg J.env .terms (totalT c):=ownEnv E .terms (nat_fits st)
  have endEv:=Flat.Main.halved (h:=J.main) cf nr (show atReg J.env .width (grand u) from pos) dims
  have b₄:=compute (C:=codec) (I:=I) (σ:=σ) (H:=J) (dst:=.tj)
    (cap 4 (by decide)) (loc.line 4 (by decide)) endEv (nat_fits sk)
  exact ⟨Y,.more a (.more b₁ (.more b₂ (.more b₃ (.one b₄)))),
    ⟨⟨⟨cfg.one,cfg.neg,sm⟩,ownEnv F' .old (nat_fits ss),ownEnv J .tj (nat_fits sk),nr,fit,rfl⟩,
      pos,plane⟩,rfl,rfl⟩
#print axioms gatherRun
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
