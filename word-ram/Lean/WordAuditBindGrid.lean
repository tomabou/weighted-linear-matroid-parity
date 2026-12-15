import WordAuditBindCarousel
import WordClockCarouselGap
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)
theorem holdGrid (t:GridFrame h D N β τ)
    (guard:Carousel.Guard τ σ D N) (wide:40<h) (start:h≤D):GridFrame h D N β σ:=by
  refine ⟨?_,guard.data.trans t.data,guard.out.trans t.out⟩
  intro i sm ok
  refine (guard.reg _ sm ?_).trans (t.keep _ sm ok)
  unfold Kept protectedAt at ok
  refine ⟨by unfold Carousel.Desk.stable;omega,by omega,?_⟩
  intro k l
  omega

def gridBill (x:Sheet F P) (t₀ w g N:Nat):=Carousel.credit x t₀ w g N 4+Carousel.tax x t₀ w N
def done (pc h:Nat):=Carousel.nextPc pc h 4+(Carousel.sheet (Carousel.nextPc pc h 4) h).length

theorem fillGrid
    (side:At (Carousel.nextPc pc h 4) (Carousel.sheet (Carousel.nextPc pc h 4) h) prog)
    (edge:Small b (done pc h))
    (loc:At pc (Carousel.tape pc h 4) prog) (pos:β.pc.val=pc)
    (ready:ReadyClock sc u₀ x)
    (a:Prepared δ α h D N)
    (b₀:Given α H D N x.line A.name)
    (p:Result α β D N s₀ x.line A.name)
    (wide:40<h) (low:h+5≤D) (dlo:3*N≤D)
    (hdr:OnHeader δ X D N) (d:Pane.Directory b limit D N X x.line A.name)
    (sz:(task x).xs.length≤6*grand u₀)
    (atlas:Atlas δ D N (grand u₀)) (ar:Archive δ h D N (grand u₀))
    (cap:Small b (D+103*N))
    (old:Large.receipt sc u₀ x δ mapping (num₀) (vv) (mm))
    (book:Quoted sc u₀ x A H₀ mapping m t₀ w K s₀ N V M L₀ R₀)
    (state:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₀))
    (still:Deck.Still H U)
    (base:Arena.Low β n) (lit:Address.static (erase prog)≤n)
    (sm:Small b (Carousel.nextPc pc h 4))

    (mass:Small b (n+gridBill x t₀ w (grand u₀) N)):
    ∃σ Y j,Run C I prog ⟨β,U⟩ (.step ⟨σ,Y⟩) j ∧ j≤gridBill x t₀ w (grand u₀) N ∧
      σ.pc.val=done pc h ∧ Grid σ x A.name D N s₀ ∧ Vacant σ x A.name D N ∧
      Scratch.Washed U Y ∧ Large.receipt sc u₀ x σ mapping (num₀) (vv) (mm) ∧
      Virtual.StateOf Y V M m t₀ w K L₀ R₀ (num₀) ∧ Pre h D N α β δ σ ∧
      index σ 2=0 ∧ index σ (h+5)+N=D ∧ index σ 1=N ∧ Arena.Low σ (n+j):=by
  obtain ⟨τ,Z,j,path,cost,pc₁,t,z,key,slots,same,t₀'⟩:=carousel (C:=C) (I:=I)
    loc pos ready a b₀ p wide low dlo hdr d sz atlas ar cap old book state still base lit sm
    (mass.down (by unfold gridBill;omega))
  obtain ⟨σ,Y,k,last,fee,pc₂,grid,guard,washed⟩:=Carousel.grid t ready book same key slots side pc₁
    (Arena.bound base lit path) (Nat.le_trans lit (Nat.le_add_right _ j)) edge
    (mass.down (by unfold gridBill;omega))
  have preserved:=holdGrid t₀' guard wide (by omega)
  have exact₀:=fromGrid wide (by omega) b₀.extent a.saved a.protect a.data a.out p preserved
  have wide₀:=atlas.okay
  have thin:=atlas.small
  refine ⟨σ,Y,_,path.append last,Nat.add_le_add cost fee,pc₂,grid,?_,z.trans washed,?_,
    washed.stateOf same (cap.down (by omega)),exact₀,?_,?_,?_,Arena.bound base lit (path.append last)⟩
  · intro i l inactive
    exact (preserved.keep _ (cap.down (by unfold Pane.address;omega))
      (by unfold Kept Pane.address;omega)).trans ((p.absent _ l inactive).2.trans
      (b₀.absent _ l inactive))
  · refine key.keep (cap.down (by omega)) ?_
    intro i small l u
    exact guard.reg _ small ⟨.inr (by omega),by omega,fun _ _=>by omega⟩
  · have l:=cap.down (show 2≤D+103*N by omega)
    rw [guard.reg _ l ⟨.inl (by decide),by omega,fun _ _=>by omega⟩,
      t.frame _ l (by unfold Carousel.farOut Carousel.reserve;omega),
      p.same _ l (by unfold Deck.Clear Deck.away;omega),a.zero]
  · rw [exact₀.frame _ (cap.down (by omega)) (by unfold protectedAt;omega)]
    exact ar.base
  rw [exact₀.frame _ (cap.down (by omega)) (.inl (by decide))]
  exact ar.num

#print axioms fillGrid
end WordAudit.Clock.Bind
