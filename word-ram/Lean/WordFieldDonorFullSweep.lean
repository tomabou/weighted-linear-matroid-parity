import WordFieldDonorDriveBounds
import WordFieldDonorRetained
import WordFieldDonorSweepBudget

/-! Execute the actual descending contact sweep. This file discharges
the local visit obligations, including the old and exit branches, for
the single Alumni image. Its inputs are the ready field rack and the
already prepared price/donor tables; their producers are separate. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (required tariff)
open PortClip (Live)
open RollKernel (Recipe)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open WordRelative.Source (contactAt after Reach)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more count size)
open WordRAM.Native.Low32.Flat (fromCut fromAxis axes)
open WordBootAuxCPU (atPC)

set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f l M p m halt : Nat}

def visitBudget {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (c : Cursor sc u) (M : Nat) :=
  Alumni.loaderFee c M (count c)+newRoom a u

def visited {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (c : Cursor sc u) (M n j : Nat) :=
  n+(count c-j)*visitBudget a c M

theorem visitStepBound {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (c : Cursor sc u)
    (M n j : Nat) (hj : j<count c) :
    visited a c M n (j+1)+Alumni.loaderFee c M j+newRoom a u≤visited a c M n j := by
  have q : count c-j=count c-(j+1)+1 := by omega
  have e : Alumni.loaderFee c M j≤Alumni.loaderFee c M (count c) := by
    unfold Alumni.loaderFee Alumni.charge
    omega
  unfold visited visitBudget
  rw [q,Nat.add_mul,Nat.one_mul]
  omega

theorem raiseStart {q : List Code} {x : Ctrl F P} {n m : Nat} (s : Start q u x n) (h : n≤m) :
    Start q u x m :=
  ⟨⟨Nat.le_trans s.moves.1 h,fun i=>Nat.le_trans (s.moves.2 i) h⟩,
    Nat.le_trans s.prog h,Nat.le_trans s.rows h,Nat.le_trans s.pairs h,Nat.le_trans s.columns h⟩

theorem DriveBounds.raise {l n m : Nat} {a : Recipe .rect (2*l) (4*l+1)} {head : List Code}
    {halt : Nat} (x : DriveBounds a head halt n) (h : n≤m) :
    DriveBounds a head halt m :=
  ⟨Nat.le_trans x.longer h,Nat.le_trans x.card h,Nat.le_trans x.body h,Nat.le_trans x.enter h,
    Nat.le_trans x.absent h,Nat.le_trans x.record h⟩

structure LoopData {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (c : Cursor sc u) (weights : Ix b→Word b) (head back : List Code) (halt p M n m : Nat)
    (r : Nat→Nat) (xs : List Nat) (j : Nat) (S : FiveStore.Store F) (Y : Machine b f) : Prop where
  state : ∃ x,Y=state C Y.file (jump x head.length) ∧
    Live a.tab u S x ∧ Alumni.Stowed a.tab x c p M ∧
    agrees (more c xs).tray.M (FiveStore.eval S) (more c xs).tray.rows (more c xs).tray.cols ∧
    Start (Alumni.image a head back halt) u (jump x head.length) (visited a c M n j)
  stock : Alumni.Supply Y.file.main c
  boot : Alumni.Boot Y.file.env c p M
  cursor : atReg Y.file.env .ti j
  rank : WordRAM.GaugeRelocated.Ranks Y.file.main m r

def Finished {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (c : Cursor sc u) (halt p M : Nat) (xs : List Nat) (S : FiveStore.Store F)
    (Y : Machine b f) : Prop :=
  ∃ x,Y=state C Y.file (jump x halt) ∧ Live a.tab u S x ∧ Alumni.Stowed a.tab x c p M ∧
    agrees (more c xs).tray.M (FiveStore.eval S) (more c xs).tray.rows (more c xs).tray.cols ∧
    atReg Y.file.env .ti 0

variable {r : Nat→Nat}

theorem actualVisits (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (weights : Ix b→Word b)
    (head back : List Code) (n coefficient exponent : Nat)
    (bounds : DriveBounds a head halt n) (large : Small b (visited a c M n 0))
    (good : u.Legal) (reachable : Reach a.tab sc u (contactAt c).x) (coef : required a≤coefficient)
    (rankSize : m=size c+count c)
    (price : ∀ i k,k<(after c).book.cs.length→(after c).book.sets k i=true→
      (r i=r ((axes (after c)).length+k) ↔ (activeQuery c k).target=(activeQuery c k).score (fromAxis c i))) :
    Visits C ⟨image b C u,weights⟩ (Alumni.image a head back halt) c (physical u.n) u.n
      (LoopData a C c weights head back halt p M n m r)
      (Finished a C c halt p M)
      (sweepCharge a u.n coefficient exponent (Alumni.loaderFee c M (count c)+1)) 6 := by
  have dim : 0<u.n := Nat.lt_of_lt_of_le good.1 good.2.1
  have startLe (j : Nat) : n≤visited a c M n j := Nat.le_add_right ..
  have word (j : Nat) : Small b (visited a c M n j) := large.down (by
    unfold visited
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.zero_le j) _)) n)
  constructor
  · intro xs k S Y chain data
    obtain ⟨x,eq,live,deck,model,start⟩:=data.state
    let H:=Y.file
    have hi:=bounds.raise (startLe (k+1))
    have fit:=word (k+1)
    have order := visitStepBound a c M n k chain.limit
    by_cases fresh:fromCut c k∈(contactAt c).x.harvest.board.new
    · obtain ⟨y,Z,T,j,steps,run,bill,ready,b0,stock,ti,arch,stow,l0,mat,rank,keep,credit⟩ :=
        hitAtHead (halt:=halt) a C H weights head back start hi data.boot data.stock data.cursor chain
          good reachable fresh live deck model data.rank rankSize price fit (word k |>.down order)
      have slots : (liveOpposite c xs k).length≤physical u.n := by
        let q:=WordRAM.Native.Low32.Chrono.Tint.Archive.reached chain.orderNow
        obtain ⟨done,_,atTray⟩:=q
        have w:=((WordRelative.Source.cycle c).1.restart.contact.vault)
        have va:= (PortChart.Exit.Reopen.Gauge.tour w
          (PortChart.Exit.Reopen.Gauge.Heritage.selector (contactAt c).x.harvest) done).vault
        have v : PortChart.Exit.Vault sc u (more c xs).tray (WordRAM.Native.Low32.Flat.baseBook c) := atTray ▸ va
        exact PortChart.Exit.Reopen.Gauge.Device.slotsBound v (fun i hi=>(
          Alumni.aliasing (WordRAM.Native.Low32.Chrono.Tint.Archive.reached chain.orderNow) good reachable hi).1)
      have pay := touchBill (j:=j) a dim coef exponent (liveOpposite c xs k).length slots
      have rounded : Alumni.loaderFee c M k≤Alumni.loaderFee c M (count c) := by
        unfold Alumni.loaderFee Alumni.charge
        have q:=chain.limit
        omega
      refine ⟨state C Z (jump y head.length),T,(liveOpposite c xs k).length,j,steps,?_,arch,
        ⟨⟨y,rfl,l0,stow,mat,raiseStart ready order⟩,stock,b0,ti,rank⟩,keep,credit,slots,?_⟩
      · rw [eq]; exact run
      unfold sweepCharge
      omega
    obtain ⟨Z,q,run,bill,b0,stock,ti,new,rank,keep⟩ :=
      retainedHead (halt:=halt) a C H weights head back start hi.longer fit data.boot data.stock
        data.cursor chain good reachable fresh data.rank
    have matrix : agrees (more c (xs++[fromCut c k])).tray.M (FiveStore.eval S)
        (more c (xs++[fromCut c k])).tray.rows (more c (xs++[fromCut c k])).tray.cols := by
      rw [moreOld (oldFinder fresh)]
      exact model
    have order' : visited a c M n (k+1)≤visited a c M n k := Nat.le_trans (by omega) order
    refine ⟨state C Z (jump x head.length),S,physical u.n,0,q,?_,new,
      ⟨⟨x,rfl,live,deck,matrix,raiseStart start order'⟩,stock,b0,ti,rank⟩,keep,by simp,rfl.le,?_⟩
    · rw [eq];exact run
    unfold sweepCharge extraTouch Alumni.loaderFee
    omega
  · intro xs S Y chain data
    obtain ⟨x,eq,live,deck,model,start⟩:=data.state
    have fit : Small b (head.length+75) := large.down (by have v:=bounds.longer;have e:=startLe 0;omega)
    have leave := Alumni.leave (codec:=C) (I:=⟨image b C u,weights⟩) (halt:=halt) (σ:=lower b C x)
      a head back fit data.cursor
    refine ⟨state C Y.file (jump x halt),6,?_,chain,⟨x,rfl,live,deck,model,data.cursor⟩,KeepArchive.refl _,Nat.le_refl _⟩
    rw [eq]
    exact leave

#print axioms actualVisits
end WordRAM.FieldCPU.DonorScan
