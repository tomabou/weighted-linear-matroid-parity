import WordFieldDonorVisitReady
import WordFieldDonorDeckFrame
import WordFieldDonorSweepFold
import WordGaugeDeckControl

/-! Concrete local operations of the descending contact sweep. Each
iteration uses the same Alumni.image and returns to its same head. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (query slotsBound)
open PortChart.Exit.Reopen.Gauge (tour)
open PortChart.Exit.Reopen.Gauge.Heritage (selector)
open PortClip (Live Returned)
open RollKernel (Recipe)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open WordRelative.Source (contactAt after Reach cycle)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more count size reached Delta)
open WordRAM.Native.Low32.Flat (baseBook fromCut fromAxis axes)
open WordRAM.Native.Low32 (Const)
open WordBootAuxCPU (atPC)

set_option maxRecDepth 9200
set_option maxHeartbeats 360000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f j n l M p m halt : Nat}
  {x : Ctrl F P} {S : FiveStore.Store F} {r : Nat→Nat} {xs : List Nat}

structure DriveBounds {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (head : List Code) (halt n : Nat) : Prop where
  longer : head.length+79≤n
  card : candidate a.tab (archiveFront (Alumni.prelude head halt) head.length) (failAt (Alumni.prelude head halt))≤n
  body : (deck (archiveFront (Alumni.prelude head halt) head.length) (failAt (Alumni.prelude head halt))).length≤n
  enter : pivotStart a.tab (archiveFront (Alumni.prelude head halt) head.length) (failAt (Alumni.prelude head halt))+2≤n
  absent : failAt (Alumni.prelude head halt)≤n
  record : Alumni.returnPC a head halt≤n

def newRoom {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (u : Input F P) :=
  physical u.n*itemFee a.tab u.n+
    PortGauge.amount a u.n 0+PortGauge.amount a u.n 1+3

theorem hitAtHead (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (head back : List Code)
    (pre : Start (Alumni.image a head back halt) u (jump x head.length) n)
    (bounds : DriveBounds a head halt n)
    (boot : Alumni.Boot H.env c p M) (source : Alumni.Supply H.main c)
    (atCut : atReg H.env .ti (j+1:Nat)) (current : Chain H.main (physical u.n) c xs (j+1))
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (fresh : fromCut c j∈(contactAt c).x.harvest.board.new)
    (live : Live a.tab u S x) (stored : Alumni.Stowed a.tab x c p M)
    (model : agrees (more c xs).tray.M (FiveStore.eval S) (more c xs).tray.rows (more c xs).tray.cols)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) (rankSize : m=size c+count c)
    (price : ∀ i k,k<(after c).book.cs.length→(after c).book.sets k i=true→
      (r i=r ((axes (after c)).length+k) ↔ (activeQuery c k).target=(activeQuery c k).score (fromAxis c i)))
    (nfit : Small b n) (room : Small b (n+Alumni.loaderFee c M j+newRoom a u)) :
    ∃y Y S' jj steps,Run C ⟨image b C u,weights⟩ (Alumni.image a head back halt)
      (state C H (jump x head.length)) (.step (state C Y (jump y head.length))) steps ∧
      steps≤Alumni.loaderFee c M j+
        (11+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n jj+3+
          (5+600*physical u.n))+1 ∧
      Start (Alumni.image a head back halt) u (jump y head.length) (n+Alumni.loaderFee c M j+newRoom a u) ∧
      Alumni.Boot Y.env c p M ∧ Alumni.Supply Y.main c ∧ atReg Y.env .ti j ∧
      Chain Y.main (physical u.n) c (xs++[fromCut c j]) j ∧
      Alumni.Stowed a.tab y c p M ∧ Live a.tab u S' y ∧
      agrees (more c (xs++[fromCut c j])).tray.M (FiveStore.eval S')
        (more c (xs++[fromCut c j])).tray.rows (more c (xs++[fromCut c j])).tray.cols ∧
      WordRAM.GaugeRelocated.Ranks Y.main m r ∧ KeepArchive H Y ∧
      jj*width u.n+FiveStore.width S'≤FiveStore.width S+1 := by
  let front:=Alumni.prelude head halt
  let pr:=Alumni.image a head back halt
  let entry:=(archiveFront front head.length).length
  let ret:=Alumni.returnPC a head halt
  let I : InputROM b f := ⟨image b C u,weights⟩
  have rect := (cycle c).1.restart
  obtain ⟨y,Y,t,step,loaderFee,ready,main,aux,b0,cut,s0,cells,raw,labels,key,tip,names,dense,axEq,_,_,_,_⟩ :=
    Alumni.loadCtrl (codec:=C) (I:=I) (halt:=halt) a head back boot source atCut current legal re fresh live stored pre bounds.longer nfit
  let h := (contactAt c).x.harvest
  have v : PortChart.Exit.Vault sc u (more c xs).tray (baseBook c) :=
    by
      unfold more
      rw [PortChart.Exit.Reopen.Gauge.Heritage.trayRead]
      exact (tour rect.contact.vault (selector h) xs).vault
  have len : (liveOpposite c xs j).length≤physical u.n := slotsBound v names
  have c' : Chain Y.main (physical u.n) c xs (j+1) := main.symm ▸ current
  have rn : WordRAM.GaugeRelocated.Ranks Y.main m r := main.symm ▸ rank
  have ct : j<count c := current.limit
  have eq := Alumni.dimensions c
  have kx : j<(after c).book.cs.length := by
    rw [show (after c).book.cs.length=count c from List.length_map _]
    exact ct
  have masked (i : Nat) (i0 : i∈liveOpposite c xs j) (on : (activeQuery c j).mask i=true) :
      r (Alumni.compact c i)=r (size c+j) ↔ (activeQuery c j).target=(activeQuery c j).score i := by
    have mk : (after c).book.sets j (Alumni.compact c i)=true := by
      change (baseBook c).sets (fromCut c j) (fromAxis c (Alumni.compact c i))=true
      rw [axEq i i0]
      exact on
    simpa only [eq,axEq i i0] using price (Alumni.compact c i) j kx mk
  have wroom (j' : Nat) (v:j'≤1) :
      Small b (n+t+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n j'+2) := by
    have pay := Nat.mul_le_mul_right (itemFee a.tab u.n) len
    apply room.down
    unfold newRoom
    have which : j'=0 ∨ j'=1 := by omega
    rcases which with rfl|rfl <;> omega
  have grow (q : Nat) (bound:q≤n) : q≤n+t := Nat.le_trans bound (Nat.le_add_right ..)
  have npre : Start (archiveImage a front head.length back) u (jump y entry) (n+t) := ready
  obtain ⟨z,Z,S',jj,q,visitRun,visitFee,matrix,cost,retained,delta,chain0,aux',env,zStart⟩ :=
    visitNewReady (N:=physical u.n) (key:=size c+j) a C Y weights front back c' fresh s0 names model raw labels npre
      (grow _ bounds.card) (grow _ bounds.body) ⟨grow _ bounds.enter,grow _ bounds.absent,grow _ (by
        exact Nat.le_trans (Nat.le_succ _) bounds.record)⟩
      key tip (by omega) (fun i mem=>Nat.lt_of_lt_of_le (dense i mem) (by omega)) rn b0.class_
      b0.toConst b0.terms cut masked axEq (b0.space.down (by decide)) wroom
  have jm : jj≤1 := by
    have hs:=live.small
    have pos : 0<width u.n := FiveBound.width_pos (by have h:=legal.1;have e:=legal.2.1;omega)
    by_contra! bad
    have q:=Nat.mul_le_mul_right (width u.n) (show 2≤jj by omega)
    omega
  have estimate : n+t+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n jj+3≤
      n+Alumni.loaderFee c M j+newRoom a u := by
    have pay := Nat.mul_le_mul_right (itemFee a.tab u.n) len
    unfold newRoom
    have which : jj=0 ∨ jj=1 := by omega
    rcases which with rfl|rfl <;> omega
  have retFit : Small b ret := (room.down (show ret≤n+Alumni.loaderFee c M j+newRoom a u from by
    have e:=bounds.record;change ret≤n at e;omega))
  have again := Alumni.newReturn (codec:=C) (I:=I) (σ:=lower b C z) (file:=Z) a head back retFit
  have sameRun : Run C I pr (state C Y (jump y entry)) (.step (state C Z (jump z ret))) q := visitRun
  have backRun : Run C I pr (state C Z (jump z ret)) (.step (state C Z (jump z head.length))) 1 := by
    rw [stateJump,stateJump];exact .one again
  have b1 := b0.next (fun t i h o k j=>env t o i j)
  have sameStart : Start pr u (jump z ret)
      (n+t+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n jj+3) := zStart
  have newStart : Start pr u (jump z head.length) (n+Alumni.loaderFee c M j+newRoom a u) :=
    ⟨⟨by change head.length≤_;have t:=bounds.longer;omega,fun i=>Nat.le_trans (sameStart.moves.2 i) estimate⟩,
      Nat.le_trans sameStart.prog estimate,Nat.le_trans sameStart.rows estimate,
      Nat.le_trans sameStart.pairs estimate,Nat.le_trans sameStart.columns estimate⟩
  have d0 : Delta H.main Z.main j := main ▸ delta
  have data' := source.relay boot d0
  have counter : atReg Z.env .ti j := by
    unfold atReg at *
    rw [env .ti (by decide) (by decide) (by decide)]
    exact cut
  have geometry : KeepArchive H Z := KeepArchive.fromDelta (aux'.trans aux) d0
  have rank' : WordRAM.GaugeRelocated.Ranks Z.main m r := ⟨rank.small,fun i hi=>
    (geometry.plane 22 i (b0.space.down (by decide)) (by decide) (by decide) 0).trans (rank.read i hi)⟩
  refine ⟨z,Z,S',jj,(t+q)+1,(step.append sameRun).append backRun,by omega,newStart,b1,data',counter,chain0,
    cells.returned retained,retained.buffer,?_,rank',geometry,cost⟩
  rw [moreNext]
  exact matrix

#print axioms hitAtHead
end WordRAM.FieldCPU.DonorScan
