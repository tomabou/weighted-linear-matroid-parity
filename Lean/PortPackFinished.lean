import PortPackReentry
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

open PortChart.Exit.Compact (ledger bud_eq tip_eq)
open PortChart.Exit.Reopen.Gauge.Device (rotate)

open PortDeadlineMerge (key)
open PortRefresh (twin twinRun)
open PortLaunch.Records (ptr)
set_option maxHeartbeats 2400000

open PortChart.Exit.Compact (height_eq)
open PortChart.Exit.Reopen (H)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]


open PortScanArena (Arena)
open Yard (Fenced vault)


open PortChart.Exit.Compact (Renewed)
open PortTwin.Masks (Crossing)
open PortBatchArchive (Banks)
variable {storage : Nat→Nat→List Nat}

structure Finished (sc : Scalars P) (t : Table) (u : Input F P) (q : Bid) (R : Nat)
    (h : Harvest F P) (p : Region) (routes : Nat→List Nat) (storage : Nat→Nat→List Nat)
    (x y : Ctrl F P) : Prop where
  renewed : Renewed sc u h routes storage
  rank : PortSeat.Rank t u p y (desk u h routes).shelf
  space : PortFreshBank.Space t u y
  arena : Arena t u R y
  owner : ∀ k∈(book u h).cs,grand u+k<physical u.n
  finish : p.E=p.B+7*(book u h).cs.length
  inner : y.index 5=FiveBound.width u.n
  marker : y.index (control t u.n+17)=p.A
  logged : Logged h p.A y
  vault : ∀i,Yard.vault u.n R≤i→i<Yard.vault u.n R+16*(physical u.n*physical u.n)→y.index i=x.index i
  numbered : ∃z s,PortShadow.Dual t u q h p routes z s ∧ Numbered t u p z y h routes ∧
    Arena t u R z ∧ z.index (control t u.n+17)=p.A ∧ Logged h p.A z ∧
      (∀i,Yard.vault u.n R≤i→i<Yard.vault u.n R+16*(physical u.n*physical u.n)→z.index i=x.index i)
  banks : Banks t u q (initialLabels u h.board.B') y
  empty : y.result=[]
  growth : x.index (header t+1)+physical u.n*physical u.n≤y.index (header t+1)

theorem preserved (legal : u.Legal) (region : Fenced t u R h.board p)
    (f : Crossing t u p x y)
    (log : x.index (control t u.n+17)=p.A) :
    y.index (control t u.n+17)=p.A ∧
    (∀i,vault u.n R≤i→i<vault u.n R+16*(physical u.n*physical u.n)→y.index i=x.index i) := by
  have begin:=(Reroll.orderBound legal t).2.2
  have eq : 64*u.n=physical u.n:=rfl
  have pos : 0<physical u.n:=Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le legal.1 legal.2.1)
  have low : R≤vault u.n R:=Nat.le_add_right _ _
  have b:=region.low;have k:=region.fixed;have c:=region.spare
  exact ⟨(f.keep _ (by omega) (by omega) (by omega) (by omega)).trans log,
    fun _ l r=>f.keep _ (by omega) (by omega) (by omega) (by omega)⟩

theorem done (legal : u.Legal) (renew : h.Renewal sc u routes storage)
    (region : Fenced t u R h.board p) (ar : Arena t u R x)
    (log : x.index (control t u.n+17)=p.A) (f : Crossing t u p x z)
    (prior : PortShadow.Dual t u q h p routes z s) (labels : Logged h p.A z)
    (n : Numbered t u p z y h routes) :
    Finished sc t u q R h p routes storage x y := by
  have r:=renew.restart
  obtain ⟨ptr,old⟩:=preserved legal region f log
  obtain ⟨rank,space,arena,owner,finish,inner,marker,bank,trace⟩:=
    numbered legal r prior region (f.arena legal r.present.even region ar) n
  have small:=prior.closed.few
  rw [List.length_append] at small
  have growth:=n.growth;have before:=f.base
  exact ⟨renew.compact,rank,space,arena,owner,finish,inner,marker.trans ptr,
    labels.move (by omega) trace,fun i l u=>(bank i l u).trans (old _ l u),
    ⟨z,s,prior,n,f.arena legal r.present.even region ar,ptr,labels,old⟩,n.banks legal prior.closed,n.result.trans prior.closed.empty,by omega⟩

theorem preservedDual (legal : u.Legal) (region : Fenced t u R h.board p)
    (m : Closed t u q h p routes x s)
    (layer : PortShadow.Layer (physical u.n) p.S p.D h x)
    (labels : Logged h p.A x) :
    ∃y,Runs sc u (PortShadow.dual t) x y (118*physical u.n+43) ∧
      PortShadow.Dual t u q h p routes y s ∧ Logged h p.A y ∧ Anchor t u p x y := by
  have lo : p.U+2*physical u.n≤control t u.n := by
    rw [region.place.queue];exact (Reroll.orderBound legal t).2.1
  have rr:=region.low;have fixed:=region.shadow
  obtain ⟨y,r,a,e⟩:=PortShadow.dualRun sc legal m layer (by omega) fixed.2
  have floor:=PortRoster.bounds t u
  have l:=Reroll.controlFloor t u.n
  have ord:=region.place.order
  exact ⟨y,r,a,labels.keep (fun _ left _=>e _ (by omega)),⟨Nat.le_of_eq (e _ (by omega)).symm,
    fun _ left _=>e _ (by omega)⟩⟩

theorem Finished.relocate (m : Finished sc t u q R h p routes storage x y) (pc : Nat) :
    Finished sc t u q R h p routes storage x (jump y pc) := by
  obtain ⟨z,s,prior,n,f⟩:=m.numbered
  have r:=m.rank
  have d:=m.space
  have l:=d.toLayout
  have a:=m.arena
  have b:=m.banks
  have y₀:=n.relocate pc
  have space : PortFreshBank.Space t u (jump y pc) :=
    ⟨⟨l.dim,l.pairs,l.small,l.room⟩,d.rank,d.high,d.even,d.legal⟩
  exact ⟨m.renewed,⟨space.toLayout,r.size,y₀.ctrl,r.above,r.split,r.last,
    y₀.raw,r.bounded,r.clear⟩,space,⟨a.above,a.safe,a.first,a.last⟩,m.owner,m.finish,m.inner,
    m.marker,m.logged.keep (fun _ _ _=>rfl),m.vault,⟨z,s,prior,y₀,f⟩,
    ⟨b.tracked.move (fun _ _=>rfl) (fun _ _=>rfl),b.manifest.move (fun _ _ _=>rfl),b.room⟩,
    m.empty,m.growth⟩

#print axioms Finished.relocate
#print axioms preserved
#print axioms done
#print axioms preservedDual
end PortGauge.Trim.Pack
