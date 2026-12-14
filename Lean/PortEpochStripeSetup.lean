import PortEpochStripeAssemble

namespace PortStrips.Restart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank)
open PeelArray (Block)
open PortGauge.Form (Raw)
open PortChart.Replay (many manyRun hop Untouched)
open PortController (span)
open PortEpoch.Physical.Reader (shift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k r N n A B T R g q p X Y V d : Nat} {xs ys zs : List Nat} {a : Desk F P}


open PortGauge.Trim (Region)
open PortGauge.Trim.Yard (Fenced)
open PortGauge.Trim.Pack (Head anchorsRun measureRun)
open PortGauge.Reroll (control controlFloor)
open PortChart.Exit (Harvest)
open PortSeat (Restocked compact)
open FiveBound (width)
variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
  {h : Harvest F P} {d₀ : PortPivot.Bid} {p₀ : Region}

theorem controlRead (legal : u.Legal) (wide : 128≤header t)
    (region : Fenced t u R h.board p₀)
    (e : Restocked sc t u d₀ R h p₀ routes storage z x) :
    PortGauge.Trim.Words x (control t u.n) p₀ := by
  obtain ⟨y,v,f⟩:=e.journey
  have k:=v.view legal region wide
  have g:=controlFloor t u.n
  have q:=region.low
  exact PortGauge.Trim.held k.ctrl (fun i l m=>
    f.low e.current.bank.space i (by omega) (by omega))

def offset := block [.mov 37 36,.mov 38 36] ;;ₚ hop 37 1 280 ;;ₚ hop 38 1 32

theorem offsetRun (sc : Scalars P) (u : Input F P) (origin : x.index 36=R)
    (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u offset x y (318*physical u.n+6) ∧
      Untouched x y 11 38 ∧ y.index 37=bank u.n R ∧ y.index 38=base u.n R ∧
      ∀i,i≠11→i≠37→i≠38→y.index i=x.index i := by
  let x₀:=setI (setI x 37 (x.index 36)) 38 (x.index 36)
  have o : Runs sc u (block [.mov 37 36,.mov 38 36]) x x₀ 2:=straight sc u x _
  have size:x₀.index 1=physical u.n:=dim
  obtain ⟨v,r,v₁,f₁,e₁,d₁,k₁⟩:=shift sc u x₀ 37 1 280 (by decide) (by decide) (by decide)
  obtain ⟨y,s,v₂,f₂,e₂,d₂,k₂⟩:=shift sc u v 38 1 32 (by decide) (by decide) (by decide)
  have size':=(k₁ 1 (by decide) (by decide)).trans size
  have keep:∀i,i≠11→i≠37→i≠38→y.index i=x.index i:=by
    intro i n l h
    rw [k₂ _ h n,k₁ _ l n]
    unfold x₀;rw [set_ne _ _ h,set_ne _ _ l]
  refine ⟨_,(o.seq (r.seq s)).mono (by omega),
    ⟨fun _ a=>keep _ (by omega) (by omega) (by omega),f₂.trans f₁,v₂.trans v₁,e₂.trans e₁⟩,
    ?_,?_,keep⟩
  · rw [k₂ _ (by decide) (by decide),d₁,size,bank]
    unfold x₀;rw [set_ne _ _ (by decide),set_eq,origin,Nat.mul_comm]
  rw [d₂,k₁ _ (by decide) (by decide),size',base]
  unfold x₀;rw [set_eq,origin,Nat.mul_comm]

theorem openRun (sc : Scalars P) (legal : u.Legal) (wide : 128≤header t)
    (region : Fenced t u R h.board p₀)
    (e : Restocked sc t u d₀ R h p₀ routes storage z x) :
    ∃y,Runs sc u (openAt t) x y (556*physical u.n+95) ∧
      Untouched x y 10 38 ∧ Source t u R (compact u h routes).desk p₀.X p₀.Y p₀.V y := by
  have b:=e.current.plan
  have pos:=Nat.lt_of_lt_of_le b.space.legal.1 b.space.legal.2
  have ord:=b.space.legal.2
  have small:span u≤physical u.n:=by unfold span physical;omega
  have lo:=controlFloor t u.n
  have min' := archiveMin t pos
  have floor:=(PortSeat.yards region wide pos).low
  obtain ⟨x₀,r₀,f₀,q₀,_⟩:=PortRole.recoverRun sc b.space
  have ctrl : PortGauge.Trim.Words x₀ (control t u.n) p₀:=
    PortGauge.Trim.held (controlRead legal wide region e) (fun i l _=>f₀.same _ (by omega))
  obtain ⟨x₁,r₁,f₁,g₁⟩:=anchorsRun sc ctrl ((f₀.same 1 (by decide)).trans b.size)
    (by rw [region.place.mask,region.place.queue])
  have j : Untouched x x₁ 10 36 :=
    ⟨fun i p=>(f₁.same i (by omega)).trans (f₀.same i p),
      f₁.field.trans f₀.field,f₁.val.trans f₀.val,f₁.res.trans f₀.res⟩
  obtain ⟨x₂,r₂,f₂,g₂⟩:=measureRun (t:=t) sc g₁
    ((j.same _ (by omega)).trans e.banks.manifest.pairs)
    ((j.same _ (by omega)).trans e.banks.manifest.rank) b.space.even pos small
  have origin:=(f₂.same 36 (by decide)).trans ((f₁.same 36 (by decide)).trans (q₀.trans b.arena.first))
  obtain ⟨y,r₃,f₃,e₁,e₂,keep⟩:=offsetRun sc u origin g₂.size
  have a:Untouched x y 10 38:=by
    refine ⟨fun i p=>(f₃.same i (by omega)).trans ((f₂.same i (by omega)).trans
      (j.same _ (by omega))),f₃.field.trans (f₂.field.trans j.field),
      f₃.val.trans (f₂.val.trans j.val),f₃.res.trans (f₂.res.trans j.res)⟩
  have low : output u.n R≤p₀.X:=by
    have := region.stripes; have :=region.place.maps; have :=region.place.middle
    have :=region.place.last; have :=region.place.axes; omega
  obtain ⟨_,v,_⟩:=e.journey
  obtain ⟨_,fin,_⟩:=v.trace
  have bound:=fin.rank
  refine ⟨_,(r₀.seq (r₁.seq (r₂.seq r₃))).mono (by unfold PortScanMeta.fee;omega),a,
    ⟨⟨pos,floor,(a.same 1 (by decide)).trans b.size,
      (keep _ (by decide) (by decide) (by decide)).trans g₂.real,
      (keep _ (by decide) (by decide) (by decide)).trans (g₂.origin.trans region.place.queue),
      e₁,e₂⟩,low,(keep _ (by decide) (by decide) (by decide)).trans g₂.left,
      (keep _ (by decide) (by decide) (by decide)).trans g₂.split,
      (keep _ (by decide) (by decide) (by decide)).trans g₂.endAt,bound.split,bound.last,
      rawCopy e.raw (fun i l=>a.same _ (by unfold output at low;omega)),b.bound,bound.small⟩⟩
#print axioms openRun
end PortStrips.Restart

