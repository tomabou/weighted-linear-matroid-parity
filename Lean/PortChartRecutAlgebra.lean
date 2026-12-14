import PortChartRecutKeys
import PortCueClaims
import PortClipNormal

/-! Off-axis mask bits need not agree. The create formula is
pointwise equal because each arm coefficient factors through a
supported input row or column. Retirement matches precisely the old
logical donor *set*, although the physical scan visits owner order. -/
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}


open PortChart.Exit.Sweeper (Match)
open PortChart.Exit.Sweeper.Evict (Stable donors Trace)
open PortOwnership (Owned)
open ForestLine.Executable.Desk (Response)
open ParityInsert (alpha create external)
open ParityProjection (turn)
open PortClipVacant (Zero)
open FiveStoreLayout (record)

theorem clippedEq {M:Nat→Nat→F} {U V:Nat→Bool}
    (row:∀i j,M i j≠0→U i=V i) (col:∀i j,M i j≠0→U j=V j) :
    external U M p=external V M p ∧ alpha U M p q=alpha V M p q := by
  constructor <;> funext x
  · by_cases e:M x p=0
    · simp [external,e]
    simp only [external,row _ _ e]
  by_cases e:M p x=0
  · simp only [alpha,e,Field.div_eq_mul_inv];split <;> split <;> grind
  simp only [alpha,col _ _ e]

theorem prepareEq {A:Shelf F} {U V:Nat→Bool}
    (ps:A.Sparse) (eq:∀i∈A.axes,U i=V i) (r g l m:Nat) (h:Bool) :
    create h U U A.M r g l m=create h V V A.M r g l m := by
  have left (x y) (n:A.M x y≠0):=eq _ (List.mem_append.mpr (.inl (ps.2 _ _ n).1))
  have right (x y) (n:A.M x y≠0):=eq _ (List.mem_append.mpr (.inr (ps.2 _ _ n).2))
  cases h
  · simp only [create,Bool.false_eq_true,↓reduceIte,(clippedEq (p:=g) (q:=r) left right).1,
      (clippedEq (p:=r) (q:=g) left right).2]
  have l' (x y) (n:turn A.M x y≠0):U x=V x:=right y x n
  have r' (x y) (n:turn A.M x y≠0):U y=V y:=left y x n
  simp only [create,↓reduceIte,(clippedEq (p:=g) (q:=r) l' r').1,
    (clippedEq (p:=r) (q:=g) l' r').2]

variable (o:Bundle a d ms ds b i j c)
include o

theorem Bundle.shelf (ps:a.shelf.Sparse) :
    a.shelf.applyClip (d.tag c t₀ b₀)=(a.clip c t₀ b₀).shelf := by
  have head:(d.tag c t₀ b₀).stem=(a.tag c t₀ b₀).stem:=o.before
  have gate:(d.tag c t₀ b₀).gate=(a.tag c t₀ b₀).gate:=o.mouth
  change _=a.shelf.applyClip _
  rw [Shelf.applyClip,Shelf.applyClip,head]
  cases (a.tag c t₀ b₀).stem with
  | none => rfl
  | some r =>
    dsimp only
    split <;> simp only [Shelf.prepare,gate,prepareEq ps (fun i=>o.shadow (p:=i) (t₀:=t₀) (b₀:=b₀))] <;> rfl

theorem Bundle.contact (ps:a.shelf.Sparse) (links:a.s.Links a.shelf.M) (nm:a.s.before c=some p) :
    PortClip.Contact a.shelf (d.tag c t₀ b₀) p := by
  have pr:a.s.prev (a.s.g.block c.neck)=a.s.before c:=by
    rw [Book.before,←o.prev]
    exact o.tree.root.2.2
  have gate:(d.tag c t₀ b₀).gate=a.s.mouth c:=o.mouth
  apply PortClip.side ps
  rw [gate]
  exact links _ _ o.tree.root.1 (pr.trans nm)

theorem Bundle.legal (ps:a.shelf.Sparse) (links:a.s.Links a.shelf.M) (nm:a.s.before c=some p)
    (fit:∀l∈a.shelf.axes,l<physical u.n) (old:Match a s) :
    PortClip.Valid u.n s (PortClip.key a.shelf (d.tag c t₀ b₀) p) := by
  have h:=o.contact (t₀:=t₀) (b₀:=b₀) ps links nm
  refine ⟨fit _ (List.mem_append.mpr (.inl h.donor)),fit _ (List.mem_append.mpr (.inr h.gate)),?_⟩
  rw [←old _ h.donor _ h.gate]
  exact h.nz

theorem Bundle.restore (ps:a.shelf.Sparse) (links:a.s.Links a.shelf.M) (nm:a.s.before c=some p)
    (old:Match a s) (vac:Zero (eval s) (k::ys)) (nd:(k::ys).Nodup)
    (act:FiveStoreBudget.tick N s (PortClip.edit (eval s) (d.tag c (2*k) (2*k+1))
      (PortClip.key a.shelf (d.tag c (2*k) (2*k+1)) p))=some (s₁,r)) :
    Match (a.clip c (2*k) (2*k+1)) s₁ ∧ Zero (eval s₁) ys := by
  obtain ⟨done,empty⟩:=PortClip.restore old vac nd rfl rfl (o.before.trans nm) (o.contact ps links nm) act
  rw [o.shelf ps] at done
  exact ⟨done,empty⟩

theorem Bundle.donorsEq (bd:∀i∈a.shelf.axes,i<N) (v:Nat) :
    v∈observed d ds c N ↔ v∈donors a ms c := by
  constructor
  · intro m
    obtain ⟨key,_,seen⟩:=List.mem_filterMap.mp m
    unfold PortChart.Exit.Sweeper.Evict.pick at seen
    split at seen
    · rename_i hot
      obtain ⟨on,actual⟩:=o.view.anchors _ _ seen
      have touched:Recut.chord d c v:=by unfold Recut.chord;rw [actual];exact hot
      exact List.mem_filterMap.mpr ⟨_,(o.chord on).mp touched,
        (o.view.tags _ on).symm.trans ((congrArg ds actual).trans seen)⟩
    contradiction
  intro h
  obtain ⟨key,active,read⟩:=List.mem_filterMap.mp h
  obtain ⟨z,on,rfl⟩:=o.tree.points active
  exact o.routed bd (o.live on) read active

theorem Bundle.ownership (bd:∀i∈a.shelf.axes,i<N)
    (fresh:a.shelf.Fresh (a.tag c t₀ b₀)) (plan:a.s.Plan c t₀ b₀)
    (old:Owned s (Stable a ms)) (tr:Trace p s (observed d ds c N) s₁ q) :
    Owned s₁ (Stable (a.clip c t₀ b₀) (Response.fuse.next a c b₀ ms)) ∧
      eval s₁=eval s ∧ q*p+FiveStore.width s₁≤FiveStore.width s+2*(c.keys a.s.g.block).length := by
  obtain ⟨h,v,z⟩:=tr.effect old (fun i u hi no =>
    PortChart.Exit.Sweeper.Evict.inactive fresh plan hi (mt (o.donorsEq bd u).mpr no))
  have le:=rebate a d ds c N
  exact ⟨h,v,by omega⟩

theorem Bundle.claims {Q:FiveStoreLayout.Book} (bd:∀i∈a.shelf.axes,i<N)
    (fresh:a.shelf.Fresh (a.tag c t₀ b₀)) (plan:a.s.Plan c t₀ b₀) (old:PortCue.ActiveClaims a ms Q) :
    PortCue.ActiveClaims (a.clip c t₀ b₀) (Response.fuse.next a c b₀ ms)
      ((PortPulseRetire.ops F (observed d ds c N)).foldl record Q) := by
  have h:=PortCue.ActiveClaims.fold (F:=F) old fresh plan
  rw [PortCue.retireShape] at h ⊢
  simp only [o.donorsEq bd]
  exact h

#print axioms clippedEq
#print axioms prepareEq
#print axioms Bundle.shelf
#print axioms Bundle.contact
#print axioms Bundle.legal
#print axioms Bundle.restore
#print axioms Bundle.donorsEq
#print axioms Bundle.ownership
#print axioms Bundle.claims
end PortEpoch.Physical.Recut
