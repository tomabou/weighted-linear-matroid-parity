import PortCopyContact
/-! Address frame for old-matching evidence and copy cards. No tape
identity is required at K,K+1, in the two-width bitmap workspace, or
above the fresh queue. The current Live buffer is read from the Site. -/
namespace PortCopyFrame
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortLedger (Record Valid Local history Outside UniqueIn names absorbed expanded created)
open PortTrace (slots rankSlot Schedule Ticket reservations)
open PortBill (lines physical)
open PortPrefix (Book Extends size Certified spent diff)
open PortPivotBook (held)
open PortTwin (ops Output)
open PortBirth (Grow)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open FiveStore (Store eval)
open FiveStoreBudget (run tick adds)
open TensorBlocks (Table)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y : Ctrl F P}
    {N M A J E k i j n d g : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {v : Book F P} {z : Record}
open PortChart.Exit (Harvest Books)
open PortChart (Labels)
open PortWalkPath (Prepared)
open PortRoster (Roster)
open PortPivot (Bid)
open PortLedger (cuts)
open ForestLine.Executable (Proposal Shelf)
open BoardCalendar (Log)
open ParityLayout (dr dc)
variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {r : Roster} {h : Harvest F P} {sc : Scalars P} {S : Labels}
  {b : Bid} {q : Log F P} {xs : List Nat}
open PortChart (archive flags positions extent queueBase Manifest)
open PortFreshBank (base top)
open StencilPort (header)
open PortClip (Live)
open PortRawPath (Resident)

structure Frame (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  alloc : x.index (header t+1)≤y.index (header t+1)
  keep : ∀i,archive t u.n≤i → i<top t u → (i<queueBase t u ∨ positions t u≤i) →
    y.index i=x.index i
  result : y.result=x.result

theorem Frame.refl (t : Table) (u : Input F P) (x : Ctrl F P) : Frame t u x x :=
  ⟨Nat.le_refl _,fun _ _ _ _=>rfl,rfl⟩

theorem Frame.trans {w : Ctrl F P} (f : Frame t u x y) (g : Frame t u y w) :
    Frame t u x w :=
  ⟨Nat.le_trans f.alloc g.alloc,fun _ l h p=>(g.keep _ l h p).trans (f.keep _ l h p),
    g.result.trans f.result⟩

theorem Frame.move (f : Frame t u x y) (h : Prepared t u b S v s x r q xs z)
    (live : Live t u s y) : Prepared t u b S v s y r q xs z := by
  have a:=h.resident
  have space:=h.loaded.space
  have lo:=PortFreshBank.before t u
  have g:=PortRoster.regions t u
  have f1:=g.manifest
  have f2:=g.flags
  have f3:=g.bitmap
  have f4:=g.labels
  have f5 : base t u=extent t u+64*u.n := rfl
  have f6 : base t u<top t u:=by unfold top;omega
  have shown : Manifest t u b y:=a.banks.manifest.move (fun _ _ _=>f.keep _ (by omega) (by omega) (by omega))
  have room := Nat.le_trans a.layout.room f.alloc
  have lay : PortRoster.Layout t u y := ⟨live.live.dim,shown.pairs,a.layout.small,room⟩
  refine ⟨⟨⟨a.banks.tracked.move ?_ ?_,shown,by omega⟩,live,a.old,f.result.trans a.empty,lay,
    ?_,a.all⟩,⟨⟨lay,shown.rank,Nat.le_trans space.high f.alloc,space.even,space.legal⟩,
      h.loaded.stored.keep ?_,h.loaded.stock⟩,h.meter,h.matrix⟩
  · intro i hi;exact f.keep _ (by omega) (by omega) (.inl (by omega))
  · intro i hi;exact f.keep _ (by omega) (by omega) (.inr (by omega))
  · intro i hi
    exact (f.keep _ (by omega) (by omega) (.inr (by omega))).trans (a.data i hi)
  intro i l j
  exact f.keep _ (by omega) j (.inr (by omega))

#print axioms Frame.move
end PortCopyFrame
