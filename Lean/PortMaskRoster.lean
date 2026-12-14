import PortMaskBack
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Select the actual visited axes, prepare every cut and preserve
    the complete caller layout needed by the positional replay pass. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}
open PortGauge.Trim (Placement Words)
open ParityPrice (Lex)
variable {reg : PortGauge.Trim.Region} {chart : Proposal F (Lex P)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortChart (Labels)
open PortPivot (Bid)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v₀ : Book F P}
  {q₀ : Bid} {pool : List Nat}
open PortGauge.Trim
open PeelArray (Block)
open PortRoster.Picks (selected)


theorem Geometry.selected (v : Geometry t u h reg x)
    (hm : 0<u.m) (le : u.m≤u.n) (f : PortRoster.Merge.Safe t u x y) :
    Geometry t u h reg y := by
  have a:=v.place.order
  have b:=orderSize hm le t
  have dim : physical u.n=64*u.n:=rfl
  have floor:=PortRoster.bounds t u
  have high (i : Nat) (l : control t u.n≤i) : y.index i=x.index i :=
    f.keep i (by omega) (by omega)
  refine ⟨v.place,v.sep,?_,wordsKeep v.ctrl (fun _ l _=>high _ l),
    v.links.keep (fun i l _=>high _ (by omega)),
    v.masks.keep (fun i l _=>high _ (by omega)) (fun i l _=>high _ (by omega))⟩
  rw [f.keep _ (by omega) (by omega)]
  exact v.bound

structure Account (t : Table) (u : Input F P) (h : Harvest F P)
    (reg : PortGauge.Trim.Region) (x y : Ctrl F P) (L : List Nat) : Prop where
  laid : Laid (physical u.n) reg h.board y
  sentinel : y.index reg.E=reg.J
  words : Words y (control t u.n) reg
  link : Backup.Linked (physical u.n) reg y h.board
  bound : reg.A≤y.index (header t+1)
  form : Seed.Form t u reg.A reg.J y h.board.newGates
  data : Block y.index (queueBase t u) L
  len : y.index 22=L.length
  hi : ∀i,control t u.n≤i → i≠control t u.n+14 →
    i<reg.T ∨ reg.E<i ∧ i<reg.X+physical u.n ∨ reg.A≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def command (t : Table) := PortRoster.Picks.load t ;;ₚ save t
def charge (n l d : Nat) := PortRoster.Picks.cost (physical n) l + saveFee n d

theorem commandRun (ok : h.Contact sc u) (legal : u.Legal) (v : Geometry t u h reg x)
    (room : Backup.room (physical u.n) reg (h.board.old++h.board.new).length)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (perm : L.Perm (h.board.X++h.board.Y))
    (data : Block x.index (queueBase t u) L) (len : x.index 22=L.length) :
    ∃y,Runs sc u (command t) x y (charge u.n L.length (h.board.old++h.board.new).length) ∧
      Prepared t u q₀ S v₀ s y (PortRoster.Picks.selected r₀ L) q pool e ∧ Account t u h reg x y L := by
  obtain ⟨r,c⟩:=Seed.member ok
  rw [←desk] at r c
  obtain ⟨hm,le⟩:=input.loaded.space.legal
  have nd := perm.nodup_iff.mpr ok.exact.2.2.2.1
  have eq : PeelArray.bound (physical u.n) (h.board.X++h.board.Y) :=
    fun _ l=>input.loaded.stock.high _ (List.mem_append.mpr ((List.mem_append.mp l).imp
      (fun w=>r w) (fun w=>c w)))
  have lim : PeelArray.bound (physical u.n) L := fun _ l=>eq _ (perm.subset l)
  have cap:=FiveScanCost.capacity (xs:=L) nd (show ∀i,i∈L→i∈List.range (physical u.n)
    from fun i hi=>List.mem_range.mpr (lim i hi))
  rw [List.length_range] at cap
  have a:=input.resident
  obtain ⟨w,p,f,g,d,k⟩ := PortRoster.Picks.path sc a.layout a.data a.all r c perm nd data len lim
  have next:=Seed.Frame.loaded f.frame input g d
  have now:=v.selected hm le f
  obtain ⟨y,q,out⟩:=saveRun ok legal now room next desk k
  have b:=orderSize hm le t
  have hi:=Seed.scratchStop t u
  have m : reg.M=scratch t u:=v.place.mask
  have dim : physical u.n=64*u.n:=rfl
  have o:=v.place.order
  have sep:=v.sep
  unfold scratch at hi
  have walk : Block w.index (queueBase t u) L := data.copy (fun _ l h=>f.bank _ l (by omega))
  obtain ⟨dat,ln⟩:=out.frame.visits now hm le cap walk
    ((f.frame.arg (by decide) (by decide)).trans len)
  refine ⟨y,p.seq q,out.frame.prepared now next,⟨out.laid,out.sentinel,out.words,out.link,
    out.bound,out.form now legal,dat,ln,?_,out.frame.field.trans f.field,out.frame.val.trans f.val,
    out.frame.res.trans f.res⟩⟩
  intro i l u j
  exact (out.frame.keep i (by omega) u (by omega) (by omega) (by omega) (by omega)).trans
    (f.keep _ (by omega) (by omega))

#print axioms Geometry.selected
#print axioms commandRun
end Masks
end PortTwin
