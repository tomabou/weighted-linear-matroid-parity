import PortPackAnchor
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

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



structure BankFrame (t : Table) (u : Input F P) (p : PortGauge.Trim.Region) (x y : Ctrl F P) : Prop where
  alloc : x.index (header t+1)=y.index (header t+1)
  keep : ∀i,extent t u+physical u.n≤i→i<p.T→i≠control t u.n+14→y.index i=x.index i

theorem commandBank (ok : h.Contact sc u) (legal : u.Legal) (v : Geometry t u h reg x)
    (room : Backup.room (physical u.n) reg (h.board.old++h.board.new).length)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (perm : L.Perm (h.board.X++h.board.Y))
    (data : Block x.index (queueBase t u) L) (len : x.index 22=L.length) :
    ∃y,Runs sc u (command t) x y (charge u.n L.length (h.board.old++h.board.new).length) ∧
      Prepared t u q₀ S v₀ s y (PortRoster.Picks.selected r₀ L) q pool e ∧ Account t u h reg x y L ∧ BankFrame t u reg x y := by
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
    out.frame.res.trans f.res⟩,?_⟩
  · intro i l u j
    exact (out.frame.keep i (by omega) u (by omega) (by omega) (by omega) (by omega)).trans
      (f.keep _ (by omega) (by omega))
  have raw:=v.place.mask
  have lo:=PortRoster.bounds t u
  refine ⟨?_,?_⟩
  · symm
    exact (out.frame.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (f.keep _ (by omega) (by omega))
  intro i l j u
  exact (out.frame.keep i (by omega) u (by omega) (by omega) (by omega) (by omega)).trans
    (f.keep _ (by omega) (by omega))


variable {root : Nat}
theorem launchBank (ok : h.Contact sc u) (legal : u.Legal)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (perm : L.Perm (h.board.X++h.board.Y)) (feed : Feed t u h reg x L root) :
    ∃z,Runs sc u (launch t) x z (ceiling u.n) ∧
      Prepared t u q₀ S v₀ s z (PortRoster.Picks.selected r₀ L) q pool e ∧
      Axial t u h reg z L ∧ z.field=x.field ∧ z.value=x.value ∧ z.result=x.result ∧ BankFrame t u reg x z := by
  have size:=budget ok input desk perm
  obtain ⟨hi,short⟩:=axisBounds ok input desk feed.geo.place perm
  obtain ⟨y,r,a,o,frame⟩:=commandBank ok legal feed.geo feed.room input desk perm feed.data feed.len
  obtain ⟨z,p,g,d⟩:=Axis.run ok legal feed.geo.place o feed.order feed.ptr feed.lo feed.hi
    perm a.resident.buffer.live.factors.dim
  refine ⟨z,(r.seq p).mono ?_,axisReady a feed.geo.place o.bound g,
    o.retain feed.geo legal feed.room feed.old feed.due g d hi short,g.field.trans o.field,
    g.value.trans o.val,g.result.trans o.res,?_⟩
  · unfold Axis.fee ceiling
    rw [Nat.mul_assoc]
    omega
  have lo:=PortRoster.bounds t u
  have hd:=feed.geo.place.order
  have ll:=orderSize legal.1 legal.2.1 t
  have dim : physical u.n=64*u.n:=rfl
  refine ⟨frame.alloc.trans (g.ix _ (by unfold Backup.fixed;omega) (by omega)).symm,?_⟩
  intro i l h k
  exact (g.ix _ (by unfold Backup.fixed;omega) (by omega)).trans (frame.keep _ l h k)


#print axioms commandBank
#print axioms launchBank
end Masks
end PortTwin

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

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}

open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortChart.Exit (Harvest)
open StencilClipSpec (agrees)
open PeelArray (Block)
open RollCode (Tape)
variable {R C L : List Nat} {h : Harvest F P} {Y : Tape F}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortPivot (Bid)
open PortRoster (Roster)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v : Book F P} {r₀ : Roster}
  {q₀ : Bid} {pool : List Nat}
open PortRoster (Roster Layout Encoded Shows)
open PortRoster.Picks (selected)
open PortBitmap (order)
open ParityPriceDigits (count)


theorem classifyBank (ok : h.Contact sc u)
    (input : Prepared t u q₀ S v s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (form : Form t u A J x h.board.newGates)
    (perm : L.Perm (h.board.X++h.board.Y))
    (data : Block x.index (queueBase t u) L) (len : x.index 22=L.length) :
    ∃ y, Runs sc u (classify t) x y (selectFee (physical u.n) L.length) ∧
      Classified t u q₀ S v s x y (PortRoster.Picks.selected r₀ L) q pool e A J h ∧ x.index (header t+1)=y.index (header t+1) := by
  obtain ⟨z,b,f,w,marked,small⟩ := paintWalkRun ok input desk perm data len
  obtain ⟨hm,le⟩ := input.loaded.space.legal
  have room := form.selected hm le f
  have l := w.resident.layout
  have bot : StencilPivotCursor.key (directory t u.n) (physical u.n)+2=archive t u.n := bottom t u.n
  have pos : queueBase t u=StencilPivotCursor.key (directory t u.n) (physical u.n)+8+count u := by
    unfold queueBase PortChart.flags;omega
  have countAt : (tape z).ix (StencilPivotCursor.key (directory t u.n) (physical u.n)+3)=count u := by
    rw [show (3:Nat)=2+1 by rfl,←Nat.add_assoc,bot];exact l.pairs
  have enough : queueBase t u+2*physical u.n≤(tape z).ix (header t+1) :=
    Nat.le_trans (Nat.le_add_right _ _) w.resident.banks.room
  obtain ⟨Y,r,o⟩ := PortBitmapCompact.run w.resident.buffer countAt l.small pos enough marked
  have run := liftRun sc u r
  have base := (PortRoster.regions t u).labels
  have low := PortRoster.bounds t u
  have width : queueBase t u+2*physical u.n=positions t u := rfl
  have size : physical u.n=64*u.n := rfl
  have frame := peelFrame room hm le o.guard z.pc
  have pair := PortBitmap.pair ok.exact.2.2.2.1 small
  refine ⟨_,b.seq run,⟨frame.move w o.buffer,room.peeled hm le o.guard z.pc,pair.1,pair.2,
    o.input,fun i a=>(o.fixed _ (by omega) (by omega)).trans (f.same _ (by omega)
      (by omega) (by omega)),o.mem.trans f.field,f.val,f.res⟩,?_⟩
  symm
  exact (o.fixed (header t+1) (by omega) (by omega)).trans
    (f.same _ (by omega) (by omega) (by omega))


#print axioms classifyBank
end Seed
end PortTwin
