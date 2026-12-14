import PortStripsLimit
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}
open ForestLine.Executable (Shelf Clip)
open PortChart.Exit.Sweeper (scan probe sweep order)
open PortRoster (edit)
open PortRoster.Stem (active)
open PortRoster.Roles (Notice leftClass rightClass)
open PortClip (painted site)
variable {next old : Desk F P}
open PortCue (SweepReturn)
open PortPulse (renameAt)
open PortScanRecovered (roster labels)
open RollKernel (Recipe)
variable {K : Nat}
open PortClip (roots rootsFee Tested)
open PortCue (sweptBook)
open PortPulseRetire (retired)
open PortClip (released)
variable {o : FiveStore.Op F} {out : Store F} {γ ι : Nat}
open PortBill (cost)
open PortResidual (tariff)
open PortController (step join)
open PortTracked (body front back)
open PortNativePC (beginAt codeSite)
open PortScanBoot (middle)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
variable {fuel deg reject ret cross : Nat} {left right gap tail : Program}
open PortSplitPC (chunk)
open PortCue (signedSite)
variable {a₀ : Recipe .rect (2*K) (4*K+1)}
open FiveStoreBudget (adds forced force credit)
open PortPulseRetire (edge ops)
open PortLedger (created absorbed expanded Outside)
open PortTrace (Schedule Annotation Ticket rankSlot stageSlot)
open PortChart.Exit.Sweeper.Evict (arity)
open FiveRoundsWork (Batch)
open PortPulse (book waiting pause discover)

open PortTrace (reservations slots slot_count SeparateTickets)
open PortPulseRetire (tags)

def lanes (z : Record) := slots 0 (edge z) 2 ++ slots 1 (created z) 1

theorem nondouble (i a b : Nat) : (slots i a b).Nodup :=
  List.Pairwise.map _ (fun _ _ ne e=>ne (Prod.mk.inj e).2)
    (FiveScan.distinct List.nodup_range List.nodup_range)

theorem lanes_valid (z : Record) (x : PortTrace.Exchange) :
    (lanes z).length=space z ∧ (lanes z).Nodup ∧ lanes z⊆reservations z x := by
  refine ⟨?_,List.nodup_append.mpr ⟨nondouble _ _ _,nondouble _ _ _,?_⟩,?_⟩
  · simp only [lanes,space,List.length_append,slot_count]
    omega
  · rintro ⟨a,i,j⟩ m _ p rfl
    have e := (PortBirth.slot.mp m).1
    have f := (PortBirth.slot.mp p).1
    omega
  rintro ⟨a,i,j⟩ p
  rcases List.mem_append.mp p with t|t
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ t)))))))
  obtain ⟨e,m,n⟩ := PortBirth.slot.mp t
  have sub : (a,i,j)∈slots 1 (created z) 5 := PortBirth.slot.mpr ⟨e,m,by omega⟩
  simp only [reservations,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr sub)))))))

theorem assign (ops : List (FiveStore.Op F)) (pool : List Ticket)
    (nd : pool.Nodup) (slots : adds ops≤pool.length) (clear : forced ops=0) :
    ∃ xs : List (Annotation F),ops=xs.map Annotation.op ∧
      (xs.flatMap rankSlot).Nodup ∧ xs.flatMap rankSlot⊆pool ∧ xs.flatMap stageSlot=[] := by
  induction ops generalizing pool with
  | nil => exact ⟨[],rfl,.nil,List.nil_subset _,rfl⟩
  | cons o ops ih =>
    change credit o+adds ops≤pool.length at slots
    change force o+forced ops=0 at clear
    have free (tag : Ticket) : stageSlot (⟨o,tag,0⟩ : Annotation F)=[] := by
      have f : force o=0 := by omega
      cases o <;> first | rfl | contradiction
    by_cases paid : credit o=1
    · cases pool with
      | nil => simp only [List.length_nil] at slots;omega
      | cons tag pool =>
        rw [List.length_cons] at slots
        obtain ⟨h,tl⟩ := List.nodup_cons.mp nd
        obtain ⟨xs,eq,uniq,sub,no⟩ := ih _ tl (by omega) (by omega)
        have one : rankSlot (⟨o,tag,0⟩ : Annotation F)=[tag] := by
          cases o <;> first | rfl | contradiction
        refine ⟨⟨o,tag,0⟩::xs,by rw [List.map_cons,←eq],?_⟩
        rw [List.flatMap_cons,List.flatMap_cons,one,free,no,List.nil_append,List.singleton_append]
        exact ⟨List.nodup_cons.mpr ⟨fun e=>h (sub e),uniq⟩,List.cons_subset_cons _ sub,rfl⟩
    obtain ⟨xs,eq,uniq,sub,no⟩ := ih _ nd (by omega) (by omega)
    have zero : rankSlot (⟨o,(0,0,0),0⟩ : Annotation F)=[] := by
      cases o <;> first | rfl | contradiction
    refine ⟨⟨o,(0,0,0),0⟩::xs,by rw [List.map_cons,←eq],?_⟩
    rw [List.flatMap_cons,List.flatMap_cons,zero,free,no,List.nil_append,List.nil_append]
    exact ⟨uniq,sub,rfl⟩

theorem Good.reserve (h : Good v z₀) (valid : PortClip.Linked u v z₀) :
    ∃ p : Schedule (lines u.m u.n) (physical u.n) v.log,
      p.record=z₀ ∧ p.exchange.rows.length=0 ∧ p.edits.flatMap stageSlot=[] := by
  obtain ⟨s,rfl⟩ := valid
  let x : PortTrace.Exchange := ⟨[],[]⟩
  obtain ⟨count,nd,subset⟩ := lanes_valid s.record x
  obtain ⟨ys,e,k,sub,m⟩ := assign v.log.edits (lanes s.record) nd (by rw [count];exact h.1) h.2.1
  have safe : SeparateTickets ys (reservations s.record x) :=
    ⟨k,fun _ p=>subset (sub p),by rw [m];exact ⟨.nil,List.nil_subset _⟩⟩
  have paid : PortTrace.Booked (physical u.n) (reservations s.record x) [] :=
    ⟨.nil,List.nil_subset _,fun _ b=>nomatch b⟩
  have empty := h.2.2
  let p : Schedule (lines u.m u.n) (physical u.n) v.log :=
    {s with exchange:=x,exchangeOK:=⟨rfl,.nil,List.nil_subset _⟩,edits:=ys,editEq:=e,tickets:=safe, groups:=[],sweep:=paid,query:=by rw [empty];exact ⟨_,List.Perm.refl _⟩}
  exact ⟨p,rfl,rfl,m⟩

#print axioms Good.reserve
end PortStrips
