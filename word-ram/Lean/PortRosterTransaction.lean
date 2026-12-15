import PortRosterHold
import PortRosterLead

/-! Full physical transaction starting at a roster of selected raw
slots. No temporary input bitmap, physical order, post-chart, meter
increment, table reset estimate, or witness of program execution is
provided by the caller. The same code may close the phase, or be called
in phase on a nonempty exchange. -/
namespace PortRosterTransaction
open Lean.Grind PortPrefix PortBill PortDispatchLedger
open PortSlotBijection (slot)
open PortSlotExchange (Cut)
open PortLogicalTransaction (State Step active result space)
open PortPivotSeries (book store)
open PortChart (Labels tape travel extent)
open PortPivot (Bid)
open PortController (step)
open PortTransaction (entry)
open PortStencilNext (addr)
open PortRoster (Roster Layout Encoded Shows Frame)
open PortRosterLead (Linked anchor)
open PortRankLedger (Billed)
open PortRoute (Route)
open StencilPivotQueue (Pairs)
open StencilPort (header)
open FiveStore (Store)
open RollCode (pack)
open RollKernel (Recipe)
open TensorBlocks (Table)
open ParityCode ParityRectRun

variable {k c deg ret reject resume : Nat} {a : Recipe .rect (2*k) (4*k+1)}
  {front back pre more : Program} {t : Table}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {v : Book F P} {u : Input F P} {s : Store F} {x y z : Ctrl F P}
  {Q Q' : ParityInit.Table Nat F} {S : Labels} {d : Bid}
  {R C : List Nat} {f : Nat→Nat} {xs : Pairs} {r : Roster}

structure Resident (t : Table) (u : Input F P) (d : Bid) (S : Labels)
    (Q : ParityInit.Table Nat F) (v : Book F P) (s : Store F) (x : Ctrl F P)
    (r : Roster) : Prop where
  state : State t u d S Q v s x
  layout : Layout t u x
  data : Encoded t u r x
  all : Shows (64*u.n) r false (Q.B.map (slot S)) (Q.N.map (slot S))

def Chosen (u : Input F P) (S : Labels) (R C : List Nat) (r : Roster) :=
  Shows (64*u.n) r true (R.map (slot S)) (C.map (slot S))

structure Returned (t : Table) (u : Input F P) (d : Bid) (S : Labels)
    (Q : ParityInit.Table Nat F) (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (R C : List Nat) (xs : Pairs) (resume : Nat) (z : Ctrl F P) : Prop where
  actual : ∃ y Q', Frame t u x y ∧ Step t u d S Q v s y R C xs resume Q' z ∧
    Resident t u d (travel S xs) Q' (book u.n v s xs) (store u.n s xs) z r
  fixed : ∀ i, extent t u+64*u.n≤i → i<x.index (header t+1) → z.index i=x.index i
  field : ∀ i, RollRoute.reserve t≤i → i<x.index (header t+1) → z.field i=x.field i
  values : z.value=x.value
  empty : z.result=[]
  pc : z.pc=resume

omit [IntModule P] [LE P] [DecidableLE P] in
theorem post (h : Resident t u d S Q v s x r) (frame : Frame t u x y)
    (data : Encoded t u r y) (out : Step t u d S Q v s y R C xs resume Q' z) :
    Returned t u d S Q v s x r R C xs resume z := by
  have ready := PortRosterHold.frame h.state h.layout frame
  obtain ⟨lay,mem,all⟩ := PortRosterHold.hold ready (frame.layout h.layout) data h.all out
  obtain ⟨low,small,high,le⟩ := PortRoster.bounds t u
  have top : y.index (header t+1)=x.index (header t+1) :=
    frame.same _ (by omega) (.inl small) (.inl (by omega))
  refine ⟨⟨y,Q',frame,out,out.state,lay,mem,all⟩,?_,?_,out.output.value.trans frame.val,
    out.state.empty,out.output.pc⟩
  · intro i l p
    have b : i<y.index (header t+1) := by rw [top];exact p
    refine (out.output.caller i (by omega) b).trans (frame.same i (by omega) ?_ (.inr l))
    exact .inr (Nat.le_trans (Nat.le_add_right _ _) (by change extent t u≤i;omega))
  intro i l p
  have b : i<y.index (header t+1) := by rw [top];exact p
  exact (out.output.field i l b).trans (congrFun frame.field _)

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]

def charge (close : Bool) (n : Nat) (v w : Book F P) :=
  if close then diff (tab n w) (spent n v) else diff (spent n w) (spent n v)

omit [DecidableEq P] in
theorem mode (close : Bool) (n : Nat) (v w : Book F P) : Billed n v w (charge close n v w) := by
  cases close
  · exact .inl rfl
  exact .inr rfl

theorem issue (legal : u.Legal) (hc : 256+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v) (unused : schedule.exchange.rows.length=0)
    (site : Linked a ret front back reject resume pre more)
    (h : Resident a.tab u d S Q v s x r) (cut : Cut Q R C)
    (only : ParityNonzero.Only Q.M R C f) (sel : Chosen u S R C r)
    (pc : x.pc=addr pre) (sc : Scalars P) (deg : Nat) (close : Bool) (live : R≠[] ∨ close=true)
    {continuation : Pairs → Ctrl F P → Prop}
    (done : ∀ xs z, Returned a.tab u d S Q v s x r R C xs resume z → continuation xs z) :
    ∃ xs, size (book u.n v s xs)=size v+R.length ∧
      Route a ret front back sc u c deg v (book u.n v s xs)
        (charge close u.n v (book u.n v s xs)) x (continuation xs) := by
  obtain ⟨y,j,e,cap,pc',fr,mem,marked⟩ := PortRosterLead.run legal sc site pc h.layout h.data sel
  have ready := PortRosterHold.frame h.state h.layout fr
  obtain ⟨_,input⟩ := active ready cut only marked pc'
  obtain ⟨pairs,q,plan⟩ := PortBitmapTransaction.prepare legal schedule unused
    (space ready cut only schedule) input
  have lead : Segment (step (body a ret front back) sc u) x
      (pack y (tape y) (PortChart.addr (entry a (anchor a pre resume) resume))) j := by
    rw [←pc']
    exact e
  have live' := cut.live ready.chart.image ready.safe
  have perm := PortBitmap.pair live'.1 (fun _ hi => List.mem_range.mp (live'.2 hi))
  have len := (plan.rows.trans perm.1).length_eq
  rw [List.length_map,List.length_map] at len
  refine ⟨pairs,by rw [(PortPivotSeries.extension u.n v plan.legal).2,len],?_⟩
  refine PortBitmapTransaction.issue (b:=192) legal hc plan site.bitmap input lead cap
    (mode _ _ _ _) ?_ ?_
  · rcases live with l|rfl
    · exact .inl (List.length_pos_iff.mp (by rw [len]; exact List.length_pos_iff.mpr l))
    exact .inr rfl
  intro z out
  obtain ⟨Q',step⟩ := result ready cut plan out
  exact done _ _ (post h fr mem step)

theorem execute (legal : u.Legal) (hc : 256+PortPeelSalary.minimum a.tab≤c)
    (schedule : PortPivotTickets.Table u.m u.n v) (unused : schedule.exchange.rows.length=0)
    (site : Linked a ret front back reject resume pre more)
    (h : Resident a.tab u d S Q v s x r) (cut : Cut Q R C)
    (only : ParityNonzero.Only Q.M R C f) (sel : Chosen u S R C r)
    (pc : x.pc=addr pre) (sc : Scalars P) (deg : Nat) (close : Bool) (live : R≠[] ∨ close=true) :
    ∃ xs z j, Returned a.tab u d S Q v s x r R C xs resume z ∧
      size (book u.n v s xs)=size v+R.length ∧ Certified u.m u.n (book u.n v s xs) ∧
      Segment (step (body a ret front back) sc u) x z j ∧
      j≤cost (charge close u.n v (book u.n v s xs)) (PortResidual.tariff a c deg u.n) := by
  obtain ⟨pairs,growth,call⟩ := issue legal hc schedule unused site h cut only sel pc sc deg
    close live (continuation:=fun xs z=>Returned a.tab u d S Q v s x r R C xs resume z)
    (fun _ _ h=>h)
  have progress : size v<size (book u.n v s pairs) ∨
      charge close u.n v (book u.n v s pairs)=diff (tab u.n (book u.n v s pairs)) (spent u.n v) := by
    rcases live with l|rfl
    · exact .inl (by rw [growth];exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr l))
    exact .inr rfl
  obtain ⟨ok,_,z,j,e,cost,ret⟩ :=
    call.realize (Nat.lt_of_lt_of_le legal.1 legal.2.1) (mode _ _ _ _) progress
  exact ⟨pairs,z,j,ret,growth,ok,e,cost⟩

#print axioms post
#print axioms issue
#print axioms execute
end PortRosterTransaction
