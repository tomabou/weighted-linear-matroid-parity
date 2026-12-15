import WordGaugeBitmapJoined
namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase)
open PortChart.Exit (Harvest)
open PortClip (Live)
open PortTwin.Seed (Form Arrival total)
open StencilClipSpec (agrees)
open FiveBound (width)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilStartup (directory)
open StencilPort (header)
open ContactPeel (afterPeel peelLength bitmapNative bitmapImage bitmapCost)
set_option maxRecDepth 9200
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l b f n ret A J : Nat}

open Native.Low32.Chrono.Tint.Alumni
open WordRelative.Source (contactAt Reach)
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortController (grand)
open Gift (Charged)
variable {c: Cursor sc u} {L₀:Nat→Nat→Int} {R w K:Nat} {name:Nat→Nat}

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactFromInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
variable {W d halt : Nat}
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000


theorem boxed (c:Cursor sc u):(contactAt c).x.line.desk.shelf.Box:=
  (WordRelative.Source.cycle c).1.restart.contact.phase.base.armed.ready.live.sparse.2

theorem canonicalFree (c:Cursor sc u):
    PortTwin.Vacant (FiveStore.eval (FiveStore.initial (src c).front.desk.shelf.M)) (src c).board.newGates:=by
  rw [FiveStore.initial_exact]
  let h:=src c
  have ok:h.Contact sc u:=(WordRelative.Source.cycle c).1.restart.contact
  intro p mp
  obtain ⟨k,m,rfl⟩:=List.mem_map.mp mp
  have fresh:=ok.phase.base.escrow.toNetwork.visited m
  have row:(h.board.gate k).row=2*h.front.desk.vacant+2*k:=fresh.1
  have col:(h.board.gate k).col=2*h.front.desk.vacant+2*k+1:=fresh.2
  have atLeast:h.front.desk.vacant≤(h.board.active k).row ∧ h.front.desk.vacant≤(h.board.active k).col:=by
    rcases WordOrbit.Packed.turn h.board k with e|e <;>rw [e.1,e.2,row,col] <;>omega
  have sp:h.front.desk.shelf.Box:=boxed c
  constructor
  · intro j
    apply Classical.byContradiction
    intro nz
    exact (Nat.not_lt.mpr atLeast.2) (ForestLine.Executable.Desk.spareGt
      (List.mem_append_left _ (sp _ _ nz).1))
  intro j
  apply Classical.byContradiction
  intro nz
  exact (Nat.not_lt.mpr atLeast.1) (ForestLine.Executable.Desk.spareGt
    (List.mem_append_right _ (sp _ _ nz).2))

def freshLimit (c:Cursor sc u) := 2*(src c).board.new.length

theorem freshExact (c:Cursor sc u):
    FiveStore.width (FiveStore.initial (src c).front.desk.shelf.M)+2*(src c).board.newGates.length=
       freshLimit c:=by
  simp [freshLimit,FiveStore.width,FiveStore.initial,
     ForestLine.Executable.Proposal.newGates,ParityConnect.reserved]

theorem onCanonical (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X)
    (next:Reach a.tab sc u (after c))
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (resolve:Resolved a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (repairImage a d front back halt) u (jump X front.length) n₀)
    (size : (repairImage a d front back halt).length≤n₀)
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (repairImage a d front back halt)
      (state C H (jump X front.length)) (.step (state C Y (jump y halt))) t ∧
      m₀*width u.n≤freshLimit c ∧
      t≤repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame H Y ∧ Reentry.Chart (after c) Y.main (physical u.n+1) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (repairImage a d front back halt) u (jump y halt)
        (max halt (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0)) := by
  have present:agrees (src c).front.desk.shelf.M
      (FiveStore.eval (FiveStore.initial (src c).front.desk.shelf.M))
      (src c).front.desk.shelf.rows (src c).front.desk.shelf.cols:=by
    rw [FiveStore.initial_exact];intro _ _ _ _;rfl
  have q:=resolvedContact a C H weights front back legal re w₀ s hints route live present next flags
    countAt seedSeal form (canonicalFree c) resolve n₀ n coefficient exponent R₁ ww pre size
    (fun j mj=>expand _ (by rw [←freshExact];exact mj)) fit budget room space sp cost rect
  rw [freshExact] at q
  exact q
#print axioms canonicalFree
#print axioms onCanonical

end WordRAM.FieldCPU.ContactSeed

