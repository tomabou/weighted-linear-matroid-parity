import WordGaugeBitmapRegion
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

def repairBase (a:Recipe .rect (2*l) (4*l+1)) (c:Cursor sc u) (j:Nat):=
   readCost a.tab (physical u.n) (width u.n) (src c).board.X.length (src c).board.newGates.length+
     PortTwin.fee a u.n (src c).board.new.length j

set_option maxHeartbeats 2600000

theorem repairedNative (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (w₀:Charged c H H L₀ R w K) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u S X)
    (matrix : agrees (src c).front.desk.shelf.M (FiveStore.eval S)
     (src c).front.desk.shelf.rows (src c).front.desk.shelf.cols)
    (range : ∀i∈(src c).board.X++(src c).board.Y,i<physical u.n)
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (vacant : PortTwin.Vacant (FiveStore.eval S) (src c).board.newGates)
    (slots : 5*(src c).board.X.length+1≤2*physical u.n)
    (pre : Start (afterRepair a front++back) u (jump X front.length) n)
    (high : (afterRepair a front).length≤n)
    (room : ∀j,j*width u.n≤FiveStore.width S+2*(src c).board.newGates.length →
      Small b (n+repairBase a c j+Flag.Recover.fee a.tab true u)) :
    let L:=afterRepair a front
    let h:=src c
    let reg:=region a.tab u h
    ∃ mid dst y B S' j steps k, Run C ⟨image b C u,weights⟩ (L++back)
        (state C H (jump X front.length)) (.step (state C B (jump y L.length))) (steps+k) ∧
      steps≤repairBase a c j+4 ∧ k≤Flag.Fresh.fullFee a.tab true c ∧
      Arrival a.tab u S reg.A reg.J X mid h ∧
      PortTwin.Built a.tab u S S' (PortTwin.Seed.scratch a.tab u) reg.A reg.J mid dst h j ∧
      agrees (h.board.installed h.board.matching) (FiveStore.eval S') h.board.src (h.board.beforeCols++h.board.T) ∧
      Start (L++back) u (jump y L.length) (n+repairBase a c j+k) ∧
      Live a.tab u S' y ∧
      y.index (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u ∧
      queueBase a.tab u+2*physical u.n≤y.index (header a.tab+1) ∧
      PortBitmap.Marked (physical u.n) (queueBase a.tab u)
        (h.board.X++h.board.C) (h.board.Y++h.board.T) (tape y) ∧
      Charged c B B L₀ R w K ∧ B.main=H.main ∧ B.aux=H.aux ∧
      Hints B.main h ∧ Low32.Chrono.Record.Data B.main (physical u.n) (contactAt c).x ∧
      (∀i,PortGauge.Reroll.control a.tab u.n≤i→y.index i=dst.index i) ∧
      y.index (header a.tab+1)=dst.index (header a.tab+1) ∧
      y.field=dst.field ∧ y.value=dst.value ∧ y.index 16=grand u:=by
  intro L h reg
  have contact:h.Contact sc u:=(WordRelative.Source.cycle c).1.restart.contact
  have countN:count u≤physical u.n:=by
    have z:=legal.2.1;unfold physical ParityPriceDigits.count;unfold Input.n at *;omega
  have hi:(afterInstall a front).length+89≤n:=by
    rw [afterRepair,Flag.Fresh.patchLen] at high;exact high
  have next:(afterCopies a.tab front).length≤n:=by rw [afterInstallLen] at hi;omega
  obtain ⟨sal,lim,fix⟩:=indexRoom (h:=h) a.tab legal
  have va:reg.J<reg.A:=Nat.lt_of_le_of_lt (Nat.le_add_right ..) form.stop
  have area:=Nat.le_trans (Nat.le_trans lim va.le) form.bound
  obtain ⟨tail,shape⟩:=beforeRepair a front back
  rw [shape] at pre
  obtain ⟨mid,dst,S',j,t,run,cost,arr,built,ag,st⟩:=
    installedNative a C H weights front tail legal contact live matrix range flags countAt countN area
      form vacant slots pre next (by omega) (fun j mj=>by
        rw [Nat.add_assoc n];exact (room j mj).down (Nat.le_add_right ..))
  rw [←shape] at run st
  rw [Nat.add_assoc n] at st
  have bj:=built.budget
  have small:=room j (Nat.le_trans (Nat.le_add_right ..) bj)
  have width₀:reg.A≤dst.index (header a.tab+1):=built.cursor.gap.top
  have sx:Small b (Flag.Recover.atCell a.tab true u):=by
    rw [Flag.Recover.sealed]
    exact small.down (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans sal.le va.le) width₀)
      (st.moves.2 (header a.tab+1))) (Nat.le_add_right ..))
  have cell:=Flag.Recover.installed (slot:=true) legal form arr built (fun _=>sal)
    (by rw [Flag.Recover.sealed];exact seedSeal)
  obtain ⟨B,Y,k,run₂,cost₂,st₂,bf,key,ar,marks,z,main,aux,keep,mem,g⟩:=
    Flag.Fresh.repaired (codec:=C) (I:=⟨image b C u,weights⟩) (ctrl:=dst)
      (X:=tape dst) true (afterInstall a front) back legal re w₀ s built.cursor.live
        cell sx (Nat.le_trans (Nat.le_trans lim va.le) width₀) st (Nat.le_trans hi (Nat.le_add_right ..)) small
  let y:=pack dst Y L.length
  refine ⟨mid,dst,y,B,S',j,t,k,run.append run₂,cost,cost₂,arr,built,ag,st₂,bf,key,ar,marks,z,
    main,aux,?_,?_,?_,?_,mem,rfl,g⟩
  · rw [main];exact hints
  · rw [main];exact route
  · intro i big
    obtain ⟨lo,ne,no,away⟩:=fix i big
    exact keep i (.inr lo) ne no (.inr away)
  have low:=legal.1
  have dim:=legal.2.1
  refine keep _ (.inr ?_) ?_ ?_ (.inl ?_)
  all_goals
    simp only [Flag.register,queueBase,PortChart.flags,PortChart.archive,physical,header,
        RollRowRoute.fence,RollRowRoute.bank]
    omega
#print axioms repairedNative

end WordRAM.FieldCPU.ContactSeed

