import WordGaugeBitmapAperture
import WordFieldContactGhost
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

def Resolved (T:TensorBlocks.Table) (u:Input F P) (S:FiveStore.Store F)
    (X:Ctrl F P) (h:Harvest F P):Prop :=
  let z:=region T u h
  ∀ ⦃mid dst S' j⦄,Arrival T u S z.A z.J X mid h →
    PortTwin.Built T u S S' (PortTwin.Seed.scratch T u) z.A z.J mid dst h j →
    PhysicalResident T u h.board z dst

theorem resolvedContact (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u S X)
    (matrix : agrees (src c).front.desk.shelf.M (FiveStore.eval S)
     (src c).front.desk.shelf.rows (src c).front.desk.shelf.cols)
    (next:Reach a.tab sc u (after c))
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (vacant : PortTwin.Vacant (FiveStore.eval S) (src c).board.newGates)
    (resolve:Resolved a.tab u S X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (repairImage a d front back halt) u (jump X front.length) n₀)
    (size : (repairImage a d front back halt).length≤n₀)
    (expand : ∀j,j*width u.n≤FiveStore.width S+2*(src c).board.newGates.length →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (repairImage a d front back halt)
      (state C H (jump X front.length)) (.step (state C Y (jump y halt))) t ∧
      m₀*width u.n≤FiveStore.width S+2*(src c).board.newGates.length ∧
      t≤repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame H Y ∧ Reentry.Chart (after c) Y.main (physical u.n+1) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (repairImage a d front back halt) u (jump y halt)
        (max halt (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0)) := by
  have ok:(src c).Contact sc u:=(WordRelative.Source.cycle c).1.restart.contact
  obtain ⟨bound,slots,more⟩:=aperture legal re next
  obtain ⟨suffix,eq⟩:=repairSuffix a d front back halt
  have hi:(afterRepair a front).length≤n₀:=by
    rw [eq,List.length_append] at size;omega
  have room₀ (j) (mj:j*width u.n≤FiveStore.width S+2*(src c).board.newGates.length):
      Small b (n₀+repairBase a c j+Flag.Recover.fee a.tab true u):=by
    have h:=expand _ mj
    unfold Flag.Fresh.fullFee at h
    exact fit.down (by omega)
  rw [eq] at pre
  obtain ⟨mid,dst,y,B,S',m₀,t,k,first,price,charge,arr,built,ag,st,live',key,_,marks,money,main,aux,
      h,r,fixed,height,_,_,sealedIn⟩:=repairedNative a C H weights front suffix legal re w₀ s hints route live
    matrix bound flags countAt seedSeal form vacant slots pre hi room₀
  rw [←eq] at first st
  have used:=Nat.le_trans (Nat.le_add_right ..) built.budget
  have bound₀:=expand _ used
  have cap:n₀≤n:=by omega
  have rs:=(resolve arr built).plug
  let zone:=region a.tab u (src c)
  let G:=assign dst (src c).board.p zone.B ((src c).board.old++(src c).board.new)
  let y':={y with value:=G.value}
  have ix:G.index=dst.index:=(locals _).2.1
  have res:PortGauge.Trim.Resident a.tab u (src c).board zone y':=
    restore (h:=src c) rs (fun i m=>(fixed i m).trans (congrFun ix.symm i))
      (height.trans (congrFun ix.symm _)) rfl
  have countN:count u≤physical u.n:=by
    have z:=legal.2.1;unfold physical ParityPriceDigits.count;unfold Input.n at *;omega
  have init:Start (repairImage a d front back halt) u (jump y' (afterRepair a front).length) n:=
    by
      have p:=raiseStart st (show n₀+repairBase a c m₀+k≤n by omega)
      exact ⟨⟨p.moves.1,p.moves.2⟩,p.prog,p.rows,p.pairs,p.columns⟩
  obtain ⟨z,Y,V,j,due,last,bill,buf,deck,model,route',zero,frame,chart,jb,finished⟩:=
    contactFromInstalled (X:=y') (halt:=halt) a C weights (afterRepair a front) back n coefficient exponent R₁
      legal re next ok (freshRange legal re arr) ag marks key countN more live' res ww money h r sealedIn init
      (Nat.le_trans size cap) fit budget room space sp cost rect
  have before:Reentry.Frame H B:=⟨aux,by rw [main],by rw [main];intros;rfl⟩
  exact ⟨z,Y,V,j,_,m₀,first.append last,used,Nat.add_le_add (Nat.add_le_add price charge) bill,
    buf,deck,model,route',zero,before.trans frame,chart,jb,finished⟩
#print axioms resolvedContact

end WordRAM.FieldCPU.ContactSeed

