import PortSeatFeed
/-! Synchronize the compact lamp pointers with the selected card. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortChart.Replay (many manyRun)
def dockOps : List Atom := [.mov 36 28,.mov 37 29,.mov 38 30,.lit 39 0,.lit 40 0]

def dock := ((((block [.mov 31 22] ;;ₚ many 31 3) ;;ₚ block [.get 32 31]) ;;ₚ
    many 31 2) ;;ₚ block [.get 33 31]) ;;ₚ block dockOps

theorem dockRun (sc : Scalars P) (u : Input F P) (p : Pegs x N B J E A T U I V O)
    (lo : 49≤B) (style : mode x pick)
    (mask : x.index (B+3)=M) (tp : x.index (B+5)=d) :
    ∃y,Runs sc u dock x y 13 ∧ Untouched x y 31 40 ∧ Pen y M I V O d 0 pick := by
  let m:=setI x 31 (x.index 22)
  let n:=setI m 31 (m.index 31+3)
  let v:=setI n 32 (n.index (n.index 31))
  let z:=setI v 31 (v.index 31+2)
  let r:=setI z 33 (z.index (z.index 31))
  let y:=after sc r dockOps
  have t : Runs sc u (block [.mov 31 22]) x m 1:=straight sc u x _
  have a:=manyRun sc u m 31 3
  have b : Runs sc u (block [.get 32 31]) n v 1:=straight sc u n _
  have c:=manyRun sc u v 31 2
  have d₁ : Runs sc u (block [.get 33 31]) z r 1:=straight sc u z _
  have e : Runs sc u (block dockOps) r y 5:=straight sc u r _
  have f (j : Nat) (l : j<31 ∨ 33<j ∧ j<36 ∨ 40<j) : y.index j=x.index j := by
    simp only [y,dockOps,after,act]
    repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,((((t.seq a).seq b).seq c).seq d₁).seq e,
    ⟨fun i l=>f _ (by omega),rfl,rfl,rfl⟩,?_,?_,
    modeMove style (f _ (by decide)) (f _ (by decide)),p.lookup,p.visible,p.post,rfl,rfl⟩
  · change n.index (x.index 22+3)=M
    rw [p.card];unfold n m
    repeat rw [set_ne _ _ (by omega)]
    exact mask
  change z.index (x.index 22+5)=d
  rw [p.card];unfold z v n m
  repeat rw [set_ne _ _ (by omega)]
  exact tp

structure Film (x y : Ctrl F P) (U V O N : Nat) : Prop where
  keep : ∀j,j<10 ∨ 21<j ∧ j<31 ∨ 43<j →
    j<U ∨ U+N≤j → j<V ∨ V+N≤j → j<O ∨ O+N≤j → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def develop := (feed ;;ₚ dock) ;;ₚ stripe

theorem developRun (sc : Scalars P) (u : Input F P) (p : Pegs x N B J E A T U I V O)
    (b : Bounds N O U I V T B E A)
    (h : Source x N O I U T B J A w routes k pick)
    (tp : x.index (B+5)=tip w k) (high : E≤x.index (B+3))
    (mask : ∀i<N,x.index (x.index (B+3)+i)=(w.sets k i).toNat)
    (on : ∀i<N,x.index (V+i)=(vis i).toNat)
    (a : stencil w routes vis k pick) :
    ∃y,Runs sc u develop x y (N*31+25) ∧ Film x y U V O N ∧
      (∀i<N,y.index (V+i)=(shine w routes vis k i).toNat) ∧
      (∀i<N,y.index (O+i)=(shine w routes vis k i).toNat) ∧ y.index 38=O+N := by
  obtain ⟨y,q,c,s,v₁⟩:=feedRun sc u p b h
  obtain ⟨lo,g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩:=b
  have ps:=p.next (y:=y) (fun _ l=>c.keep _ (by omega) (by omega))
  obtain ⟨z,e,m,l⟩:=dockRun sc u ps (by omega) s (c.keep (B+3) (by omega) (by omega))
    ((c.keep _ (by omega) (by omega)).trans tp)
  have ready (i : Nat) (lt : i<N) : z.index (V+i)=(vis i).toNat :=
    (m.same _ (by omega)).trans ((c.keep _ (by omega) (by omega)).trans (on i lt))
  have band (i : Nat) (lt : i<N) : z.index (x.index (B+3)+i)=(w.sets k i).toNat :=
    (m.same _ (by omega)).trans ((c.keep _ (by omega) (by omega)).trans (mask i lt))
  have access (eq : pick=none) (i : Nat) (lt : i<N) (bit : w.sets k i=true) :
      O+N≤z.index (I+i) ∧ z.index (I+i)<V ∧ z.index (z.index (I+i))=(decide (i∈routes k)).toNat := by
    obtain ⟨lb,ub,k₀⟩:=v₁ eq i lt bit
    rw [m.same _ (by omega),m.same _ (by omega)]
    exact ⟨lb,ub,k₀⟩
  obtain ⟨v,r,d,j⟩:=stripeRun sc u l ((m.same _ (by decide)).trans ps.dim) lo (by omega) g₃
    (by omega) ready band a access
  refine ⟨v,((q.seq e).seq r).mono (by omega),⟨?_,d.field.trans (m.field.trans c.field),
    d.val.trans (m.val.trans c.val),d.res.trans (m.res.trans c.res)⟩,d.flags,d.list,j⟩
  intro i t s₁ s₂ s₃
  rw [d.keep _ (by omega) s₂ s₃,m.same _ (by omega),c.keep _ t s₁]
#print axioms dockRun
#print axioms developRun

end PortSeat
