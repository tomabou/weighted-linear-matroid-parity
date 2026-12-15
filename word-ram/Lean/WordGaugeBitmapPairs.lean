import WordGaugeBitmapRates
namespace WordRAM.FieldCPU.ContactSeed.Invoice
open Lean.Grind ParityCode RollKernel
open PortBill (physical)
open FiveBound (width)
open StencilPort (header)
open TensorBlocks (Table)
open PortGauge
open ContactPeel (bitmapCost installedNumericFee boundConstant)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (contactAt after Reach)
open WordRAM.Native.Low32.Chrono.Tint.Alumni
set_option maxRecDepth 8600
set_option maxHeartbeats 980000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T:TensorBlocks.Table} {c:Cursor sc u}
  {n l j d N L R:Nat} {a:Recipe .rect (2*l) (4*l+1)}

def cycleFactor (t:TensorBlocks.Table) :=
  StencilClipBuild.factor t + StencilGaugeBuild.factor t + StencilEdit.factor t + 300

theorem heads (a:Recipe .rect (2*l) (4*l+1)) (hn:0<n):
    let span₀:=physical n*width n
    PortTwin.halfFee a n 0≤cycleFactor a.tab*span₀ ∧
    Polish.halfFee a n 0≤cycleFactor a.tab*span₀ :=by
  intro span₀
  have m:=Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn)
  have p:=(one hn).1
  unfold PortTwin.halfFee PortTwin.readFee Polish.halfFee Polish.prepFee
    Deck.steerFee PortGauge.amount PortClip.amount StencilEdit.fee cycleFactor span₀
  simp only [Nat.zero_mul,Nat.add_mul]
  omega

def extras (R:Nat):=128*(R+256*4096)
theorem rank (hn:0<n) (small:j*width n≤2*physical n)
    (rect:StencilRepeat.fee a (physical n)≤R*(n*n)):
    PortTwin.expense a n j≤extras R*unitCost n:=by
  have cov:=Nat.mul_le_mul_left 128 (FiveBound.width_cover n)
  rw [Nat.pow_two] at cov
  have j₀:j≤128*width n:=by
    apply Nat.le_of_mul_le_mul_right _ (FiveBound.width_pos hn)
    rw [Nat.mul_assoc];unfold physical at small;omega
  have reset:StencilRepeat.fee a (physical n)+256*physical n^2≤(R+256*4096)*(n*n):=by
    rw [show (physical n)^2=4096*(n*n) by unfold physical;ring,Nat.add_mul,←Nat.mul_assoc]
    omega
  exact (Nat.mul_le_mul j₀ reset).trans (by unfold extras unitCost;exact Nat.le_of_eq (by ring))

def rollRate (t:TensorBlocks.Table) (R:Nat):=4096*(2*cycleFactor t+400)+extras R
theorem pairs (hn:0<n) (small:j*width n≤2*physical n)
    (rect:StencilRepeat.fee a (physical n)≤R*(n*n)) (cap:d≤physical n):
    PortTwin.fee a n d j≤rollRate a.tab R*unitCost n ∧
    Polish.fee a n d j≤rollRate a.tab R*unitCost n:=by
  let M:=unitCost n
  let V:=cycleFactor a.tab
  let N:=physical n
  let w:=width n
  have add:=rank hn small rect
  obtain ⟨p,q⟩:=heads a hn
  obtain ⟨pos,_,v,sz⟩:=one hn
  have oneN:=Nat.le_mul_of_pos_right (physical n) pos
  have first (x:Nat) (le:x≤V*(N*w)):
      d*(2*x+10)≤(2*V)*4096*M+10*N:=by
    have z:=Nat.mul_le_mul cap (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 10)
    have eq:N*(2*(V*(N*w))+10)=(2*V)*4096*M+10*N:=by
      rw [Nat.mul_assoc (2*V),←v];unfold N w;ring
    exact z.trans eq.le
  have f:=first _ p
  have g:=first _ q
  have eq:rollRate a.tab R*M=(2*V)*4096*M+400*(4096*M)+extras R*M:=by unfold rollRate V;ring
  change PortTwin.fee a n d j≤rollRate a.tab R*M ∧ Polish.fee a n d j≤rollRate a.tab R*M
  rw [eq]
  unfold PortTwin.fee PortTwin.amount Polish.fee Polish.startFee Reroll.seekFee Deck.steerFee Polish.amount
  unfold N V M at *
  omega

#print axioms pairs
end WordRAM.FieldCPU.ContactSeed.Invoice

