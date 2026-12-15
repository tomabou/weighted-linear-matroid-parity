import WordGaugeDirectRate
import WordGaugeDirectEdge
namespace WordRAM.FieldCPU.ContactSeed.Invoice
open Lean.Grind ParityCode RollKernel
open PortBill (physical)
open FiveBound (width)
open StencilPort (header)
open TensorBlocks (Table)
open PortGauge
open ContactPeel (bitmapCost installedNumericFee boundConstant)
open PortChart.Exit.RoundState.Rotor (Cursor)
open Native (Enabled)
open WordRelative.Source
open WordRAM.Native.Low32.Chrono.Tint.Alumni
open PortController (grand)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (divisor multiplier divisorPower)
open PortChart.Exit.Reopen.Gauge.Device (required)
open _root_.WordRAM.Native.Bias.Account
open WordAudit.Clock.Agenda.Send (hardMax)
open Gift.Restore (highWidth highRows)
open WordAudit.Foreign.Weave (cacheCost)
set_option maxRecDepth 9200
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T:TensorBlocks.Table} {c:Cursor sc u}
  {n l j d N L R:Nat} {a:Recipe .rect (2*l) (4*l+1)}

open WordRAM.Native (Code)
open DonorScan (visitBudget newRoom visited itemFee)
open StencilStartup (directory)
open ContactSeed.Returning (ramp rampStart)
open Native.Consult.Track (sendAt sendBase)
open Native.Low32.Flat.Main (offset capFits)
open WordGlobalWidth (bits)
variable {b cold z : Nat} {prog front back : List Code}

/-- Whole-sweep live working space. Slow dispatch tags are bounded per
visit here only, not multiplied into the running-time receipt. -/
def liveCap (T:TensorBlocks.Table):=
  4096*(5*(header T+8)+1200+2*StencilGaugeBuild.factor T+2*StencilEdit.factor T+260)

theorem storage (a:Recipe .rect (2*l) (4*l+1)) (hn:0<u.n):
    newRoom a u≤(liveCap a.tab+divisor a u.n)*unitCost u.n:=by
  have wp:=FiveBound.width_pos hn
  obtain ⟨h,p,sq,lim⟩:=one hn
  have v:physical u.n*width u.n≤4096*unitCost u.n:=by
    rw [←sq];exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ h)
  have sh:physical u.n≤4096*unitCost u.n:=(Nat.le_mul_of_pos_right _ wp).trans v
  have sc:=Nat.mul_le_mul_left (5*(header a.tab+8)) sh
  have sr:=Nat.mul_le_mul_left (StencilGaugeBuild.factor a.tab) v
  have se:=Nat.mul_le_mul_left (StencilEdit.factor a.tab) v
  have r:StencilRepeat.fee a (physical u.n)≤divisor a u.n*unitCost u.n:=
    (rectangular a hn).trans (Nat.mul_le_mul_left _ p)
  unfold newRoom itemFee PortGauge.Seek.charge StencilPivotBuild.firstFee
    StencilRawRead.cost StencilRead.cost PortGauge.amount StencilEdit.fee liveCap
  rw [Nat.add_mul (4096*_),
    show 4096*(5*(header a.tab+8)+1200+2*StencilGaugeBuild.factor a.tab+
        2*StencilEdit.factor a.tab+260)*unitCost u.n =
      5*(header a.tab+8)*(4096*unitCost u.n)+1460*(4096*unitCost u.n)+
      2*(StencilGaugeBuild.factor a.tab*(4096*unitCost u.n))+
      2*(StencilEdit.factor a.tab*(4096*unitCost u.n)) by ring]
  rw [show physical u.n*(13+(2+(5*(header a.tab+8)+5+(1079*width u.n+36)))+37)=
      5*(header a.tab+8)*physical u.n+93*physical u.n+1079*(physical u.n*width u.n) by ring]
  rw [Nat.pow_two]
  omega

def roomCap (a:Recipe .rect (2*l) (4*l+1)) (d:Nat):=
  4*levy a d*multiplier a^(2*l)+64*(liveCap a.tab+1)*multiplier a^(2*l)+header a.tab+10000

theorem ambient (a:Recipe .rect (2*l) (4*l+1)) (hn:0<u.n) (hl:0<l) (d:Nat):
    4*budget a d u.n+physical u.n*newRoom a u+peak a.tab u≤roomCap a d*(u.n+2)^5:=by
  have rb:1≤divisor a u.n:=Nat.succ_pos _
  have div:divisor a u.n≤multiplier a^(2*l)*u.n:=by
    have e:=Nat.pow_le_pow_right rb (show 1≤2*l by omega)
    rw [Nat.pow_one] at e
    exact e.trans (divisorPower a hn)
  have w:width u.n≤u.n:=FiveBound.width_iff.mpr (by
    rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ hn)
  have unit:=Nat.mul_le_mul_left (u.n*u.n) w
  have mul:=Nat.mul_le_mul unit div
  have lev:=Nat.mul_le_mul_left (4*levy a d) mul
  have wide:=storage a hn
  have add:liveCap a.tab+divisor a u.n≤(liveCap a.tab+1)*divisor a u.n:=by
    have h:=Nat.le_mul_of_pos_right (liveCap a.tab) rb
    rw [Nat.add_mul,Nat.one_mul];omega
  have use:=wide.trans (Nat.mul_le_mul_right _ add)
  rw [Nat.mul_assoc,Nat.mul_comm (divisor a u.n)] at use
  have h:=Nat.mul_le_mul_left (64*u.n)
    (use.trans (Nat.mul_le_mul_left (liveCap a.tab+1) mul))
  have e:u.n^4≤(u.n+2)^5:=(Nat.pow_le_pow_left (show u.n≤u.n+2 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have q:u.n^5≤(u.n+2)^5:=Nat.pow_le_pow_left (by omega) _
  have hn₁:u.n≤(u.n+2)^5:=(show u.n≤u.n^5 by
    simpa using Nat.pow_le_pow_right hn (show 1≤5 by decide)).trans q
  have h₁:=Nat.le_mul_of_pos_right (header a.tab) (Nat.pow_pos (show 0<u.n+2 by omega) (n:=5))
  rw [budget,←Nat.mul_assoc 4]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add lev h) (Nat.le_refl _))
  unfold roomCap peak block directory physical
  conv => rhs; rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  have i:=Nat.mul_le_mul_left (4*levy a d*multiplier a^(2*l)) e
  have j:=Nat.mul_le_mul_left (64*(liveCap a.tab+1)*multiplier a^(2*l)) q
  rw [show 4*levy a d*multiplier a^(2*l)*u.n^4=
    4*levy a d*(u.n*u.n*u.n*(multiplier a^(2*l)*u.n)) by ring] at i
  rw [show 64*(liveCap a.tab+1)*multiplier a^(2*l)*u.n^5=
    64*u.n*((liveCap a.tab+1)*(u.n*u.n*u.n*(multiplier a^(2*l)*u.n))) by ring] at j
  omega

def highMark (a:Recipe .rect (2*l) (4*l+1)) (d z size n:Nat):=z+size+budget a d n
def atSpool (a:Recipe .rect (2*l) (4*l+1)) (d z size n:Nat):=highMark a d z size n+budget a d n
def reserveRoom (a:Recipe .rect (2*l) (4*l+1)) (d z size n:Nat):=atSpool a d z size n+budget a d n
def margin (a:Recipe .rect (2*l) (4*l+1)) (d z size n:Nat):=z+size+roomCap a d*(n+2)^5

theorem uniform {s B:Nat} (bound:z+s≤B*(n+2)^5)
    (coldFits:Small cold (B+roomCap a d)):
    Small (bits cold d n) (margin a d z s n):=by
  apply (WordGlobalWidth.address (n:=n) (d:=d) coldFits (show 5≤12 by decide)).down
  rw [Nat.add_mul]
  exact Nat.add_le_add_right bound _

theorem apertureCap (a:Recipe .rect (2*l) (4*l+1)) (hl:0<l)
    (legal:u.Legal) (room:Small b (margin a d z prog.length u.n)):
    Small b (reserveRoom a d z prog.length u.n+budget a d u.n+
      physical u.n*newRoom a u+peak a.tab u) ∧ Small b (physical u.n+1) ∧
      Small b (header a.tab+5):=by
  have w:=ambient a (Nat.lt_of_lt_of_le legal.1 legal.2.1) hl d
  unfold margin at room
  have pp:physical u.n+1≤peak a.tab u ∧ header a.tab+5≤peak a.tab u:=by
    unfold peak block directory physical
    omega
  unfold reserveRoom atSpool highMark
  exact ⟨room.down (by omega),room.down (by omega),room.down (by omega)⟩

theorem entryLength (site:∃suffix,prog=Gift.Restore.visit T front suffix):
    (Gift.Restore.before T front).length≤prog.length:=by
  obtain ⟨suffix,rfl⟩:=site
  unfold Gift.Restore.visit
  obtain ⟨_,h⟩:=Gift.trustedPrefix T (Gift.Restore.before T front) suffix
  rw [h,List.length_append]
  omega

theorem exitLength {dest:Nat}
    (site:prog=ramp a d (sendBase a.tab front) [.ordinary (.jump dest)] back):
    (sendBase a.tab front).length≤prog.length:=by
  obtain ⟨_,tail,h⟩:=rampStart a d (sendBase a.tab front) [.ordinary (.jump dest)] back
  rw [site,h,List.length_append,List.length_append]
  omega

theorem finalRoom (hl:0<l) (legal:u.Legal)
    (site:∃suffix,prog=Gift.Restore.visit a.tab front suffix)
    (room:Small b (margin a d z prog.length u.n)):
    Small b (Gift.Restore.ceiling a.tab u front z (hardMax u)+14400*(u.n*u.n)+35) ∧
    Small b (header a.tab+5):=by
  obtain ⟨fit,_,head⟩:=apertureCap a hl legal room
  have l₀:=entryLength site
  have q:=overhead legal
  have hi:=inflate a d u.n
  rw [Nat.add_mul] at hi
  unfold reserveRoom atSpool highMark at fit
  unfold Gift.Restore.ceiling
  exact ⟨fit.down (by omega),head⟩

def fuel (T:TensorBlocks.Table) (c:Cursor sc u) (front:List Code) (z:Nat):=
  Gift.Restore.ceiling T u front z (hardMax u)+8484*u.n+154+Flag.charge T c+rebaseFee T u.n

def precharge (T:TensorBlocks.Table) (c:Cursor sc u):=
  2*Flag.Layout.allowance T u.n+(20+99*physical u.n+count c*CardWords.fee (physical u.n))

theorem breakdown (en:Enabled a.tab sc u (contactAt c).x)
    (busy:0<(after c).debt u) (d:Nat) {j₀:Nat}
    (newFee:j₀*width u.n≤freshLimit c)
    (rackFee:j*width u.n≤2*((src c).board.old.length+2*(src c).board.new.length)):
    Gift.Restore.allowance u (hardMax u)+8484*u.n+154+Flag.charge a.tab c+rebaseFee a.tab u.n+
    precharge a.tab c+(repairBase a c j₀+Flag.Fresh.fullFee a.tab true c)+
    installedNumericFee a c (divisor a u.n) j+
      readyFee a.tab c+count c*loaderFee c (block a.tab u) (count c)≤budget a d u.n:=by
  have hn:=Nat.lt_of_lt_of_le en.legal.1 en.legal.2.1
  have fee:=transition en.legal en.reached (en.reenter busy).reached d (required a) 0 newFee rackFee
    (rectangular a hn)
  have cards:=carry_bound en.legal (en.reenter busy).reached
  have g:=inflate a d u.n
  have h₁:=overhead en.legal
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul] at g
  unfold carry at cards
  unfold unitCost at cards g h₁
  unfold contactFee at fee
  rw [Nat.mul_add (count c),Nat.mul_one] at fee
  unfold precharge
  omega

structure Holds (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (c:Cursor sc u)
    (prog front:List Code) (b z:Nat):Prop where
  start:fuel a.tab c front z≤highMark a d z prog.length u.n
  fuelOK:Small b (fuel a.tab c front z)
  headerOK:Small b (header a.tab+5)
  length:(sendBase a.tab front).length≤highMark a d z prog.length u.n
  fit:prog.length≤atSpool a d z prog.length u.n
  layout:highMark a d z prog.length u.n+2*Flag.Layout.allowance a.tab u.n+
    (20+99*physical u.n+count c*CardWords.fee (physical u.n))≤atSpool a d z prog.length u.n
  deckBudget:Small b (highMark a d z prog.length u.n+2*Flag.Layout.allowance a.tab u.n+
    ((13+99*physical u.n)+3+count c*CardWords.fee (physical u.n)))
  deckHigh:Small b (physical u.n+1)
  expand:∀j,j*width u.n≤freshLimit c →
    atSpool a d z prog.length u.n+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤
      reserveRoom a d z prog.length u.n
  endOK:Small b (reserveRoom a d z prog.length u.n)
  budgetOK:Small b (reserveRoom a d z prog.length u.n+
    boundConstant a.tab (divisor a u.n)*(u.n*u.n*width u.n))
  room:∀j,j*width u.n≤2*((src c).board.old.length+2*(src c).board.new.length) →
    let start₁:=contactStart a.tab c (reserveRoom a d z prog.length u.n+
      installedNumericFee a c (divisor a u.n) j)
    Small b start₁ ∧ Small b (visited a c (block a.tab u) start₁ 0)
  peakOK:Small b (peak a.tab u)
  rect:StencilRepeat.fee a (physical u.n)≤divisor a u.n*(u.n*u.n)

theorem fixed {dest:Nat} (hl:0<l)
    (en:Enabled a.tab sc u (contactAt c).x)
    (busy:0<(after c).debt u)
    (site:∃suffix,prog=Gift.Restore.visit a.tab front suffix)
    (suffix:prog=ramp a d (sendBase a.tab front) [.ordinary (.jump dest)] back)
    (room:Small b (margin a d z prog.length u.n)):
    Holds a d c prog front b z:=by
  obtain ⟨fit,span,head⟩:=apertureCap a hl en.legal room
  have ent:=entryLength site
  have end₁:=exitLength suffix
  have limit:=breakdown en busy d (j₀:=0) (by simp) (j:=0) (by simp)
  have lo:fuel a.tab c front z≤highMark a d z prog.length u.n:=by
    unfold fuel Gift.Restore.ceiling highMark
    omega
  have k:=((counts en.legal (en.reenter busy).reached).2.2.2.1)
  have end₂:Small b (reserveRoom a d z prog.length u.n):=fit.down (by omega)
  have m:Small b (atSpool a d z prog.length u.n):=end₂.down (by unfold reserveRoom;omega)
  have m₁:Small b (highMark a d z prog.length u.n):=m.down (by unfold atSpool;omega)
  have quota:highMark a d z prog.length u.n+2*Flag.Layout.allowance a.tab u.n+
      (20+99*physical u.n+count c*CardWords.fee (physical u.n))≤atSpool a d z prog.length u.n:=by
    unfold atSpool
    unfold precharge at limit
    omega
  refine ⟨lo,m₁.down lo,head,by unfold highMark;omega,by unfold atSpool highMark;omega,
      quota,m.down (by omega),span,?_,end₂,fit.down ?_,?_,fit.down (by omega),
      rectangular a (Nat.lt_of_lt_of_le en.legal.1 en.legal.2.1)⟩
  · intro i price
    have l₀:=breakdown en busy d price (j:=0) (by simp)
    unfold reserveRoom
    omega
  · unfold installedNumericFee at limit
    omega
  · intro i price start₁
    have l₀:=breakdown en busy d (j₀:=0) (by simp) price
    have e:=Nat.mul_le_mul_right (newRoom a u) k
    unfold start₁ contactStart
    constructor
    · exact fit.down (by omega)
    · unfold visited visitBudget
      rw [Nat.sub_zero,Nat.mul_add (count c)]
      exact fit.down (by omega)

#print axioms fixed

theorem transcript (hl:0<l)
    (en:Enabled a.tab sc u (contactAt c).x)
    (busy:0<(after c).debt u) (d z size:Nat)
    (price:j*width u.n≤2*((src c).board.old.length+2*(src c).board.new.length)):
    visited a c (block a.tab u)
      (contactStart a.tab c (reserveRoom a d z size u.n+installedNumericFee a c (divisor a u.n) j)) 0
      ≤margin a d z size u.n:=by
  have h:=ambient a (Nat.lt_of_lt_of_le en.legal.1 en.legal.2.1) hl d
  have l₀:=breakdown en busy d (j₀:=0) (by simp) price
  have k:=(counts en.legal (en.reenter busy).reached).2.2.2.1
  have e:=Nat.mul_le_mul_right (newRoom a u) k
  unfold visited visitBudget contactStart reserveRoom atSpool highMark margin
  rw [Nat.sub_zero,Nat.mul_add (count c)]
  omega
#print axioms transcript

#print axioms storage
#print axioms ambient
#print axioms finalRoom
#print axioms breakdown
end WordRAM.FieldCPU.ContactSeed.Invoice
