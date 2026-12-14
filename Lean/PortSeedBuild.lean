import PortSeedEnd
import PortSeedRestore
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Bundle all old matching address passes and crossing-card writes
behind one physical command. The only extra mutation outside the two
queue banks and the seven-word deck is the restored-walk endpoint. -/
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
variable {Z T U W : Nat}

structure Plan (t : Table) (u : Input F P) (P₀ M A J : Nat) (x : Ctrl F P)
    (ps : List (Gate Nat)) : Prop where
  gap : Gap t u M A x
  bot : key t u.n+2≤P₀
  rest : P₀+physical u.n≤M
  bank : M+physical u.n≤control t u.n
  start : control t u.n+14≤J
  stop : J+7*ps.length<A
  control : Control x (PortGauge.Reroll.control t u.n) J (J+7*ps.length) M P₀
  raw : blanks (physical u.n) M A (J+7*ps.length) x J ps
  sentinel : x.index (J+7*ps.length)=J

structure Seal (t : Table) (u : Input F P) (P₀ M J E : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀k,(k<11 ∨ 49≤k) → (k<key t u.n ∨ key t u.n+2≤k) →
    (k<P₀ ∨ M+physical u.n≤k) → k≠control t u.n+13 → (k<J ∨ E≤k) → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Done (t : Table) (u : Input F P) (P₀ M J : Nat) (x y : Ctrl F P)
    (ps : List (Gate Nat)) (xs : Pairs) : Prop extends Seal t u P₀ M J (J+7*ps.length) x y where
  rewind : y.index (J+7*ps.length)=J
  saved : Saved t u y J (J+7*ps.length)
  data : words (tape y) P₀ xs
  endWord : y.index (control t u.n+13)=P₀+2*xs.length

def command (t : Table) := (read t ;;ₚ walk) ;;ₚ restore
def total (N L d : Nat) := readFee N L+cost N d+(1+streamFee N L)

theorem bound (hn : 0<N) (L d : Nat) : total N L d ≤ 200*((L+1)*N)+200*(d*N) := by
  have a : L≤L*N := Nat.le_mul_of_pos_right _ hn
  have b : d≤d*N := Nat.le_mul_of_pos_right _ hn
  unfold total readFee cost streamFee
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,
    Nat.mul_left_comm L 8 N,Nat.mul_left_comm d 31 N]
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem Seal.input (f : Seal t u P₀ M J (J+7*ps.length) x y) (p : Plan t u P₀ M A J x ps)
    (liv : Live t u s x) (saved : Saved t u y J (J+7*ps.length))
    (ready : cards (physical u.n) M A y a m J ps)
    (free : Vacant (eval s) ps) : InputState t u s M A J y a m ps := by
  have hi := p.stop
  have lo := p.start
  have left := p.bot
  have bank := p.bank
  have rest := p.rest
  have top := p.gap.top
  have h := StencilPivotWindow.ceiling t
  have bot := PortGauge.Deck.floor t u.n
  have w := PortGauge.Deck.span t u.n
  have eq : y.index (header t+1)=x.index (header t+1) :=
    f.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨p.gap.lo,p.gap.hi,by rw [eq];exact top⟩,
    StencilPivotWindow.keep liv ?_ (fun i _=>congrFun f.field i),saved,ready,free⟩
  intro i e
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at e
  exact f.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem buildRun (sc : Scalars P) (p : Plan t u P₀ M A J x ps) (live : Live t u s x)
    (a₀ : Saved t u x (P₀+3*xs.length) (P₀+5*xs.length))
    (data : words (tape x) (P₀+3*xs.length) xs)
    (bounded : ∀e∈xs,e.1<physical u.n ∧ e.2<physical u.n)
    (short : 2*xs.length≤physical u.n) (sel : Chosen a m ps xs)
    (free : Vacant (eval s) ps) :
    ∃ y, Runs sc u (command t) x y (total (physical u.n) xs.length ps.length) ∧
      Done t u P₀ M J x y ps xs ∧ InputState t u s M A J y a m ps := by
  have bot := PortGauge.Deck.floor t u.n
  have lo := p.bot
  have bank := p.bank
  have rest := p.rest
  have hi := p.start
  obtain ⟨v,b,l,saved,h,vend,keep⟩ := readRun sc a₀ live.live.factors.dim p.control lo (by omega)
    bank hi data bounded
  obtain ⟨w,r,f,d,c⟩ := walkRun sc u h (p.raw.keep
    (fun k a=>l.keep k (by omega) (by omega) (by omega))) sel (by omega) rfl
  obtain ⟨y,z,g,raw⟩ := restoreRun sc u d
  have stamp (k : Nat) (a : k<11 ∨ 49≤k) (b : k<P₀ ∨ M+physical u.n≤k)
      (e : k<J ∨ J+7*ps.length≤k) : y.index k=v.index k := (g.keep _ (by omega) (by omega)).trans
        (f.keep _ (by omega) (by omega) e)
  have safe : Seal t u P₀ M J (J+7*ps.length) x y := by
    refine ⟨?_,g.field.trans (f.field.trans l.field),g.val.trans (f.val.trans l.val),
      g.res.trans (f.res.trans l.res)⟩
    intro k a b q w j
    refine (stamp k a q j).trans ?_
    by_cases e : k<P₀ ∨ control t u.n+14≤k
    · exact l.keep k a b e
    exact keep k (by omega) (by omega)
  have save : Saved t u y J (J+7*ps.length) :=
    ⟨(stamp _ (by omega) (by omega) (by omega)).trans saved.cursor,
      (stamp _ (by omega) (by omega) (by omega)).trans saved.stop⟩
  have cards' : cards (physical u.n) M A y a m J ps :=
    c.move ⟨fun k a _=>g.keep k (by omega) (by omega),g.val⟩
  exact ⟨y,(b.seq r).seq z,⟨safe,(safe.keep _ (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans p.sentinel,save,raw,
    (stamp _ (by omega) (by omega) (by omega)).trans vend⟩,safe.input p live save cards' free⟩

#print axioms bound
#print axioms buildRun
end Seed
end PortTwin
