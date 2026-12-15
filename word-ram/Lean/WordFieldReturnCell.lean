import WordFieldReturnScatter
import WordAuditPairMixed
namespace WordAudit.Pairs.Scatter
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open Reopen (cabin cabin_iff)
open WordRAM.Native.Low32.Chrono.Tint (number)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit dir)
open WordRAM.Native.Low32.Chrono.Tint (Reads load iteE)
open WordAudit.Nest (Tabs Output)
open Build (at8 onChild pickLive Gets)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g p d₀ n q:Nat} {e e₁:Expr} {v:Int}
variable {w:Books P} {js:List Nat} {rot:Bool}

open Chrono.Tint
variable {A:List Nat} {B:Bool} {S:Frontline F P} {L:List Nat}

def chosen (rot:Bool):Expr:=.test (loopE (axis rot)) (Ingest.inc .outer) (loopE (axis rot))

theorem choose (tab:Table h N u w js) (c:Const ρ)
    (frm:Build.Frame h a') (st:atReg ρ .outer d₀) (key:atReg ρ .terms (grand u))
    (lt:ix d₀ rot<N):
    ∃q,Eval a' ρ (chosen rot) (code u w js.reverse (ix d₀ rot)+1:Nat) q ∧ q≤150+2400*js.length:=by
  obtain ⟨q,ev,le⟩:=scan tab c frm st key lt
  have sm:Small b (d₀+1):=tab.high.down (by unfold ix at lt;omega)
  have same: ix d₀ rot / 2=d₀:=by cases rot<;>simp [ix]<;>omega
  unfold rank at ev
  unfold code
  cases f:js.reverse.find? (fun j=>cabin w j (ix d₀ rot)) with
  | none=>
    rw [f] at ev
    change Eval a' ρ (loopE (axis rot)) 0 q at ev
    rw [same]
    exact ⟨_,.yes ev (Ingest.Const.incAt c _ st sm),by omega⟩
  | some j=>
    rw [f] at ev
    change Eval a' ρ (loopE (axis rot)) (grand u+j+1:Nat) q at ev
    exact ⟨_,.no ev (by omega) ev,by omega⟩

def reply (rot:Bool):Expr:=.test (at8 3 (axis rot)) .zero
    (.test (covered (.reg .old) (axis rot)) (at8 0 (axis rot)) (.add (.reg .blocks) (chosen rot)))

def goal (u:Input F P) (x:Sheet F P) (k g:Nat) (L:List Nat) (i:Nat):Nat:=
  if i∈L then
    if x.book.sets k i then g+(qtile u x k).key i+1 else number x.pre.line.desk i
  else 0

structure Formula (M:Mem b) (N:Nat) (u:Input F P) (x:Sheet F P) (k g:Nat)
    (t:WordAudit.Tick F P) (L:List Nat):Prop where
  base:Table M N u x.book t.children.reverse
  live:Chrono.Present M N L
  absent:x.book.tip k∉L
  current:Chrono.tracks M 0 N (Reply.mixed (qtile u x k) g x.pre.line)
  room:∀i<N,Small b (goal u x k g L i)
structure Params (ρ:Env b) (u:Input F P) (N g k:Nat):Prop extends Const ρ where
  base:atReg ρ .blocks g
  key:atReg ρ .terms (grand u)
  loss:atReg ρ .old k
  lim:atReg ρ .tj N

theorem reads (v:Formula M N u x k g t L) (c:Params ρ u N g k)
    (r:Realized sc u x k t) (frm:Build.Frame M a') (st:atReg ρ .outer d₀) (lt:ix d₀ rot<N)
    (old:get a' .gram 8 0 (ix d₀ rot)=get M .gram 8 0 (ix d₀ rot)):
    ∃q,Eval a' ρ (reply rot) (goal u x k g L (ix d₀ rot)) q ∧ q≤280+2400*t.children.length:=by
  let i:=ix d₀ rot
  have addr:Gets M ρ (axis rot) i:=address c.toConst st (c.lim.small.down (Nat.le_of_lt lt))
  have l:load (axis rot)≤5:=by cases rot<;>decide
  have a:=addr.lane c.toConst (by decide) (by decide) (v.live _ lt) a' frm
  obtain ⟨_,act,bnd⟩:=a
  have l₁:load (at8 3 (axis rot))≤30:=by cases rot<;>decide
  unfold goal
  by_cases live:i∈L
  · rw [ite_eq_left live] at act ⊢
    obtain ⟨_,mask,mx⟩:=shade c.toConst v.base.tabs r.sites.mem lt c.lim.small
      (.register c.loss) addr a' frm
    have l₂:load (covered (.reg .old) (axis rot))≤30:=by cases rot<;>decide
    by_cases on:x.book.sets k i=true
    · have bound:=v.room _ lt
      rw [goal,ite_eq_left live,ite_eq_left on,Nat.add_assoc] at bound
      rw [ite_eq_left on,Nat.add_assoc,Int.natCast_add]
      obtain ⟨_,match₀,ml⟩:=choose v.base c.toConst frm st c.key lt
      have nt:i≠x.book.tip k:=fun eq=>v.absent (eq ▸ live)
      rw [List.reverse_reverse,price r on nt] at match₀
      rw [List.length_reverse] at ml
      rw [on] at mask
      exact ⟨_,.no act (by decide) (.no mask (by decide)
        (.add (var_read c.base) match₀ (by rw [←Int.natCast_add];exact nat_fits bound))),by omega⟩
    have no:i∉(Q).ports:=fun mi=>on (r.sites.door.reach _ (BoardWalk.Tiles.listed.mp mi).1).2
    have value:=v.current _ lt
    rw [Reply.mixed,ite_eq_right (fun z=>no z.1)] at value
    rw [ite_eq_right on,←value,←old]
    obtain ⟨_,val,n⟩:=addr a' frm
    rw [show x.book.sets k i=false from Bool.eq_false_iff.mpr on] at mask
    exact ⟨_,.no act (by decide) (.yes mask (.load (c.literal _ (by decide)) zero_read val)),by norm_num;omega⟩
  rw [ite_eq_right live] at act ⊢
  exact ⟨_,.yes act zero_read,by omega⟩
#print axioms reads
end WordAudit.Pairs.Scatter

namespace WordAudit.Pairs.Scatter
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open Reopen (cabin cabin_iff)
open WordRAM.Native.Low32.Chrono.Tint (number)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit dir)
open WordRAM.Native.Low32.Chrono.Tint (Reads load iteE)
open WordAudit.Nest (Tabs Output)
open Build (at8 onChild pickLive Gets)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g p d₀ n q:Nat} {e e₁:Expr} {v:Int}
variable {w:Books P} {js:List Nat} {rot:Bool}

open Chrono.Tint
variable {A:List Nat} {B:Bool} {S:Frontline F P} {L:List Nat}

def point (B:Bool):Cmd:=.store .gram (lit 8) .zero (axis B) (reply B)
def both:Cmd:=.both (point false) (point true)
def repair:Cmd:=.loop .outer (.quot (.reg .tj) (lit 2)) both

def rate (m:Nat):=310+2400*m

structure Partial (M h:Mem b) (N n:Nat) (F:Nat→Nat):Prop where
  frame:Chrono.Frame M h 8 0
  low:Chrono.tracks h 0 n F
  high:∀i<N,n≤i→get h .gram 8 0 i=get M .gram 8 0 i

theorem paint (v:Formula M N u x k g t L) (c:Params ρ u N g k)
    (r:Realized sc u x k t) (st:atReg ρ .outer d₀) (lt:ix d₀ rot<N)
    (prev:Partial M h N (ix d₀ rot) (goal u x k g L)):
    ∃y n,Exec h ρ (point rot) y n ∧ n≤rate t.children.length ∧
      Partial M y N (ix d₀ rot+1) (goal u x k g L):=by
  let i:=ix d₀ rot
  have sm:=c.lim.small.down (Nat.le_of_lt lt)
  have s₈:Small b 8:=c.space.down (by decide)
  have fr:Build.Frame M h:=⟨prev.frame.other,fun _ s _ v q=>prev.frame.gr _ s _ v (by omega)⟩
  obtain ⟨_,a,l⟩:=address c.toConst st sm h (Build.Frame.refl h)
  have h₁:load (axis rot)≤5:=by cases rot<;>decide
  obtain ⟨_,z,fee⟩:=reads v c r fr st lt (prev.high _ lt (Nat.le_refl _))
  refine ⟨_,_,.store (c.literal _ (by decide)) zero_read a z,by unfold rate;norm_num;omega,
    prev.frame.put _ _,?_,?_⟩
  · intro j le
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with past|rfl
    · rw [read_put _ _ _ s₈ small_zero (c.lim.small.down (by omega))
          _ _ _ (nat_fits (v.room _ lt)),ite_eq_right (by simp [Nat.ne_of_lt past])]
      exact prev.low _ past
    exact WordRAM.written s₈ small_zero sm (nat_fits (v.room _ lt))
  intro j mj ge
  rw [read_put _ _ _ s₈ small_zero (c.lim.small.down (Nat.le_of_lt mj))
      _ _ _ (nat_fits (v.room _ lt)),ite_eq_right (by simp [Nat.ne_of_gt (show j>ix d₀ rot from ge)])]
  exact prev.high _ mj (by omega)

theorem paired (v:Formula M N u x k g t L) (c:Params ρ u N g k)
    (r:Realized sc u x k t) (st:atReg ρ .outer d₀) (lt:2*d₀+2≤N)
    (prev:Partial M h N (2*d₀) (goal u x k g L)):
    ∃y n,Exec h ρ both y n ∧ n≤2*rate t.children.length+1 ∧
      Partial M y N (2*(d₀+1)) (goal u x k g L):=by
  have eq:ix d₀ false=2*d₀:=by simp [ix];omega
  have eq':ix d₀ true=ix d₀ false+1:=rfl
  rw [←eq] at prev
  obtain ⟨_,_,a,l,w⟩:=paint v c r st (by omega) prev
  rw [←eq'] at w
  obtain ⟨_,_,z,m,d⟩:=paint v c r st (by omega) w
  rw [show 2*(d₀+1)=ix d₀ true+1 by omega]
  exact ⟨_,_,.both a z,by omega,d⟩

theorem native (v:Formula M (2*n) u x k g t L) (c:Params ρ u (2*n) g k)
    (r:Realized sc u x k t):
    ∃y p,Exec M ρ repair y p ∧ p≤10+n*(2*rate t.children.length+4) ∧
      Chrono.Frame M y 8 0 ∧ Chrono.tracks y 0 (2*n) (goal u x k g L):=by
  have loop (d:Nat) (le:d≤n):
      ∃y p,Steps M ρ .outer both d y p ∧ p≤1+(2*rate t.children.length+4)*d ∧
        Partial M y (2*n) (2*d) (goal u x k g L):=by
    induction d with
    | zero=>exact ⟨_,_,.start,by omega,.id,fun _ m=>by omega,fun _ _ _=>rfl⟩
    | succ d ih=>
      obtain ⟨_,_,pre,l,prev⟩:=ih (by omega)
      have sm:Small b d:=c.lim.small.down (by omega)
      have cfg:Params (bind ρ .outer d) u (2*n) g k:=⟨⟨c.one,c.neg,c.space⟩,c.base,c.key,c.loss,c.lim⟩
      obtain ⟨_,_,a,l',p⟩:=paired v cfg r (one_bound sm) (by omega) prev
      exact ⟨_,_,.step pre sm a,by rw [Nat.mul_succ];omega,p⟩
  have m:Eval M ρ (.quot (.reg .tj) (lit 2)) n 7:=
    .quot (var_read c.lim) (c.literal 2 (by decide)) (by decide) (by push_cast;ring)
      (nat_fits (c.lim.small.down (by omega)))
  obtain ⟨_,_,e,l,h⟩:=loop n (Nat.le_refl _)
  rw [Nat.mul_comm n]
  exact ⟨_,_,.loop m e,by omega,h.frame,h.low⟩
#print axioms native
end WordAudit.Pairs.Scatter
