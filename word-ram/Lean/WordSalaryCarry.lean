import WordSalaryIndexed
import WordGaugeRetain
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)


namespace Carry
open WordOrbit.Packed (previous back priorAxis maskBack onReal)
open Signed (Tiny tipTag)
open ParityBud (ends)
open Reopen.Gauge.Heritage
open Reopen.Gauge.Word (pad delta lowCode)
variable {H : Harvest F P} {routes : Nat→List Nat}
    {l d : Nat} {c : Cursor sc u}

/-- Low words on a contact axis necessarily coincide with the compact tiny digits.
The argument uses a strict residue gap of 28; it is invalid at 16+16. -/
theorem restrict (tiny : Tiny sc u 12 X) (enc : Shadow sc (grand u) X α)
    (sz : Within (grand u+1) α 16) : Within (grand u+1) α 12 := by
  obtain ⟨f,tag,limit⟩:=tiny
  obtain ⟨z,eq,A,ha,hx⟩:=enc
  obtain ⟨B,hb,hy⟩:=lowCode (grand u) f
  have e := ParityPriceDigits.inject sc _ _ (Eq.trans (Eq.symm eq) tag)
  have goal (i : Nat) (lo : i<grand u+1) : A i=B i ∧ -12≤α i ∧ α i≤12 := by
    induction i with
    | zero=>
      have v := hx 0 (Nat.zero_le _)
      have w := hy 0 (Nat.zero_le _)
      have b := sz 0 lo
      have p : -12≤pad (grand u) f 0 ∧ pad (grand u) f 0≤12 := by
        unfold pad;split;exact limit 0;omega
      omega
    | succ i ih =>
      have prev := (ih (by omega)).1
      have h₀:=hx i (by omega)
      have h₁:=hy i (by omega)
      have h₂:=hx (i+1) (by omega)
      have h₃:=hy (i+1) (by omega)
      have f₀ := sz i (by omega)
      have f₁ := sz (i+1) lo
      have bound (j : Nat) : -12≤pad (grand u) f j ∧ pad (grand u) f j≤12 := by
        unfold pad;split;exact limit j;omega
      have := bound i;have := bound (i+1)
      omega
  exact fun i m=>(goal i m).2

theorem tight (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (mi : i∈axes x) : Tiny sc u 12 (x.book.p i) := by
  have ready:=en.reached.authorized.1
  have v:=Signed.reached en.big en.even en.legal en.reached
  have g : x.line.desk.meet=some (x.harvest.v,x.harvest.z) := a.contact.collision
  obtain ⟨⟨_,p₁,p₂⟩,sum,_⟩ := ready.state.mounted.st.armed.ready.live.found g
  have bank := Signed.saveAll ready.state.toRoundInvariant ⟨_,p₁⟩ ⟨_,p₂⟩ sum v
  rcases List.mem_append.mp (ready.state.mounted.st.rowOrder.mem_iff.mp mi) with real|dummy
  · exact (bank.real _ real).mono (by decide)
  obtain ⟨e,me,who⟩ := ParityTight.ends_iff.mp dummy
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp me
  have side : i=tip x.book k ∨ i=Reopen.bud x.book k := by
    unfold tip Reopen.bud;split <;>grind only
  obtain ⟨_,post⟩:=ready.state.toRoundInvariant.folios.indexed _ mk
  have top : Tiny sc u 4 (x.book.p (tip x.book k)) := tipTag post.fact
  rcases side with rfl|rfl
  · exact top.mono (by decide)
  have eq:=((Docket.originalContact a.contact).both mk).2.2
  change x.book.p (tip x.book k)+x.book.p (Reopen.bud x.book k)=x.book.q k at eq
  rw [show x.book.p (Reopen.bud x.book k)=x.book.q k+ -x.book.p (tip x.book k) by grind only]
  exact (bank.face _ mk).add top.neg

def index (u : Input F P) (i : Nat) := (i-span u)/2
def face (H : Harvest F P) (u : Input F P) (i : Nat) :=
  WordOrbit.Packed.old H (index u i)
def inside (H : Harvest F P) (u : Input F P) (i : Nat) :=
  (Compact.accounts (span u) (reserve H.board)).sets (index u i) i
def turns (H : Harvest F P) (i : Nat) :=
  decide (i∈H.board.R++H.board.Z)
def shiftedP (H : Harvest F P) (u : Input F P) (i : Nat) :=
  let p := H.ledger.p (previous H u i)
  if i<span u then if turns H i then -p else p
  else if inside H u i then p + Reopen.Gauge.Word.delta H (face H u i) else p - Reopen.Gauge.Word.delta H (face H u i)

theorem renewal (a : H.Restart sc u routes)
    (mi : i<span u+2*(reserve H.board).cs.length) :
    (Compact.accounts (span u) (reserve H.board)).p i=shiftedP H u i := by
  have idx := Compact.Indexed.station a.present.base a.present.even
  let W:=reserve H.board
  change W.p ((Compact.axis (span u) W).get i) = _
  unfold shiftedP;dsimp only
  by_cases real : i<span u
  · have m : i∈ends (graph u) := by
      rw [graph,PortController.fullLabels _ a.present.even]
      exact List.mem_range.mpr real
    rw [idx.fixedBack real,ite_eq_left real,onReal a real]
    by_cases sel : i∈H.board.R++H.board.Z
    · rw [turns,ite_eq_left (decide_eq_true sel)]
      change H.board.signed i=_
      exact a.contact.flipped sel
    rw [turns,ite_eq_right (by simp [sel])]
    exact untouchedRealContact a.contact m sel
  rw [ite_eq_right real]
  let j:=index u i
  have mj : j<W.cs.length := by unfold j index W;omega
  have mk:=idx.recoverCut mj
  let k:=face H u i
  have mem : k∈H.board.cs:=back a mj
  obtain ⟨l,r⟩:=idx.links mk
  rw [(Compact.cut W).encode] at l r
  let e := (Compact.axis (span u) W).get i
  have pos : i=span u+2*j ∨ i=span u+2*j+1 := by unfold j index;omega
  have side : e=(W.link k).1 ∨ e=(W.link k).2 := by
    unfold e
    rcases pos with h|h
    · rw [h,←l,(Compact.axis (span u) W).decode];exact .inl rfl
    rw [h,←r,(Compact.axis (span u) W).decode];exact .inr rfl
  have both := (Docket.vault a.contact.vault).both (k:=k) mk
  have tipOn : W.sets k (tip W k)=true := both.1
  have budOff : W.sets k (Reopen.bud W k)=false := both.2.1
  have split : e=tip W k ∨ e=Reopen.bud W k := by unfold tip Reopen.bud;split <;>grind only
  change W.p e = if W.sets k e then
    H.ledger.p (H.ledger.copied H.front.desk.vacant e)+Reopen.Gauge.Word.delta H k else
    H.ledger.p (H.ledger.copied H.front.desk.vacant e)-Reopen.Gauge.Word.delta H k
  rcases split with q|q
  · rw [q,ite_eq_left tipOn,sameTipContact a.contact mem]
    exact deltaTipContact a.contact mem
  rw [q,ite_eq_right (by rw [budOff];decide),copyBudContact a.contact mem]
  have eq:=deltaBudContact a.contact mem
  unfold W Reopen.Gauge.Word.delta;grind only

def updated (H : Harvest F P) (u : Input F P) (i : Nat) (α : Nat→Int) (l : Nat) :=
  if i<span u then if turns H i then -α l else α l
  else
    let z := pad (grand u) (H.shiftDigits (face H u i)) l
    if inside H u i then α l + (z+z) else α l - (z+z)

theorem transfer (a : H.Restart sc u routes)
    (mi : i<span u+2*(reserve H.board).cs.length)
    (p : Shadow sc (grand u) (H.ledger.p (previous H u i)) α)
    (lim : Within (grand u+1) α 12) :
    Shadow sc (grand u) ((Compact.accounts (span u) (reserve H.board)).p i) (updated H u i α) ∧
    Within (grand u+1) (updated H u i α) 16 := by
  rw [renewal a mi]
  unfold updated shiftedP
  dsimp only
  by_cases real : i<span u
  · simp only [ite_eq_left real]
    by_cases e : turns H i=true
    · simp only [ite_eq_left e]
      refine ⟨?_,fun k mk=>by have :=lim k mk;dsimp only;omega⟩
      obtain ⟨z,eq,f⟩:=p
      refine ⟨-z,?_,f.neg⟩
      rw [show -H.ledger.p (previous H u i) + -H.ledger.p (previous H u i) =
        -(H.ledger.p (previous H u i)+H.ledger.p (previous H u i)) by grind only]
      exact ParityPriceRead.neg sc eq
    simp only [ite_eq_right e]
    exact ⟨p,fun k mk=>by have :=lim k mk;dsimp only;omega⟩
  simp only [ite_eq_right real]
  have k : face H u i∈H.board.cs := back a (by unfold index;omega)
  have v := Reopen.Gauge.Word.shift a.contact k
  constructor
  · by_cases on : inside H u i=true
    · simp only [ite_eq_left on]
      obtain ⟨z,eq,f⟩ := p
      obtain ⟨w,eq',g⟩ := v.shadow
      refine ⟨z+w,?_,f.add g⟩
      rw [show ∀ X Y:Lex P,X+Y+(X+Y)=X+X+(Y+Y) from fun _ _=> by grind only]
      exact ParityPriceRead.add sc eq eq'
    simp only [ite_eq_right on]
    exact p.minus v.shadow
  intro l ml
  have lim₀:=lim _ ml
  have lim₁:=v.1 l
  unfold pad
  split <;>dsimp only <;>split <;>omega

def before (h : Mem b) (dir : Nat→Nat) (H : Harvest F P) (u : Input F P) (i : Nat) :=
  get h .gram 0 (dir (previous H u i))

theorem digits (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (src : InputAt sc (grand u) x h dir r 0)
    (mi : i<span u+2*(reserve x.harvest.board).cs.length) :
    let z:=updated x.harvest u i (before h dir x.harvest u i)
    Shadow sc (grand u) ((x.reenter sc u).book.p i) z ∧ Within (grand u+1) z 16 := by
  have live:=priorAxis a mi
  have old:=(src.base _ live).2
  have p := old.physical.1
  have sz : Within (grand u+1) (before h dir x.harvest u i) 16 := by
    obtain ⟨_,w,_⟩:=old.present
    intro j mj
    rw [before,w.read _ mj];exact w.bound _ mj
  exact transfer a mi p (restrict (tight en a live) p sz)

#print axioms digits
end Carry
end Salary
end WordRAM.Native.Low32

