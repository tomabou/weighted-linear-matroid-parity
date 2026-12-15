import WordCPUUnique
import WordSourceAll

/-!
Conditional source-to-CPU composition on actual WordRelative.Source journals.
Neither the journal, its clocks nor the amortized potential are CPU inputs.
A local event has to produce a nonempty execution segment of the very same
finite program, with its exact instruction count. The relation linking
program states to sheets is for proofs only.
-/
namespace WordRAM.Native
open Lean.Grind Ordinary ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4500

variable {F P : Type} {b f : Nat}

def reveal (answer : Option (Stream b)) : Answer :=
  answer.map (·.map (fun (i,j) => (i.val,j.val)))

def blank (b : Nat) : File b :=
  ⟨fun _ _ _ _ => word b 0,fun _ _ _ _ => word b 0,fun _ => word b 0⟩

def cold [Zero F] (C : Codec F f) (I : InputROM b f) : Machine b f :=
  ⟨⟨idx b 0,fun x => if x.val=0 then I.data.m else if x.val=1 then I.data.g else idx b 0,
     fun _ => C.enc 0,[]⟩,blank b⟩

/-- All numeric input weights outside the legal input range are erased. -/
def rom (b : Nat) (C : Codec F f) (u : Input F P) (weights : Nat → Int) : InputROM b f :=
  ⟨image b C u,fun i => word b (if i.val < u.g then weights i.val else 0)⟩

def eventSlots (v : Invoice F P) :=
  1+v.patch.tick+v.patch.hide.length+v.tick.units.length+v.tick.children.length

def slots (ls : List (Invoice F P)) :=
  ls.length+clocks ls+covered ls+exposed ls+marked ls

theorem slots_cons (v : Invoice F P) (ls : List (Invoice F P)) :
    slots (v::ls) = eventSlots v + slots ls := by
  simp only [slots,eventSlots,clocks,covered,exposed,marked,List.map_cons,List.flatMap_cons,
    List.length_cons,List.sum_cons,List.length_append]
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {C : Codec F f} {I : InputROM b f}
  {prog : List Code} {rate renew : Nat} {x y z : Sheet F P}
  {D E : PortLedger.Record} {a : Ready sc u x}
  {bs : List Bill} {ts : List (WordAudit.Tick F P)} {ls : List (Invoice F P)}
  {c : Cursor sc u} {j : List (List (Invoice F P))} {ans : Answer}

/-- These are the remaining local simulation obligations. No arbitrary
function appears in the machine's instruction, memory, or branch semantics.
The potential is nonnegative, may amortize a burst across many events, and
is charged at entry rather than supplied as an initial credit. -/
structure Link (C : Codec F f) (I : InputROM b f) (prog : List Code)
    (sc : Scalars P) (u : Input F P) (rate renew : Nat) where
  atSheet : Sheet F P → Machine b f → Prop
  bank : Sheet F P → Machine b f → Nat
  tick : ∀ {x : Sheet F P} {a : Ready sc u x} {D : PortLedger.Record}
      {y : Sheet F P} {E : PortLedger.Record} {g : Bill}
      {r : WordAudit.Tick F P} {m : Slip} {δ : Lex P},
      Tracked u x D → 0 < x.debt u → Safe sc u x →
      a.step = some y → Debit a D y E g →
      WordAudit.Issued u x g D E r → Actual sc u x y g m →
      reward D + 2*m.hide.length ≤ reward E → Flux x y g δ →
      ∀ s, atSheet x s → ∃ t p, Run C I prog s (.step t) p ∧ atSheet y t ∧
        p + bank y t ≤ bank x s + rate * eventSlots (⟨m,r,δ⟩ : Invoice F P)
  restart : ∀ (c : Cursor sc u) {ls : List (Invoice F P)},
      Phase c ls → 0 < (after c).debt u → ∀ s, atSheet (contactAt c).x s →
      ∃ t p, Run C I prog s (.step t) p ∧ atSheet (after c) t ∧
        p + bank (after c) t ≤ bank (contactAt c).x s + renew
  harvest : ∀ (c : Cursor sc u) {ls : List (Invoice F P)},
      Phase c ls → (after c).debt u = 0 → ∀ s, atSheet (contactAt c).x s →
      ∃ o p, Run C I prog s (.finish o) p ∧
        reveal o = (contactAt c).x.harvest.result sc u ∧
        p ≤ bank (contactAt c).x s + renew

variable (L : Link C I prog sc u rate renew)

theorem Link.chain (ch : Chain a D y E bs ts ls)
    (tr : Tracked u x D) (busy : 0 < x.debt u) (safe : Safe sc u x)
    (s : Machine b f) (rep : L.atSheet x s) :
    ∃ t p, ((t=s ∧ p=0) ∨ Run C I prog s (.step t) p) ∧ L.atSheet y t ∧
      p + L.bank y t ≤ L.bank x s + rate * slots ls := by
  induction ch generalizing s with
  | stop _ _ =>
    exact ⟨s,0,.inl ⟨rfl,rfl⟩,rep,by simp [slots,clocks,covered,exposed,marked]⟩
  | @cons x a D y z E G g bs r ts m ls δ step paid issue act fee flux _ ih =>
    obtain ⟨t,p,op,hp,fee1⟩ := L.tick tr busy safe step paid issue act fee flux s rep
    have live : 0 < y.debt u := by unfold Sheet.debt; rw [paid.basis]; exact busy
    obtain ⟨v,q,rest,done,fee2⟩ := ih paid.next live (safe.event paid.event) t hp
    rw [slots_cons,Nat.mul_add]
    refine ⟨v,p+q,.inr ?_,done,by omega⟩
    rcases rest with ⟨rfl,rfl⟩ | next
    · exact op
    exact op.append next

theorem Link.phase (ph : Phase c ls) (s : Machine b f) (rep : L.atSheet c.x s) :
    ∃ t p, ((t=s ∧ p=0) ∨ Run C I prog s (.step t) p) ∧ L.atSheet (contactAt c).x t ∧
      p + L.bank (contactAt c).x t ≤ L.bank c.x s + rate*(76*grand u) := by
  obtain ⟨_,_,_,_,tr,ch⟩ := ph.trace
  obtain ⟨t,p,path,hp,fee⟩ := L.chain ch tr c.busy ph.ready s rep
  have count : slots ls ≤ 76*grand u := by
    have h := ph.bound
    unfold slots
    omega
  exact ⟨t,p,path,hp,Nat.le_trans fee (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _)⟩

theorem Link.journal (trail : Journal c j ans) (s : Machine b f) (rep : L.atSheet c.x s) :
    ∃ o p, Run C I prog s (.finish o) p ∧ reveal o = ans ∧
      p ≤ L.bank c.x s + j.length*(rate*(76*grand u)+renew) := by
  induction trail generalizing s with
  | @endAt c ls ph stop =>
    obtain ⟨t,p,path,ht,fee⟩ := L.phase ph s rep
    obtain ⟨o,q,last,ans,cost⟩ := L.harvest c ph stop t ht
    refine ⟨o,p+q,?_,ans,?_⟩
    · rcases path with ⟨rfl,rfl⟩ | pre
      · rw [Nat.zero_add]; exact last
      exact pre.append last
    simp only [List.length_cons,List.length_nil]
    omega
  | @moreAt c ls js ans ph busy _ ih =>
    obtain ⟨t,p,path,ht,fee⟩ := L.phase ph s rep
    obtain ⟨v,q,reset,hv,cost⟩ := L.restart c ph busy t ht
    obtain ⟨o,k,rest,done,limit⟩ := ih v hv
    change k ≤ L.bank (after c) v + js.length*(rate*(76*grand u)+renew) at limit
    refine ⟨o,p+(q+k),?_,done,?_⟩
    · rcases path with ⟨rfl,rfl⟩ | pre
      · rw [Nat.zero_add]; exact reset.append rest
      exact pre.append (reset.append rest)
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem Link.solve {n start : Nat} (safe : Safe sc u c.x) (cnt : c.x.debt u = 2*(n+1))
    (booted : ∃ s p, Run C I prog (cold C I) (.step s) p ∧ L.atSheet c.x s ∧
      p + L.bank c.x s ≤ start) :
    ∃ o p, Run C I prog (cold C I) (.finish o) p ∧ reveal o = Source.solve n c cnt ∧
      u.right (reveal o) ∧ p ≤ start + (n+1)*(rate*(76*grand u)+renew) := by
  obtain ⟨s,p,boot,rep,fee⟩ := booted
  obtain ⟨correct,tx,trail,len,_⟩ := solve_correct safe cnt
  obtain ⟨o,q,go,done,cost⟩ := L.journal trail s rep
  rw [len] at cost
  exact ⟨o,p+q,boot.append go,done,done.symm ▸ correct,by omega⟩

/-- No native initial register, expression table or price witness is part
of input. The remaining startup obligations must be paid out of start. -/
structure Entry (L : Link C I prog sc u rate renew) (T : TensorBlocks.Table) (start : Nat) : Prop where
  empty : u.m = 0 → ∃ p, Run C I prog (cold C I) (.finish (some [])) p ∧ p ≤ start
  odd : u.m%2 = 1 → ∃ p, Run C I prog (cold C I) (.finish none) p ∧ p ≤ start
  pair : u.m = 2 → ∃ o p, Run C I prog (cold C I) (.finish o) p ∧ reveal o = two sc u ∧ p ≤ start
  large : 4 ≤ u.m → u.m%2 = 0 → ∀ ok : Good T sc u (boot T sc u),
    ∃ s p, Run C I prog (cold C I) (.step s) p ∧ L.atSheet (seed ok).x s ∧
      p + L.bank (seed ok).x s ≤ start

theorem Link.all {T : TensorBlocks.Table} {start : Nat} (full : Full u)
    (enter : Entry L T start) :
    ∃ o p, Run C I prog (cold C I) (.finish o) p ∧ reveal o = Source.dispatch T sc u full ∧
      u.right (reveal o) ∧ p ≤ start + (u.m/2-1)*(rate*(76*grand u)+renew) := by
  have aux (a : Answer) (bill : BillOf T sc u a) :
      ∃ o p, Run C I prog (cold C I) (.finish o) p ∧ reveal o = a ∧
        p ≤ start + (u.m/2-1)*(rate*(76*grand u)+renew) := by
    cases bill with
    | empty h =>
      obtain ⟨p,run,hp⟩ := enter.empty h
      exact ⟨_,_,run,rfl,Nat.le_trans hp (Nat.le_add_right _ _)⟩
    | odd h =>
      obtain ⟨p,run,hp⟩ := enter.odd h
      exact ⟨_,_,run,rfl,Nat.le_trans hp (Nat.le_add_right _ _)⟩
    | pair h _ =>
      obtain ⟨o,p,run,eq,hp⟩ := enter.pair h
      exact ⟨_,_,run,eq,Nat.le_trans hp (Nat.le_add_right _ _)⟩
    | full big even _ ok tx n trail len num _ _ _ _ _ =>
      obtain ⟨s,t,run,rep,fee⟩ := enter.large big even ok
      obtain ⟨o,p,rest,eq,hp⟩ := L.journal trail s rep
      rw [show tx.length = u.m/2-1 by omega] at hp
      exact ⟨_,_,run.append rest,eq,by omega⟩
  obtain ⟨ok,bill⟩ := Source.allInputs T sc u full
  obtain ⟨o,p,run,eq,hp⟩ := aux _ bill
  exact ⟨_,_,run,eq,eq.symm ▸ ok,hp⟩

/- The only numeric input at a weight port is an integer fitting one word.
This exposes the concrete input contract separately from the simulation. -/
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem weight_read (C : Codec F f) (u : Input F P) (weights : Nat → Int)
    (cap : Small b u.g) (fit : ∀ i < u.g, Fits b (weights i))
    {i : Nat} (hi : i < u.g) :
    ((rom b C u weights).weights (idx b i)).val = weights i := by
  simp only [rom,idx_eq (cap.down (Nat.le_of_lt hi)),ite_eq_left hi,decode (fit i hi)]

#print axioms Link.all
#print axioms Link.chain
#print axioms Link.journal
#print axioms Link.solve
end WordRAM.Native
