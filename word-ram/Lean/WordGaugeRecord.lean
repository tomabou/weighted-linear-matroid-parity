import WordGaugeSnapshot
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Record
open Ordinary WordRelative.Source WordOrbit.Stamp.Snapshot
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {rd : Ready sc u x} {D E : PortLedger.Record} {bill : Bill}

def Cell (h : Mem b) (R : Nat→List Nat) (k i : Nat) :=
  get h .gram 15 k (dir i)=bit (decide (i∈R k))

def Data (h : Mem b) (N : Nat) (x : Sheet F P) :=
  ∀k∈x.book.cs, ∀i<N,Cell h x.routes k i

def Plus (h : Mem b) (N : Nat) (x : Sheet F P) (k : Nat) :=
  ∀i<N,x.book.sets k i=true→
    get h .gram 8 15 i=bit (decide (x.line.desk.s.g.role i=.plus))

theorem start (ok : Good T sc u (boot T sc u)) : Data h N (seed ok).x := by
  intro k m
  change k∈([] : List Nat) at m
  contradiction

def cmd := Cmd.loop .inner (.reg .terms) (.store .gram (lit 15) (.reg .ti) (inc .inner)
  (.mul (.load .gram (lit 7) (.reg .ti) (inc .inner)) (readAt 15)))

theorem row (c : Const ρ) (len : atReg ρ .terms N) (ck : atReg ρ .ti k)
    (idx : Index h N y.book) (mk : k∈y.book.cs) (pl : Plus h N y k)
    (which : ∀i,i∈y.routes k ↔ y.book.sets k i=true ∧ y.line.desk.s.g.role i=.plus) :
    ∃out,Exec h ρ cmd out (4+N*(31+1+3+((15+1+3+1)+(17+31+1+1)+1)+1+3)) ∧
      Frame h out 15 k ∧ ∀i<N,Cell out y.routes k i := by
  apply GaugeClass.loop len (fun j z=>Frame h z 15 k ∧ ∀i<j,Cell z y.routes k i)
    ⟨.id,fun _ l=>by omega⟩
  rintro i m z ⟨fr,pr⟩
  let σ:=bind ρ .inner i
  have c₀ : Const σ:=⟨c.one,c.neg,c.space⟩
  have si : atReg σ .inner i:=one_bound (len.small.down (by omega))
  have sk : atReg σ .ti k:=ck
  have up:=Ingest.Const.incAt (h:=z) c₀ _ si (len.small.down m)
  have a := Eval.load (a:=.gram) (c₀.literal (h:=z) (7:Nat) (by decide)) (var_read sk) up
  have d := Eval.load (a:=.gram) (c₀.literal (h:=z) (8:Nat) (by decide))
    (c₀.literal (15:Nat) (by decide)) (var_read si)
  rw [fr.gr _ (c.space.down (by decide)) _ ck.small (.inl (by decide)),show get h .gram 7 k (i+1)=_ from idx.bits k mk i m] at a
  rw [fr.gr _ (c.space.down (by decide)) _ (c.space.down (by decide)) (.inl (by decide))] at d
  have eq : bit (y.book.sets k i)*get h .gram 8 15 i=bit (decide (i∈y.routes k)):=by
    by_cases e : y.book.sets k i=true
    · simp [pl i m e,which,e,bit]
    simp [which,e,bit]
  have vf : Fits b (bit (decide (i∈y.routes k))):=by unfold bit;split <;> exact c₀.fits (by omega)
  have val:=Eval.mul a d (eq.symm ▸ vf)
  rw [eq] at val
  refine ⟨_,.store (c₀.literal _ (by decide)) (var_read sk) up val,fr.put _ _,?_⟩
  intro j mj
  have sj : Small b (dir j):=len.small.down (by unfold dir;omega)
  unfold Cell
  rw [read_put _ _ _ (c.space.down (by decide)) ck.small sj _ _ _ vf]
  by_cases e : j=i
  · subst j;simp [dir]
  rw [ite_eq_right (by unfold dir;omega)]
  exact pr _ (by omega)

def saved (x : Sheet F P) (bill : Bill) := rest x.book.cs (loss x bill)

theorem dropped (p : Debit rd D y E bill) (prior : Data h N x)
    (none : y.book.cs ⊆ saved x bill) : Data h N y := by
  intro j m i mi
  have z:=none m
  unfold Cell
  rw [(Snapshot.change p).keep _ z]
  exact prior _ (sub _ _ z) _ mi

theorem native (p : Debit rd D y E bill) (prior : Data file.main N x)
    (idx : Index file.main N y.book) (mk : k∈y.book.cs) (notOld : k∉saved x bill)
    (pl : Plus file.main N y k) (c : Const file.env) (len : atReg file.env .terms N)
    (ck : atReg file.env .ti k) (code : Native.fetch prog σ=.execute false cmd) :
    ∃out,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩)
      (5+N*110) ∧ Frame file.main out 15 k ∧ Data out N y := by
  have st:=Snapshot.change p
  obtain ⟨e,which⟩:=st.new k mk notOld
  obtain ⟨z,exec,fr,made⟩:=row c len ck idx mk pl which
  refine ⟨z,.one ?_,fr,?_⟩
  · unfold Tick;rw [code]
    rw [show 5+N*110=(4+N*110)+1 by omega];exact .execute exec
  intro j m i mi
  by_cases hj:j∈saved x bill
  · have l : j<k:=by rw [e];exact Desk.spareGt hj
    unfold Cell
    rw [fr.gr _ (c.space.down (by decide)) _ (ck.small.down (by omega)) (.inr (by omega)),st.keep j hj]
    exact prior _ (sub _ _ hj) _ mi
  have eq: j=k:=(st.new j m hj).1.trans e.symm
  subst j
  exact made i mi

#print axioms native
end Record
end WordRAM.Native.Low32.Chrono
