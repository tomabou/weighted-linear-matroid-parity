import WordGaugePhoto
import WordGaugeAwake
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

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Chamber
open ParityUnits
variable {U : Units g.desk.s.g Nat} {B : Bool}

def empty (g : Birth F P) (i : Nat) :=
  decide (touched g i=true ∧ g.desk.s.g.role i=.plus ∧
    g.desk.s.prev (g.desk.s.g.block i)=none)

def test := andE Double.test (andE (readAt 15) (eq Relay.oldAt (.reg .terms)))

theorem value (v : Double.Valid N g U) (p : Relay.Live h N g.desk.s) (m : Double.Forest h N g)
    (data : Model h N g.desk) (a : Const ρ) (len : atReg ρ .terms N)
    (idx : atReg ρ .inner i) (hi : i<N) :
    Reads h ρ test (bit (empty g i)) := by
  have e:=Reads.raw (Double.compare a m hi idx) (by decide)
  apply e.ite
  · intro t
    obtain ⟨f,pr,live⟩:=data
    have z:= (pr i hi).1
    have mi:i∈g.desk.shelf.axes:=(_root_.of_decide_eq_true (show decide (_ ∧ _)=true from t)).1
    have s:=read8 (h:=h) a idx (p:=15) (by decide)
    rw [z,live i mi] at s
    change Reads _ _ _ (bit (decide (g.desk.s.g.role i=.plus))) at s
    apply s.ite
    · intro pos
      have si:=_root_.of_decide_eq_true pos
      obtain ⟨pr,small⟩:=Relay.oldValue a m.rows p.toTable hi idx
      have r:=Reads.equal a (.raw pr (by decide)) (.reg len) small len.small
      have l:Relay.key h (block g i)=(U.prev (g.desk.s.g.block i)).getD N:=by
        rw [v.prev,block,ite_eq_left mi]
        exact p.valid _ si
      have same : Relay.key h (block g i)=N ↔ g.desk.s.prev (g.desk.s.g.block i)=none:=by
        rw [l,←v.prev]
        cases eq:U.prev (g.desk.s.g.block i) with
        | none=>simp
        | some j=>
          have hj:=v.scope _ (v.live _ (U.parent _ _ si eq).1)
          simp [Nat.ne_of_lt hj]
      simpa [empty,t,si,same] using r
    intro no;rw [show empty g i=false by simp [empty,_root_.of_decide_eq_false no]]
    exact .zero
  intro no;rw [show empty g i=false by simp [empty,no]]
  exact .zero

theorem iff_none (v : Double.Valid N g U) (tree : Fork U i j g.fork) :
    (List.range N).any (empty g)=true ↔ g.desk.s.before g.fork=none := by
  rw [Book.before,←v.prev,List.any_eq_true]
  constructor
  · rintro ⟨l,_,hl⟩
    simp only [empty,decide_eq_true_eq,touched,←v.prev] at hl
    exact (tree.chamber hl.1.2 hl.2.2).2.2
  intro eq
  obtain ⟨z,on,p⟩:=tree.root
  have m:=v.live _ z
  refine ⟨_,List.mem_range.mpr (v.scope _ m),?_⟩
  simp only [empty,decide_eq_true_eq,touched,←v.prev]
  exact ⟨⟨m,on⟩,z,p.trans eq⟩

def body := iteE test (.reg .labels) (.reg .hit)
def gate := notE (.fold .inner .hit (.reg .terms) body)

theorem accumulate (v : Double.Valid N g U) (p : Relay.Live h N g.desk.s)
    (m : Double.Forest h N g) (data : Model h N g.desk)
    (a : Const ρ) (len : atReg ρ .terms N) (k : Nat) (l : k≤N) :
    ∃n,Iter h ρ .inner .hit body k (bit ((List.range k).any (empty g))) n ∧ n≤1+300*k := by
  induction k with
  | zero=>exact ⟨_,.start,by decide⟩
  | succ k ih=>
    obtain ⟨n,iter,bound⟩:=ih (by omega)
    let t:=(List.range k).any (empty g)
    let σ:=bind2 ρ .inner .hit k (bit t)
    have c:Const σ:=⟨saved a.one (by decide) (by decide),saved a.neg (by decide) (by decide),a.space⟩
    have len':atReg σ .terms N:=saved len (by decide) (by decide)
    have small:=len.small.down (show k≤N by omega)
    have idx:atReg σ .inner k:=counter small (by decide)
    have fit:Fits b (bit t):=by unfold bit;split <;> exact c.fits (by decide)
    have val:=value v p m data c len' idx l
    have r:Reads h σ body (bit (t || empty g k)):=by
      apply val.ite
      · intro e;simp only [e,Bool.or_true];exact .reg c.one
      intro e;simp only [e,Bool.or_false];exact .reg (accumulator fit)
    obtain ⟨d,q,cost⟩:=r
    have rate:load body≤297:=by decide
    simp only [List.range_succ,List.any_append,List.any_cons,List.any_nil,Bool.or_false]
    exact ⟨_,.step iter small fit q,by omega⟩

def armed (g : Birth F P) := (g.desk.s.before g.fork).isSome

theorem estimate (v : Double.Valid N g U) (tree : Fork U i j g.fork)
    (p : Relay.Live h N g.desk.s) (m : Double.Forest h N g) (data : Model h N g.desk)
    (a : Const ρ) (len : atReg ρ .terms N) :
    ∃n,Eval h ρ gate (bit (armed g)) n ∧ n≤6+300*N := by
  obtain ⟨n,r,lim⟩:=accumulate v p m data a len N (Nat.le_refl _)
  have e:=Eval.fold (var_read len) r
  cases he : g.desk.s.before g.fork with
  | none=>
    rw [(iff_none v tree).mpr he] at e
    unfold armed;rw [he]
    exact ⟨_,.no e (by decide) .zero,by omega⟩
  | some z=>
    rw [Bool.eq_false_iff.mpr (mt (iff_none v tree).mp (by simp [he]))] at e
    unfold armed;rw [he]
    exact ⟨_,.yes e (var_read a.one),by omega⟩

theorem native (v : Double.Valid N g U) (tree : Fork U i j g.fork)
    (p : Relay.Live file.main N g.desk.s) (m : Double.Forest file.main N g)
    (data : Model file.main N g.desk)
    (a : Const file.env) (len : atReg file.env .terms N)
    (code : Native.fetch prog σ=.compute false .blk gate) :
    ∃n,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,
      {file with env:=bind file.env .blk (bit (armed g))}⟩) n ∧ n≤8+300*N := by
  obtain ⟨n,r,l⟩:=estimate v tree p m data a len
  refine ⟨n+2,.one ?_,by omega⟩
  unfold Tick;rw [code];exact .compute r (by unfold bit;split <;> exact a.fits (by decide))

#print axioms native
end Chamber

end Tint
end WordRAM.Native.Low32.Chrono
