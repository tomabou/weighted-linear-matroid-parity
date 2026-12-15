import WordGaugeLaunch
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

namespace Merge

variable {r : Nat} {f : Nat→Tags}

def on (g : Birth F P) (i : Nat) :=
  if i=g.tip then true else if i=g.bud then true else touched g i

def allow (g : Birth F P) (f : Nat→Tags) (i : Nat) :=
  if i=g.tip then false else if i=g.bud then Chamber.armed g else
    Color.visible (g.desk.s.before g.fork) (g.desk.s.mouth g.fork) i (f i).candidate

def isR (r : Reg) := eq (.reg .inner) (.reg r)
def scope := iteE (isR .dig) (.reg .labels) (iteE (isR .ti) (.reg .labels) Double.test)
def eligible := iteE (isR .dig) .zero (iteE (isR .ti) (.reg .blk)
  (andE (readAt 17) (notE (andE (.reg .blk) (isR .seen)))))
def merge := Tint.armed scope eligible (.reg .ti) (.reg .tj)

structure Program (ρ : Env b) (N : Nat) (g : Birth F P) : Prop extends Const ρ where
  len : atReg ρ .terms N
  bud : atReg ρ .ti g.bud
  bud' : atReg ρ .tj g.bud
  tip : atReg ρ .dig g.tip
  gate : atReg ρ .blk (bit (Chamber.armed g))
  mouth : Chamber.armed g=true → atReg ρ .seen (g.desk.s.mouth g.fork)

theorem Program.step (a : Program ρ N g) (i : Nat) : Program (bind ρ .inner i) N g :=
  ⟨⟨a.one,a.neg,a.space⟩,a.len,a.bud,a.bud',a.tip,a.gate,a.mouth⟩

theorem check (a : Program ρ N g) (si : atReg ρ .inner i) (v : atReg ρ R n) :
    Reads h ρ (isR R) (bit (decide (i=n))) :=
  .equal a.toConst (.reg si) (.reg v) si.small v.small

theorem test (a : Program ρ N g) (mi : i<N) (idx : atReg ρ .inner i)
    (m : Double.Forest h N g) :
    Reads h ρ scope (bit (on g i)) := by
  apply (check a idx a.tip).ite
  · intro t;rw [on,ite_eq_left (_root_.of_decide_eq_true t)];exact .reg a.one
  intro t;rw [on,ite_eq_right (_root_.of_decide_eq_false t)]
  apply (check a idx a.bud).ite
  · intro d;rw [ite_eq_left (_root_.of_decide_eq_true d)];exact .reg a.one
  intro d;rw [ite_eq_right (_root_.of_decide_eq_false d)]
  exact .raw (Double.compare a.toConst m mi idx) (by decide)

theorem active (a : Program ρ N g) (idx : atReg ρ .inner i)
    (m : get h .gram 8 17 i=bit (f i).candidate) :
    Reads h ρ eligible (bit (allow g f i)) := by
  apply (check a idx a.tip).ite
  · intro t;rw [allow,ite_eq_left (_root_.of_decide_eq_true t)];exact .zero
  intro t;rw [allow,ite_eq_right (_root_.of_decide_eq_false t)]
  apply (check a idx a.bud).ite
  · intro d;rw [ite_eq_left (_root_.of_decide_eq_true d)];exact .reg a.gate
  intro d;rw [ite_eq_right (_root_.of_decide_eq_false d)]
  have c:=read8 (h:=h) a.toConst idx (p:=17) (by decide)
  rw [m] at c
  have get : Reads h ρ (andE (.reg .blk) (isR .seen))
      (bit (Chamber.armed g && decide (i=g.desk.s.mouth g.fork))) := by
    apply (Reads.reg a.gate).ite
    · intro e;rw [e,Bool.true_and];exact check a idx (a.mouth e)
    intro e;rw [e,Bool.false_and];exact .zero
  have val:=c.conj (get.neg a.toConst)
  have e : Color.visible (g.desk.s.before g.fork) (g.desk.s.mouth g.fork) i (f i).candidate =
      ((f i).candidate && !(Chamber.armed g && decide (i=g.desk.s.mouth g.fork))) := by
    unfold Chamber.armed Color.visible
    cases g.desk.s.before g.fork <;> simp
  rw [e];exact val

theorem setup (a : Program ρ N g) (prior : Data h N f) (fo : Double.Forest h N g) :
    Supplied merge h ρ N (replace f (on g) (allow g f) g.bud g.bud) := by
  have once (i : Nat) (mi:i<N) (y : Mem b)
     (gr : ∀x,Small b x→∀j,Small b j→x≠8 ∨ j<15 ∨ 17<j→∀z,get y .gram x j z=get h .gram x j z) :
      Reads y (bind ρ .inner i) scope (bit (on g i)) := by
    apply test (a.step i) mi (one_bound (a.len.small.down (by omega)))
    refine ⟨fun _ m=>(gr _ (a.space.down (by decide)) _ small_zero (by decide) _).trans
      (fo.rows _ m),?_⟩
    intro j mj live
    rw [gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (by decide),
        gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (by decide)]
    exact fo.read _ mj live
  refine armedAt a.toConst a.len a.bud a.bud' prior ?_ once
  intro i mi y look
  exact ⟨once i mi y look.gr,fun _=>active (a.step i) (one_bound (a.len.small.down (by omega)))
    ((look.old _ (by decide) (by decide)).trans (prior i mi).2.1)⟩

theorem folded (v : g.desk.LiveState sc) (fr : g.desk.shelf.Fresh (g.desk.tag g.fork g.tip g.bud))
    (prior : ∀i∈g.desk.shelf.axes,f i=read g.desk.s i) :
    ∀i∈(g.desk.clip g.fork g.tip g.bud).shelf.axes,
    replace f (on g) (allow g f) g.bud g.bud i=
      read (g.desk.clip g.fork g.tip g.bud).s i := by
  intro i m
  rcases Shelf.axisRead.mp m with old|⟨_,new⟩
  · obtain ⟨ht,hd⟩:=Shelf.freed fr old
    change i≠g.tip at ht
    change i≠g.bud at hd
    rw [foldOld fr old]
    simp [replace,on,allow,touched,old,keys,prior i old,ht,hd,Book.activeKey]
    split <;> simp_all
  change i=g.tip ∨ i=g.bud at new
  rcases new with rfl|rfl
  · rw [bornTip fr (v.free fr).1];simp [replace,on,allow]
  have ne:g.bud≠g.tip:=Ne.symm fr.2.2
  change _=read (g.desk.s.fold g.fork g.tip g.bud) g.bud
  rw [bornBud];simp [replace,on,allow,ne,Chamber.armed]

theorem native (v : g.desk.LiveState sc) (fr : g.desk.shelf.Fresh (g.desk.tag g.fork g.tip g.bud))
    (a : Program file.env N g) (prior : Model file.main N g.desk)
    (fo : Double.Forest file.main N g)
    (code : Native.fetch prog σ=.execute false merge.op) :
    Yields codec I prog σ file N merge (g.desk.clip g.fork g.tip g.bud) := by
  obtain ⟨_,p,l⟩:=prior
  exact dispatch a.toConst a.len (setup a p fo) (folded v fr l) code

#print axioms native
end Merge

end Tint
end WordRAM.Native.Low32.Chrono
