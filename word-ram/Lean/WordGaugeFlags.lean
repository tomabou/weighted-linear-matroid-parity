import WordGaugeMark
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

/-- The inactive sentinel is 0; active keys have a +1 displacement.
Rows with coincident block IDs share a scratch slot. -/
def block (g : Birth F P) (i : Nat) :=
  if i∈g.desk.shelf.axes then g.desk.s.g.block i+1 else 0
def keys (g : Birth F P) := g.fork.keys g.desk.s.g.block
def trail (g : Birth F P) (i : Nat):=(keys g)[i]?.getD 0+1
def touched (g : Birth F P) (i : Nat) := decide (i∈g.desk.shelf.axes ∧ g.desk.s.g.block i∈keys g)
theorem selected (g : Birth F P) (i : Nat) :
    Seen (trail g) (keys g).length (block g i) ↔ touched g i=true := by
  simp only [touched,decide_eq_true_eq]
  constructor
  · rintro ⟨j,l,e⟩
    unfold trail block at e
    rw [List.getElem?_eq_getElem l,Option.getD_some] at e
    split at e
    next m=>exact ⟨m,by rw [←Nat.succ.inj e];exact List.getElem_mem ..⟩
    omega
  rintro ⟨m,v⟩
  obtain ⟨j,h,e⟩:=List.getElem_of_mem v
  exact ⟨j,h,by simp [trail,block,m,h,e]⟩

structure Marks (h : Mem b) (N : Nat) (g : Birth F P) : Prop where
  blocks : tracks h 0 N (block g)
  path : tracks h 2 (keys g).length (trail g)

structure Setup (ρ : Env b) (N k : Nat) (g : Birth F P) : Prop extends Const ρ where
  wide : atReg ρ .terms N
  steps : atReg ρ .blocks (keys g).length
  cut : atReg ρ .ti k
  first : atReg ρ .dig (dir g.link.1)
  last : atReg ρ .seen (dir g.link.2)
  tip : atReg ρ .tj (dir g.tip)

def flag : Cmd := .both (write 0 0 .terms) (write 2 1 .blocks)
def scratch (h : Mem b) (g : Birth F P) (N : Nat) :=
  tracks h 0 N (block g) ∧ ∀i<N,get h .gram 8 1 (block g i)=bit (touched g i)
def flags (N m : Nat) := writes 0 0 N+writes 2 1 m

theorem mark (s : Setup ρ N k g) (tr : Marks h N g) :
    ∃out,Exec h ρ flag out (flags N (keys g).length) ∧ Frame h out 8 1 ∧ scratch out g N := by
  have c:=s.toConst
  obtain ⟨x,rx,dx⟩:=walk c tr.blocks (by decide) (by decide) s.wide (v:=0) (by decide)
  have path:=through c tr.path dx.toFrame (by decide) (by decide)
  obtain ⟨y,ry,dy⟩:=walk c path (by decide) (by decide) s.steps (v:=1) (by decide)
  have link:=dx.toFrame.trans dy.toFrame
  refine ⟨_,.both rx ry,link,through c tr.blocks link (by decide) (by decide),?_⟩
  intro i m
  have e:=tr.blocks i m
  have sm : Small b (block g i):=by
    have h : Fits b (block g i):=by rw [←e];exact Subtype.property _
    exact h
  by_cases v : touched g i=true
  · simpa [bit,v] using dy.hit _ ((selected g i).mpr v)
  rw [dy.miss _ sm (fun h=>v ((selected g i).mp h)),dx.hit _ ⟨i,m,rfl⟩]
  simp [bit,v]

def probe : Expr := .load .gram (lit 8) (lit 1) (readAt 0)
def paint : Cmd := .store .gram (lit 7) (.reg .ti) (inc .inner) probe
def arrange : Cmd := .loop .inner (.reg .terms) paint

theorem paintRun (s : Setup ρ N k g) (tr : scratch h g N) :
    ∃out,Exec h ρ arrange out (4+N*(15+1+3+(17+3+(17+1+1+1)+1)+1+3)) ∧ Frame h out 7 k ∧
    ∀i<N,get out .gram 7 k (dir i)=bit (touched g i) := by
  apply GaugeClass.loop s.wide (fun j y=>Frame h y 7 k ∧ ∀i<j,get y .gram 7 k (dir i)=bit (touched g i))
    ⟨.id,fun _ l=>by omega⟩
  intro i mi y a
  let σ:=bind ρ .inner i
  have c : Const σ:=⟨s.one,s.neg,s.space⟩
  have si : atReg σ .inner i:=one_bound (s.wide.small.down (by omega))
  have l : tracks y 0 N (block g):=fun t m=>
    (a.1.gr 8 (s.space.down (by decide)) 0 small_zero (.inl (by decide)) _).trans (tr.1 t m)
  obtain ⟨e,_⟩:=trackRead c l mi si (by decide)
  have val := Eval.load (a:=.gram) (c.literal (h:=y) (8:Nat) (by decide)) (c.literal (1:Nat) (by decide)) e
  rw [a.1.gr 8 (s.space.down (by decide)) 1 (s.space.down (by decide)) (.inl (by decide)),tr.2 _ mi] at val
  have vf : Fits b (bit (touched g i)):=by unfold bit;split <;> exact c.fits (by omega)
  have pos:=Ingest.Const.incAt (h:=y) c _ si (s.wide.small.down mi)
  refine ⟨_,.store (c.literal _ (by decide)) (var_read (show atReg σ .ti k from s.cut)) pos val,
    a.1.put _ _,?_⟩
  intro j mj
  have sj : Small b (dir j):=s.wide.small.down (by unfold dir;omega)
  rw [read_put _ _ _ (s.space.down (by decide)) s.cut.small sj _ _ _ vf]
  by_cases eq : j=i
  · subst j;simp [dir]
  rw [ite_eq_right (by unfold dir;omega)]
  exact a.2 _ (by omega)
#print axioms paintRun
end WordRAM.Native.Low32.Chrono
