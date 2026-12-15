import WordCPUMixed
import WordRAMInsert
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}

namespace Stitch
variable {K : Nat} {z d : Int} {row : Coord→Int}

def putAt {α : Type} (v : Nat→α) (m : Nat) (x : α) (i : Nat) := if i=m then x else v i

theorem before {α : Type} (v : Nat→α) (x : α) (mi : i<m) : putAt v m x i=v i :=
  ite_eq_right (Nat.ne_of_lt mi)

def terms {α : Type} (x y : α) : Terms α := [(x,-1),(y,-1)]

def storeMain : Cmd := .store .digit .zero (.reg .labels) .zero (.quot digitRow (.reg .scale))

def text (left right dst : Adr) (d : Int) : List Code :=
  [.prepare (terms left right),.capture .labels dst,.lit .scale d,.execute false storeMain,
   .execute true register]

structure Lines (code : List Code) (σ : State b f) (left right dst : Adr) (d : Int) : Prop where
  pair : fetch code σ = .prepare (terms left right)
  slot : fetch code (next σ) = .capture .labels dst
  ratio : fetch code (next (next σ)) = .lit .scale d
  main : fetch code (next (next (next σ))) = .execute false storeMain
  aux : fetch code (next (next (next (next σ)))) = .execute true register

structure Plan (V : Store) (M : Nat→Int) (i j K : Nat) (d z : Int) (row : Coord→Int) : Prop where
  byOneOrTwo : d=1 ∨ d=2
  height : -(M i+M j) = d*z
  digits : ∀ c, -(V i c+V j c) = d*row c
  small : ∀ c,(row c).natAbs≤16
  fits : z.natAbs≤K

theorem lift (p : TripleTable H V M m r w K) (plan : Plan V M i j K d z row) :
    TripleTable H (putAt V m row) (putAt M m z) m r w K := by
  refine ⟨p.br,p.bw,⟨?_,?_⟩,?_,?_,?_⟩
  · intro t mt k mk l ml
    rw [before _ _ mk]
    exact p.aux.digits t mt k mk l ml
  · intro t mt k mk l ml
    rw [p.aux.matrix t mt k mk l ml,gram,gram,before _ _ mk,before _ _ ml]
  · intro k mk
    rw [before _ _ mk]
    exact p.main _ mk
  · intro k t
    unfold putAt;split
    · exact plan.small _
    exact p.norm _ _
  intro k
  unfold putAt;split
  · exact plan.fits
  exact p.size _

theorem issue (p : TripleTable H V M m r w K) (plan : Plan V M i j K d z row)
    (hi : i<m) (hj : j<m) (sm : atReg H.env .labels m) (sd : atReg H.env .scale d)
    (args : Call H.env 2 r w) (bl : atReg H.env .blk 0) (dg : atReg H.env .dig 0)
    (pm : Packed H.main m 1 (terms i j)) (pa : Packed H.aux m 1 (terms i j))
    (cap : Small b (2*K)) (room : Room b 2 1 16 w) :
    ∃ h g, Exec H.main H.env storeMain h 44 ∧ Exec H.aux H.env register g (insertCost r w m 2) ∧
      TripleTable ⟨h,g,H.env⟩ (putAt V m row) (putAt M m z) (m+1) r w K := by
  have init := lift p plan
  have div : ∀ c,combination (putAt V m row) (terms i j) c = d*putAt V m row m c := by
    intro c
    rw [show putAt V m row m=row from ite_eq_left rfl]
    simp only [terms,combination,before _ _ hi,before _ _ hj]
    have := plan.digits c;omega
  have nz : d≠0 := by have := plan.byOneOrTwo;omega
  have fit : Fits b (d*d) := by
    apply room.digitSum.down
    rcases plan.byOneOrTwo with rfl|rfl <;> decide
  have bulk : Small b (gramMax w 16) := room.gramSum.down (by omega)
  have ins : Insert H.aux H.env (putAt V m row) (terms i j) m r w 1 16 d :=
    ⟨args,sm,sd,pa,init.aux,init.norm,div,nz,room,room.digitSum.down (by decide),bulk,fit⟩
  obtain ⟨g,aux,_,tab⟩ := register_ok ins
  have ev := digit_eval (xs:=terms i j) (r:=0) (d:=0) args.terms bl dg pm p.size
    (show Small b ((terms i j).length*(1*K)) by simpa [terms] using cap) p.main
  have cost : (WordGram.row M (terms i j)).1=d*z := by
    simp only [terms,WordGram.row]
    have := plan.height;omega
  have good : Fits b z := cap.down (by have := plan.fits;omega)
  have primary : Exec H.main H.env storeMain (put H.main .digit 0 m 0 z) 44 :=
    .store zero_read (var_read sm) zero_read (.quot ev (var_read sd) nz cost good)
  refine ⟨_,g,primary,aux,p.br,p.bw,tab,?_,init.norm,init.size⟩
  intro l ml
  change get (put H.main .digit 0 m 0 z) .digit 0 l 0=_
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ml) with lt|rfl
  · rw [read_put _ _ _ small_zero (sm.small.down (Nat.le_of_lt lt)) small_zero _ _ _ good,
      ite_eq_right (by omega)]
    exact init.main _ lt
  rw [show putAt M l z l=z from ite_eq_left rfl]
  exact written small_zero sm.small small_zero good

def prep (σ : State b f) (H : File b) (left right dst : Adr) (d : Int) : File b :=
  let A := setup σ H (terms left right)
  {A with env:=bind (bind A.env .labels (labelAt σ dst)) .scale d}

theorem append (p : TripleTable H V M m r w K)
    (left right dst : Adr) (lines : Lines code σ left right dst d)
    (plan : Plan V M (labelAt σ left) (labelAt σ right) K d z row)
    (hi : labelAt σ left<m) (hj : labelAt σ right<m) (slot : labelAt σ dst=m)
    (cap : Small b (2*K)) (room : Room b 2 1 16 w) :
    ∃ h g, Run C I code ⟨σ,H⟩
      (.step ⟨next (next (next (next (next σ)))),
        ⟨h,g,(prep σ H left right dst d).env⟩⟩) (66+insertCost r w m 2) ∧
      TripleTable ⟨h,g,(prep σ H left right dst d).env⟩
        (putAt V m row) (putAt M m z) (m+1) r w K := by
  let xs := terms left right
  have legal : ∀ e∈xs,labelAt σ e.1<m ∧ e.2.natAbs≤1 := by
    simp [xs,terms,hi,hj]
  have sk : Small b xs.length := room.digitSum.down (show 2≤32 by decide)
  have sa : Small b 1 := sk.down (show 1≤2 by decide)
  let A := setup σ H xs
  let B := {A with env:=bind A.env .labels (labelAt σ dst)}
  let D := prep σ H left right dst d
  have fd : Fits b d := sk.down (by change d.natAbs≤2;have := plan.byOneOrTwo;omega)
  have start : Tick C I code ⟨σ,H⟩ (.step ⟨next σ,A⟩) 16 := by
    unfold Tick;simp only [lines.pair]
    exact .prepare sk (fun e he => sa.down (legal e he).2)
  have index : Tick C I code ⟨next σ,A⟩ (.step ⟨next (next σ),B⟩) 3 := by
    unfold Tick;simp only [lines.slot]
    exact .capture _ _
  have rate : Tick C I code ⟨next (next σ),B⟩ (.step ⟨next (next (next σ)),D⟩) 1 := by
    unfold Tick;simp only [lines.ratio]
    exact .lit _ fd
  have sm : atReg D.env .labels m := by
    have e : Fits b (labelAt σ dst) := nat_fits (σ.ix (socket σ dst)).isLt
    rw [←slot];simp [D,prep,atReg,bind,decode e]
  have sd : atReg D.env .scale d := by simp [D,prep,atReg,bind,decode fd]
  obtain ⟨call,bl,dg⟩ := setup_ok (σ:=σ) (xs:=xs) sk p.br p.bw
  have args : Call D.env 2 r w := ⟨call.terms,call.blocks,call.width⟩
  have q := p.kept σ xs
  have data : TripleTable D V M m r w K := ⟨q.br,q.bw,q.aux,q.main,q.norm,q.size⟩
  obtain ⟨h,g,main,aux,table⟩ := issue data plan hi hj sm sd args bl dg
    (staged H.main xs sk sa legal) (staged H.aux xs sk sa legal) cap room
  have save : Tick C I code ⟨next (next (next σ)),D⟩
      (.step ⟨next (next (next (next σ))),D.save false h⟩) 45 := by
    unfold Tick;simp only [lines.main];exact .execute main
  have done : Tick C I code ⟨next (next (next (next σ))),D.save false h⟩
      (.step ⟨next (next (next (next (next σ)))),⟨h,g,D.env⟩⟩) (insertCost r w m 2+1) := by
    unfold Tick;simp only [lines.aux];exact .execute aux
  rw [show 66+insertCost r w m 2=16+(3+(1+(45+(insertCost r w m 2+1)))) by omega]
  exact ⟨h,g,.more start (.more index (.more rate (.more save (.one done)))),table⟩

#print axioms append
end Stitch
end WordRAM.Native
