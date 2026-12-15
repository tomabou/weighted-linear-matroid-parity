import WordThreadPick
import WordSpotExact
import WordHighServe


namespace WordRAM.Native.Spot
open Mixed Ordinary ParityCode ParityPrice Lean.Grind Probe Dense Threaded WordPairMachine
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m t n pc done hit addr base x y l r : Nat}
  {H : File b} {σ τ : State b f} {v : Nat → ParityPrice.Lex P}
  {R w u : Nat} {M : Nat → Int} {V : Store} {X : ParityPrice.Lex P}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}


open WordFredman
open ParityGuard ForestLine.Executable PortChart.Exit.RoundState.Rotor
open Exact (look solves Solves scale opposite)
variable {a : Sheet F P} {inp : Input F P} {T : TensorBlocks.Table} {h : Enabled T sc inp a}
  {j d s t K : Nat} {role : Role} {xs : List Cell} {name : Cell → Nat}
  {dec : Coord → Option Nat}


open Alarm (legs Ground quotePair Label)
open Virtual (vector prices)
open Virtual.Feed (Quoted Map firstKey highKey rows plus)
open WordClockMin (hgt o pair both score task)
open WordAudit.Clock.Cuts (launch)
open Alarm (raw admitted)
variable {A:Virtual.Feed.Map} {L U:Nat→Nat} {lane:Bool} {p N i:Nat}

def key (A:Virtual.Feed.Map) (p N:Nat) (lane:Bool) (i:Nat):Cell:=
  (firstKey p A i,if lane then firstKey p A i else highKey p N A i)

theorem orientation (sc:Scalars P) (a:Sheet F P) (i j:Nat) (role:Role):
    (pair sc a (i,j)≤ -o a ↔ Mixed.unit sc role (hgt a i+hgt a j)≤0) ∧
    (-o a≤pair sc a (i,j) ↔ -Mixed.unit sc role (hgt a i+hgt a j)≤0):=by
  have zr:Mixed.unit sc role 0=0:=by
    have ħ := (opposite sc role 0 0).mpr (by grind)
    rw [show (0:ParityPrice.Lex P)+0=0 by grind] at ħ
    exact ħ
  have se:=scale sc role 0 (hgt a i+hgt a j)
  rw [zr] at se
  rw [Mixed.unit_sign,WordClockMin.pair,score]
  have hh:=halves sc (hgt a i-o a+(hgt a j-o a))
  split <;> grind only

theorem joint (en:Enabled T sc inp a)
    (q:Quoted sc inp a A H dec m R w K p N V M L U)
    (pl:WordClockMin.role a i=.plus)
    (mj:j∈a.line.desk.shelf.axes)
    (rj:WordClockMin.role a j=.plus ∨ WordClockMin.role a j=.idle)
    (role:Role) :
    Joint sc inp a R w (prices M L U) (vector V L U) (rows p N)
      (key A p N (decide (WordClockMin.role a j=.plus)) i).2
      (firstKey p A j) (plus p N) (Mixed.unit sc role (hgt a i+hgt a j)):=by
  let ln:=decide (WordClockMin.role a j=.plus)
  let side:=(task a).g.pos j
  have mem:j∈raw a ln side:=List.mem_filter.mpr ⟨mj,by
    simp only [admitted,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq];exact ⟨⟨rfl,rj⟩,rfl⟩⟩
  have eq:=q.equipped ln side
  have lit:=quotePair (g:=(i,j)) en.reached.authorized.1
    (WordRelative.Signed.reached en.big en.even en.legal en.reached) pl mj rj
  rw [WordAudit.Clock.Cuts.keys pl mem] at lit
  exact ⟨_,_,_,dec,lit,eq.order,eq.covers,q.sender _ pl ln,eq.stored j mem,
    q.focus,q.origin,orientation _ _ _ _ _⟩


def side (role:Role):Bool:=decide (role=.plus)

structure Ordered (a:Sheet F P) (sender:List Nat):Prop where
  ordered:sender.Pairwise (fun i j => hgt a i ≤ hgt a j)
  exactList:sender.Perm (a.line.desk.domain .plus)

variable {sender:List Nat} {owner:Cell→Nat}

theorem assembled (en:Enabled T sc inp a)
    (q:Quoted sc inp a A H dec m R w K p N V M L U)
    (o:Ordered a sender)
    (roleOK:role=.plus ∨ role=.idle)
    (decode:∀i∈sender,owner (key A p N (side role) i)=i)
    (mj:j∈a.line.desk.domain role):
    View en role j (sender.map (key A p N (side role))) owner dec R w (prices M L U)
      (vector V L U) (firstKey p A j) (plus p N) (rows p N):=by
  have live:=en.reached.authorized.1.state.mounted.st.armed.ready.live
  have active (i) (mi:i∈sender):WordClockMin.role a i=.plus:=
    _root_.of_decide_eq_true (List.mem_filter.mp (o.exactList.mem_iff.mp mi)).2
  have rj:WordClockMin.role a j=role:=_root_.of_decide_eq_true (List.mem_filter.mp mj).2
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ o.ordered
    intro i k h₁ h₂ e
    rw [decode _ h₁,decode _ h₂];exact e
  · intro i pl
    have mi:i∈sender:=o.exactList.mem_iff.mpr
      (List.mem_filter.mpr ⟨live.live pl,decide_eq_true pl⟩)
    exact ⟨_,List.mem_map_of_mem mi,decode i mi⟩
  · intro z mz
    obtain ⟨i,mi,rfl⟩:=List.mem_map.mp mz
    rw [decode _ mi];exact active i mi
  intro z mz
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp mz
  rw [Mixed.cmp,decode _ mi]
  have y:=joint en q (active i mi) (j:=j) (List.mem_filter.mp mj).1
    (by rw [rj];exact roleOK) role
  rw [rj] at y
  exact y

#print axioms joint
#print axioms assembled
end WordRAM.Native.Spot
