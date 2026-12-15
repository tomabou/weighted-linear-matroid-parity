import WordThreadPick
import WordSpotQuote
import WordSpotSort
import WordClockWire
import WordGiftLoose
import WordHighServe


namespace WordRAM.Native.Spot
open Mixed Ordinary ParityCode ParityPrice Lean.Grind Probe Dense Threaded WordPairMachine
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m t n pc done hit addr base x y l r : Nat}
  {H : File b} {σ τ : State b f} {v : Nat → ParityPrice.Lex P}
  {R w u : Nat} {M : Nat → Int} {V : Store}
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


open WordAudit.Clock (united Broadcast)
open WordAudit.Clock.Agenda (population pointer aliasOf)
open Alarm (bankKey)
open Consult Consult.Track.Live
open Consult.Alias (AliasHeader)
open RollCode (Tape)
variable {D l:Nat} {X:Tape F} {sender js:List Nat} {owner:Cell→Nat}

def token (D N p:Nat) (A:Virtual.Feed.Map) (role:Role) (i:Nat):Cell :=
  (pointer D N A.name i,(key A p N (side role) i).2)

def codebook (a:Sheet F P) (D N:Nat) (A:Virtual.Feed.Map) (z:Cell):Nat:=
  ((task a).xs.find? (fun i=>decide (pointer D N A.name i=z.1))).getD 0

theorem sorted (a:Sheet F P):Ordered a (population a):=by
  let le:=WordAudit.compareBy (bankKey a true)
  have tr:∀i j k,le i j→le j k→le i k:=
    fun _ _ _ h₁ h₂=>decide_eq_true (Std.le_trans (_root_.of_decide_eq_true h₁) (_root_.of_decide_eq_true h₂))
  have total:∀i j,le i j || le j i:=by intro i j;simp [le,WordAudit.compareBy];exact Std.le_total
  refine ⟨?_,List.mergeSort_perm _ _⟩
  apply List.Pairwise.imp _ (List.pairwise_mergeSort tr total (united a))
  intro i j e
  change decide (bankKey a true i≤bankKey a true j)=true at e
  simp only [decide_eq_true_eq,bankKey,ite_true] at e
  grind only

theorem distribute (q:Quoted sc inp a A H dec m R w K p N V M L U):
    Broadcast a H (aliasOf p A.name) dec (rows p N) R w (PortController.grand inp) K
      (vector V L U) (prices M L U) sc:=by
  have e:=q.equipped true true
  exact ⟨e.table,fun _ h=>(q.equipped _ _).stored _ (WordAudit.Clock.admit h),e.order,e.covers,e.size,e.room⟩

theorem locate (o:Ordered a sender)
    (inj:∀i∈(task a).xs,∀j∈(task a).xs,A.name i=A.name j→i=j)
    (mi:i∈sender):codebook a D N A (token D N p A role i)=i:=by
  have mem:i∈(task a).xs:=(List.mem_filter.mp (o.exactList.mem_iff.mp mi)).1
  unfold codebook
  let pred:=fun j=>decide (pointer D N A.name j=(token D N p A role i).1)
  cases e:(task a).xs.find? pred with
  | none=>exact False.elim (List.find?_eq_none.mp e i mem (decide_eq_true rfl))
  | some j=>
    have h:=List.find?_some e
    change decide (pointer D N A.name j=pointer D N A.name i)=true at h
    rw [decide_eq_true_eq] at h
    have v:=inj j (List.mem_of_find?_eq_some e) i mem (by unfold pointer at h;omega)
    exact v

theorem visible (en:Enabled T sc inp a)
    (q:Quoted sc inp a A H dec m R w K p N V M L U)
    (o:Ordered a sender)
    (roleOK:role=.plus ∨ role=.idle)
    (inj:∀i∈(task a).xs,∀j∈(task a).xs,A.name i=A.name j→i=j)
    (mj:j∈a.line.desk.domain role):
    allow en role (sender.map (token D N p A role)) (codebook a D N A) dec R w M V L U
      (rows p N) j (firstKey p A j) (plus p N):=by
  have decode (i) (mi:i∈sender):codebook a D N A (token D N p A role i)=i:=locate o inj mi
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


#print axioms visible
end WordRAM.Native.Spot
