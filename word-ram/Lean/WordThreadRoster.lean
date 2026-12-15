import WordThreadAffine
import WordThreadTree
import WordAuditSort

/-! Compile the current-axis roster from live slots. Each token is
a physical ID, not a target-dependent comparison answer. Sender and
partner signs are specified independently, including the primary-only
origin correction required by a plus/plus comparison. -/
namespace WordRAM.Native.Consult.Roster
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}



variable {Y Z : Tape F} {l gatePc exit stage : Nat} {js : List Nat}


open WordOrbit.Raw WordOrbit.Raw.Affine
open WordRelative WordRelative.Signed ParityPrice
open PortController (grand)
open WordSize (mainAxis)
variable {z : Sheet F P} {buf : Nat→Nat→Int}

/-- Semantic content required of one resident label, including every
padding coordinate. Primary scale is the actual doubled main price. -/
structure Slot (sc : Scalars P) (M : Nat→Int) (V : Store)
    (dec : Coord→Option Nat) (m a : Nat) (price : Lex P) (tag : Nat→Int) : Prop where
  live : a<m
  main : (mainAxis sc).R price (M a)
  dig : ∀ c, V a c=((dec c).map tag).getD 0

structure Slots where
  sender : Nat→Nat
  origin : Nat
  opposite : Nat→Nat
  adjust : Nat
  leaf : Option Nat→Nat
  bud : Bool→Nat→Nat
  header : Nat→Nat

variable {Q : Slots}

def cells (Q : Slots) (i : Nat) := (Q.sender i,Q.origin)

def partner (Q : Slots) (s : Sheet F P) (role : Role) (i : Nat) :=
  if role=.plus then (Q.opposite i,Q.adjust)
  else (Q.leaf (axisToken s i),Q.bud (active s i) (boss s i))

def entry (Q : Slots) (s : Sheet F P) (role : Role) (i : Nat) :=
  [Q.header i,(partner Q s role i).1,(partner Q s role i).2]

def rows (Q : Slots) (s : Sheet F P) (role : Role) (js : List Nat) :=
  js.flatMap (entry Q s role) ++ [0]

theorem length (Q : Slots) (s : Sheet F P) (role : Role) (js : List Nat) :
    (rows Q s role js).length=3*js.length+1 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change ([Q.header j,(partner Q s role j).1,(partner Q s role j).2] ++
      rows Q s role js).length=_
    rw [List.length_append,ih,List.length_cons]
    simp only [List.length_cons,List.length_nil];omega

structure Common (h : Enabled T sc inp s) (Q : Slots) (role : Role)
    (dec : Coord→Option Nat) (R w m : Nat) (M : Nat→Int) (V : Store)
    (o : Nat→Int) (owner : Cell→Nat) : Prop where
  origin : Tagged sc (List.range (grand inp)) s.line.desk.s.origin o
  align : ∀ l, -14≤o l+mid s.line.desk.shelf.B l ∧ o l+mid s.line.desk.shelf.B l≤14
  ordered : (WordRAM.order R w).filterMap dec = s.line.desk.s.ls.reverse
  base : Slot sc M V dec m Q.origin s.line.desk.s.origin o
  send : ∀ i : s.line.desk.s.Sender, Slot sc M V dec m (Q.sender i.val)
    (s.line.desk.s.g.h i.val-s.line.desk.s.origin) (digit h role i)
  inverse : ∀ i, s.line.desk.s.g.role i=.plus → owner (cells Q i)=i

structure Plus (h : Enabled T sc inp s) (Q : Slots)
    (dec : Coord→Option Nat) (m : Nat) (M : Nat→Int) (V : Store) : Prop where
  flipped : ∀ i : s.line.desk.s.Sender, Slot sc M V dec m (Q.opposite i.val)
    (-(s.line.desk.s.g.h i.val-s.line.desk.s.origin)) (fun l => -digit h .plus i l)
  extra : Slot sc M V dec m Q.adjust (-s.line.desk.s.origin) (fun _ => 0)

structure Idle (sc : Scalars P) (inp : Input F P) (s z : Sheet F P)
    (buf : Nat→Nat→Int) (Q : Slots) (dec : Coord→Option Nat) (m : Nat) (M : Nat→Int) (V : Store) : Prop where
  old : Ready sc inp z
  stable : Stable z.book s
  bank : LowBank sc (grand inp) z.book buf
  leaf : ∀ i∈s.line.desk.domain .idle, Slot sc M V dec m (Q.leaf (axisToken s i))
    (firstPrice z i (boss s i)) (firstDigit z buf (grand inp) i (boss s i))
  grouped : ∀ i∈s.line.desk.domain .idle, ∃ p,
    Tagged sc (List.range (grand inp)) (s.book.p (boss s i)) p ∧
    (∀l,-12≤p l ∧ p l≤12) ∧
    Slot sc M V dec m (Q.bud (active s i) (boss s i))
      (secondPrice z (active s i) (Affine.key s i)) (secondDigit z buf (grand inp) (active s i) (boss s i) p)

def Target (h : Enabled T sc inp s) (Q : Slots) (role : Role) (dec : Coord→Option Nat)
    (m : Nat) (M : Nat→Int) (V : Store) (o : Nat→Int) (j : Nat) :=
  let pair := partner Q s role j
  pair.1<m ∧ pair.2<m ∧
    (mainAxis sc).R (s.line.desk.s.g.h j) (-(M pair.1+M pair.2)) ∧
    ∃ y, Projected h role j o y ∧ ∀ c, -(V pair.1 c + V pair.2 c) = ((dec c).map y).getD 0

theorem idleTarget (p : Common h Q .idle dec R w m M V o owner)
    (data : Idle sc inp s z buf Q dec m M V) (mj : j∈s.line.desk.domain .idle) :
    Target h Q .idle dec m M V o j := by
  obtain ⟨mem,role⟩ := List.mem_filter.mp mj
  have inv := h.reached.authorized.1.state.toRoundInvariant
  obtain ⟨_,price,correct⟩ := Affine.resolve h data.old data.stable data.bank mem (_root_.of_decide_eq_true role)
  obtain ⟨l,tag,bound,grp⟩ := data.grouped j mj
  obtain ⟨encoded,small⟩ := correct l tag bound
  have leaf := data.leaf j mj
  refine ⟨leaf.live,grp.live,?_,Affine.value z s buf (grand inp) j l,
    ⟨fun i => by have := p.align i;have := Signed.center s.line.desk.shelf.B i;omega,small,?_⟩,?_⟩
  · have e := (mainAxis sc).neg ((mainAxis sc).add leaf.main grp.main)
    rw [price,show - -s.line.desk.s.g.h j=s.line.desk.s.g.h j by grind only] at e
    exact e
  · intro i
    have tag := p.origin
    rw [←inv.folios.correspon.labels] at tag encoded
    have ok := Signed.mixed inv i j o _ tag encoded (fun l=>by have:=p.align l;omega)
      (fun l=>by have:=small l;omega)
    exact ⟨ok.1,ok.2.2⟩
  intro c
  simp only [partner,show Role.idle≠Role.plus by decide,ite_false,leaf.dig,grp.dig]
  cases dec c <;> simp [Affine.value]

theorem plusTarget (p : Common h Q .plus dec R w m M V o owner)
    (data : Plus h Q dec m M V) (mj : j∈s.line.desk.domain .plus) :
    Target h Q .plus dec m M V o j := by
  have role : s.line.desk.s.g.role j=.plus := _root_.of_decide_eq_true (List.mem_filter.mp mj).2
  let y : s.line.desk.s.Sender := ⟨j,role⟩
  have other := data.flipped y
  have ov (l) : -16≤o l ∧ o l≤16 := by have := p.align l;have := Signed.center s.line.desk.shelf.B l;omega
  have tag := p.origin
  rw [←h.reached.authorized.1.state.folios.correspon.labels] at tag
  refine ⟨other.live,data.extra.live,?_,digit h .plus y,?_,?_⟩
  · have e := (mainAxis sc).neg ((mainAxis sc).add other.main data.extra.main)
    rw [show -(-(s.line.desk.s.g.h y.val-s.line.desk.s.origin)+ -s.line.desk.s.origin)=
      s.line.desk.s.g.h j by unfold y;dsimp only;grind only] at e
    exact e
  · let c := h.catalogue
    have atY (l) : -12 ≤ c.tree.digit y l ∧ c.tree.digit y l ≤ 12 := by
      have := c.tree.bounded y l;omega
    refine ⟨ov,atY,?_⟩
    intro x
    have e := joined (joined tag (c.tree.encode c.equation x)) (c.tree.encode c.equation y)
    change ParityPriceRead.Enc sc (s.line.desk.s.origin+s.line.desk.s.origin+(s.line.desk.s.g.h x.val-s.line.desk.s.origin)+(s.line.desk.s.g.h j-s.line.desk.s.origin)) _ at e
    rw [show s.line.desk.s.origin+s.line.desk.s.origin+(s.line.desk.s.g.h x.val-s.line.desk.s.origin)+(s.line.desk.s.g.h j-s.line.desk.s.origin) =
      s.line.desk.s.g.h x.val + s.line.desk.s.g.h j by grind] at e
    constructor
    · change (sc.half (s.line.desk.s.g.h x.val + s.line.desk.s.g.h j).aux + sc.half (s.line.desk.s.g.h x.val + s.line.desk.s.g.h j).aux) +
        (sc.half (s.line.desk.s.g.h x.val + s.line.desk.s.g.h j).aux + sc.half (s.line.desk.s.g.h x.val + s.line.desk.s.g.h j).aux) =
        ParityRoute.code (fun l => o l + c.tree.digit x l + c.tree.digit y l) s.line.desk.s.ls • sc.unitW
      rw [sc.halves]
      exact e
    intro l _
    change -31 ≤ o l + c.tree.digit x l + c.tree.digit y l ∧
      o l + c.tree.digit x l + c.tree.digit y l ≤ 31
    have := ov l
    have := c.tree.bounded x l
    have := c.tree.bounded y l
    omega
  intro l
  change -(V (Q.opposite y.val) l+V Q.adjust l)=_
  rw [other.dig,data.extra.dig]
  cases dec l <;> simp

def source (s : Sheet F P) (Q : Slots) := (s.line.desk.domain .plus).map (cells Q)

def sortKey (s : Sheet F P) (owner : Cell→Nat) (q : Cell) := s.line.desk.s.g.h (owner q)

def sorted (s : Sheet F P) (Q : Slots) (owner : Cell→Nat) (d : Nat) :=
  WordAudit.sort (WordAudit.compareBy (sortKey s owner)) d (source s Q)

structure Sorted (s : Sheet F P) (Q : Slots) (owner : Cell→Nat) (xs : List Cell) : Prop where
  perm : xs.Perm (source s Q)
  order : xs.Pairwise (fun x y => s.line.desk.s.g.h (owner x) ≤ s.line.desk.s.g.h (owner y))

theorem produce (fit : (source s Q).length<2^d) :
    Sorted s Q owner (sorted s Q owner d).1 ∧ (sorted s Q owner d).1.length<2^d ∧
      (sorted s Q owner d).2≤(source s Q).length*d := by
  obtain ⟨p,q,r⟩ := WordAudit.sorted (WordAudit.compareBy (sortKey s owner))
    (fun _ _ _ x y=>decide_eq_true (Std.le_trans (_root_.of_decide_eq_true x) (_root_.of_decide_eq_true y)))
    (fun _ _=>by simp [WordAudit.compareBy];exact Std.le_total) d _ (Nat.le_of_lt fit)
  exact ⟨⟨p,q.imp (fun t => _root_.of_decide_eq_true t)⟩,p.length_eq ▸ fit,r⟩

variable {G : Sorted s Q owner xs}

theorem Sorted.active (g : Sorted s Q owner xs) (p : Common h Q role dec R w m M V o owner)
    (q : Cell) (m : q∈xs) : s.line.desk.s.g.role (owner q)=.plus ∧ cells Q (owner q)=q := by
  obtain ⟨i,mi,eq⟩ := List.mem_map.mp (g.perm.subset m)
  have role : s.line.desk.s.g.role i=.plus := _root_.of_decide_eq_true (List.mem_filter.mp mi).2
  rw [←eq,p.inverse _ role];exact ⟨role,rfl⟩

theorem Sorted.view (g : Sorted s Q owner xs) (p : Common h Q role dec R w m M V o owner)
    (t : Target h Q role dec m M V o j) :
    ∃ vv, View h role j o vv xs owner dec R w M V
      (partner Q s role j).1 (partner Q s role j).2 := by
  obtain ⟨_,_,jmain,vv,project,fields⟩ := t
  refine ⟨vv,project,g.order,?_,fun q hq => (g.active p q hq).1,p.ordered,?_,jmain,?_,?_,fields⟩
  · intro i hi
    have live := h.reached.authorized.1.state.mounted.st.armed.ready.live.live hi
    have mem : i∈s.line.desk.domain .plus := List.mem_filter.mpr ⟨live,decide_eq_true hi⟩
    exact ⟨_,g.perm.symm.subset (List.mem_map_of_mem mem),p.inverse i hi⟩
  · intro q hq
    obtain ⟨plus,eq⟩ := g.active p q hq
    have val := (mainAxis sc).add (p.send ⟨_,plus⟩).main p.base.main
    rw [show s.line.desk.s.g.h (owner q)-s.line.desk.s.origin+s.line.desk.s.origin=
      s.line.desk.s.g.h (owner q) by grind only] at val
    have lt : Q.sender (owner q)=q.1 := congrArg Prod.fst eq
    have rt : Q.origin=q.2 := congrArg Prod.snd eq
    rw [←lt,←rt];exact val
  · intro q hq c
    have data := g.active p q hq
    have lt : Q.sender (owner q)=q.1 := congrArg Prod.fst data.2
    rw [←lt]
    exact (p.send ⟨_,data.1⟩).dig c
  intro q hq c
  have rt : Q.origin=q.2 := congrArg Prod.snd (g.active p q hq).2
  rw [←rt];exact p.base.dig _

theorem Sorted.labels (g : Sorted s Q owner xs) (p : Common h Q role dec R w m M V o owner) :
    ∀ q∈xs,q.1<m ∧ q.2<m := by
  intro q hq
  obtain ⟨plus,eq⟩ := g.active p q hq
  rw [←eq];exact ⟨(p.send ⟨_,plus⟩).live,p.base.live⟩

theorem listed (g : Sorted s Q owner xs) (p : Common h Q role dec R w m M V o owner)
    (targets : ∀j∈s.line.desk.domain role, Target h Q role dec m M V o j)
    (hdr : ∀j∈s.line.desk.shelf.axes, Header b n X s.line name j (Q.header j) ∧ 28≤Q.header j)
    (lo : 28≤l) (endAt : l+3*js.length≤n)
    (sub : js⊆s.line.desk.domain role) (data : Array.Holds X l (rows Q s role js)) :
    ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l js := by
  induction js generalizing l with
  | nil => exact ⟨lo,by omega,data 0 0 rfl⟩
  | cons j js ih =>
    have mj := sub List.mem_cons_self
    have ax := (List.mem_filter.mp mj).1
    have t := targets _ mj
    have a := hdr _ ax
    have first : X.ix l=Q.header j := data 0 _ rfl
    have left : X.ix (l+1)=(partner Q s role j).1 := data 1 _ rfl
    have right : X.ix (l+2)=(partner Q s role j).2 := data 2 _ rfl
    change Array.Holds X l (entry Q s role j ++ rows Q s role js) at data
    rw [List.length_cons] at endAt
    refine ⟨⟨ax,lo,by omega,?_,?_,?_,?_,?_⟩,
      ih (by omega) (by omega) (fun _ m => sub (List.mem_cons_of_mem _ m)) (Array.halves data).2⟩
    · rw [first];exact a.1
    · rw [first];exact a.2
    · rw [left];exact t.1
    · rw [right];exact t.2.1
    rw [left,right];exact g.view p t

theorem senderHeaders (g : Sorted s Q owner xs) (p : Common h Q role dec R w m M V o owner)
    (align : ∀ i, s.line.desk.s.g.role i=.plus → Q.sender i=Q.header i)
    (hdr : ∀j∈s.line.desk.shelf.axes, Header b n X s.line name j (Q.header j) ∧ 28≤Q.header j) :
    ∀ q∈xs, Header b n X s.line name (owner q) q.1 ∧ 28≤q.1 := by
  intro q hq
  obtain ⟨plus,eq⟩ := g.active p q hq
  have e : Q.header (owner q)=q.1 := (align _ plus).symm.trans (congrArg Prod.fst eq)
  rw [←e]
  exact hdr _ (h.reached.authorized.1.state.mounted.st.armed.ready.live.live plus)

#print axioms listed
#print axioms senderHeaders
#print axioms plusTarget
#print axioms idleTarget
#print axioms produce
end WordRAM.Native.Consult.Roster
