import PortChartOldPay

/-! The actual old crossing endpoint has precisely the signed price
of the exchanged real pairs measured from its old bud anchor. -/
namespace PortChart.Exit.OldCross
open Lean.Grind ParityCode ParityPrice ParityBud
open ForestLine.Executable
open ParityShieldPort (depth)
open ParityProgressWitness (height)
open Reopen (tip bud H)
open Reopen.Gauge (start ancestorPay)
open Reopen.Gauge.Spine (localPay)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {sc : Scalars P} {h : Harvest F P}
  {k l y z : Nat}

theorem depthCell (a : h.Sound sc u s w) (mk : k∈h.ledger.cs) (ml : l∈h.ledger.cs)
    (yin : h.ledger.sets k y=true) (zout : h.ledger.sets k z=false) :
    (if h.ledger.sets l y then h.ledger.q l else 0) =
    (if h.ledger.sets l (bud h.ledger k) then h.ledger.q l else 0)+
    (if l=k then h.ledger.q k else 0)+
    (if h.ledger.sets l y=h.ledger.sets l z then 0 else fee h.ledger k l) := by
  let W := h.ledger
  obtain ⟨tk,bk,_⟩ := ownSides a mk
  obtain ⟨tl,bl,_⟩ := ownSides a ml
  by_cases eq : l=k
  · subst l
    rw [yin,bk,zout]
    simp [fee]
    grind
  have same := twinSame a ml mk eq
  have sides := twinSame a mk ml (Ne.symm eq)
  rcases a.cards.shape.lam _ mk _ ml with below|above|apart
  · have both : W.sets l y=true := below _ yin
    have b : W.sets l (bud W k)=true := same.symm.trans (below _ tk)
    have no : W.sets k (tip W l)≠true := fun t=>
      Bool.false_ne_true (bl.symm.trans (below _ (sides.symm.trans t)))
    change (if W.sets l y then W.q l else 0)=_
    rw [both,show h.ledger.sets l (bud h.ledger k)=true from b]
    have zero : fee W k l=0 := ite_eq_right (fun n=>no n.2)
    rw [show fee h.ledger k l=0 from zero,ite_eq_right eq]
    split <;> grind
  · have bo : W.sets l (bud W k)=false :=
      Bool.eq_false_iff.mpr (fun t=>Bool.false_ne_true (bk.symm.trans (above _ t)))
    have zo : W.sets l z=false :=
      Bool.eq_false_iff.mpr (fun t=>Bool.false_ne_true (zout.symm.trans (above _ t)))
    have yes : W.sets k (tip W l)=true := above _ tl
    have feeEq : fee W k l=W.q l := ite_eq_left ⟨eq,yes⟩
    rw [show h.ledger.sets l (bud h.ledger k)=false from bo,show h.ledger.sets l z=false from zo,
      show fee h.ledger k l=h.ledger.q l from feeEq,ite_eq_right eq]
    cases p : h.ledger.sets l y <;> simp [p] <;> grind
  · have yl : W.sets l y=false := apart _ yin
    have b : W.sets l (bud W k)=false := same.symm.trans (apart _ tk)
    have no : W.sets k (tip W l)≠true := fun t=>
      Bool.false_ne_true ((apart _ t).symm.trans tl)
    have zero : fee W k l=0 := ite_eq_right (fun t=>no t.2)
    rw [show h.ledger.sets l y=false from yl,show h.ledger.sets l (bud h.ledger k)=false from b,
      ite_eq_right eq,show fee h.ledger k l=0 from zero]
    split <;> grind

theorem depthCross (a : h.Sound sc u s w) (mk : k∈h.ledger.cs)
    (yin : h.ledger.sets k y=true) (zout : h.ledger.sets k z=false) :
    depth h.ledger.sets h.ledger.q h.ledger.cs y =
      depth h.ledger.sets h.ledger.q h.ledger.cs (bud h.ledger k) +
      h.ledger.q k + sep h.ledger.sets (fee h.ledger k) h.ledger.cs y z := by
  let W := h.ledger
  suffices ∀ (ls : List Nat),ls.Nodup→ls⊆W.cs→
      depth W.sets W.q ls y=depth W.sets W.q ls (bud W k)+
        (if k∈ls then W.q k else 0)+sep W.sets (fee W k) ls y z by
    rw [this _ a.phase.base.escrow.unique (fun _ m=>m),ite_eq_left mk]
  intro ls
  induction ls with
  | nil => intro _ _;simp [depth,sep];grind
  | cons l ls ih =>
    intro nd sub
    obtain ⟨fresh,nts⟩ := List.nodup_cons.mp nd
    rw [depth,depth,sep,ih nts (fun _ m=>sub (List.mem_cons_of_mem _ m))]
    have p := depthCell a mk (sub List.mem_cons_self) yin zout
    change (if W.sets l y then W.q l else 0) = _ at p
    rw [p]
    by_cases e : l=k
    · subst l
      simp only [ite_eq_left rfl,ite_eq_right fresh,ite_eq_left (show k∈k::ls from List.mem_cons_self)]
      grind
    simp only [ite_eq_right e,List.mem_cons,or_iff_right (Ne.symm e)]
    grind

theorem costCorrection (Q R : Nat→Nat→Lex P) (S : Nat→Bool) (d : Lex P)
    (es : List (Nat×Nat))
    (eq : ∀ p∈es,Q p.1 p.2 = R p.1 p.2+(if S p.1=S p.2 then 0 else d)) :
    cost Q es=cost R es+copies d (ParityBud.crosses S es) := by
  induction es with
  | nil => simp only [cost,ParityBud.crosses,copies];grind
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [cost,cost,ParityBud.crosses,eq _ List.mem_cons_self,
      ih (fun _ m=>eq _ (List.mem_cons_of_mem _ m))]
    by_cases z : S x=S y
    · simp only [Prod.fst,Prod.snd,ite_eq_left z,Nat.zero_add]
      grind
    simp only [Prod.fst,Prod.snd,ite_eq_right z,copies,Nat.one_add]
    grind

theorem adjusted (a : h.Sound sc u s w) (mk : k∈h.board.new)
    (cross : h.crossSite k y) :
    cost (sep h.ledger.sets (fee h.ledger k) h.ledger.cs) (edges h) =
    price (localPay h.ledger k) h.sites+
      (sep h.ledger.sets (fee h.ledger k) h.ledger.cs y (h.board.matching y)-h.ledger.p y) := by
  let W := h.ledger
  let S := W.sets k
  let f := fee W k
  let m := h.board.matching
  let Q := sep W.sets f W.cs
  let p := localPay W k
  let R := fun i j=>p i+p j
  let d := Q y (m y)-W.p y
  have m₀ := (a.visitedFee mk).1
  obtain ⟨i,c,unique⟩ := a.crossing mk
  have which (j) (c : h.crossSite k j) : j=y := (unique j c).trans (unique y cross).symm
  have here : ∀ e∈edges h,Q e.1 e.2=R e.1 e.2+(if S e.1=S e.2 then 0 else d) := by
    intro e me
    by_cases same : S e.1=S e.2
    · have ee : Q e.1 e.2=R e.1 e.2 := edgeEqual a m₀ same (edgeTight a me)
      rw [ite_eq_left same,ee]
      change R e.1 e.2=R e.1 e.2+0
      grind
    rw [ite_eq_right same]
    have c := chooseInside a me same
    have out := which _ c
    change (if S e.1 then e.1 else e.2)=y at out
    obtain ⟨_,_,e12,e21⟩ := edgeEnds a me
    by_cases inRow : S e.1=true
    · have kx : e.1=y := by simpa only [ite_eq_left inRow] using out
      have ky : e.2=m y := e12.symm.trans (congrArg m kx)
      rw [kx,ky]
      change Q y (m y)=p y+p (m y)+d
      simp only [p,localPay,cross.2.1,ite_true,cross.2.2,Bool.false_eq_true,ite_false,d]
      grind
    have ky : e.2=y := by simpa only [ite_eq_right inRow] using out
    have kx : e.1=m y := e21.symm.trans (congrArg m ky)
    rw [kx,ky]
    change Q (m y) y=p (m y)+p y+d
    rw [show Q (m y) y=Q y (m y) from ParityTight.sep_symm _ _ _ _ _]
    simp only [p,localPay,cross.2.1,ite_true,cross.2.2,Bool.false_eq_true,ite_false,d]
    grind
  have prices : cost R (edges h)=price p h.sites := by
    rw [ParityTight.eq_edges p R (fun _ _=>rfl),price_perm _ (edgeUse a).1]
  change cost Q (edges h)=price p h.sites+d
  rw [costCorrection Q R S d _ here,prices,countNew a mk,copies,copies]
  grind

theorem oldCrossPrice (a : h.Sound sc u s w) (mk : k∈h.board.new)
    (cross : h.crossSite k y) :
    H h.ledger y-Reopen.Gauge.start h.ledger k=price h.board.a (h.cutReal k) := by
  let W := h.ledger
  let m := h.board.matching
  have mem := (a.visitedFee mk).1
  have q := (ownSides a mem).2.2
  have eq := adjusted a mk cross
  rw [sumFees a,priceFees a mk] at eq
  have depth := depthCross a mem cross.2.1 cross.2.2
  unfold Reopen.Gauge.start ancestorPay H height
  rw [depth]
  grind

theorem budBelow (a : h.Sound sc u s w) (mk : k∈h.ledger.cs)
    (yin : h.ledger.sets k y=true) :
    ∀ l∈h.ledger.cs,h.ledger.sets l (bud h.ledger k)=true → h.ledger.sets l y=true := by
  intro l ml on
  obtain ⟨tk,bk,_⟩ := ownSides a mk
  by_cases eq : l=k
  · subst l
    exact False.elim (Bool.false_ne_true (bk.symm.trans on))
  rcases a.cards.shape.lam _ mk _ ml with q|q|apart
  · exact q _ yin
  · exact False.elim (Bool.false_ne_true (bk.symm.trans (q _ on)))
  have same := twinSame a ml mk eq
  exact False.elim (Bool.false_ne_true ((apart _ tk).symm.trans (same.trans on)))

theorem oldCrossAnchor (a : h.Sound sc u s w) (busy : h.Busy u) (mk : k∈h.board.new) :
    ∃ y, h.crossSite k y ∧ y∈h.walk ∧ Reopen.Gauge.exposed h.front.desk.shelf h.ledger k y ∧
      H h.ledger y-Reopen.Gauge.start h.ledger k=price h.board.a (h.cutReal k) := by
  obtain ⟨y,cross,_⟩ := a.crossing mk
  have reach := (a.crossWire cross).1
  have eq := oldCrossPrice a mk cross
  have mem := (a.visitedFee mk).1
  have nonzero : price h.board.a (h.cutReal k) ≠ 0 := by
    intro contra
    have v := a.visitedNonzero busy mk
    have neg := reverseSigned (L:=h.cutReal k) (fun i mi=>a.flipped (List.mem_filter.mp mi).1)
    apply v
    rw [show (h.board.R++h.board.Z).filter (h.board.zones k)=h.cutReal k from rfl,neg,contra]
    grind
  have noBud : h.board.matching y≠bud h.ledger k := by
    intro isBud
    have wire := (a.crossWire cross).2.2.2
    rw [isBud,ParityTight.sep_symm,ParityShieldPort.diff (budBelow a mem cross.2.1)] at wire
    apply nonzero
    rw [←eq]
    unfold Reopen.Gauge.start ancestorPay H height
    grind
  exact ⟨y,cross,reach,a.crossExposed cross noBud,eq⟩

#print axioms oldCrossPrice
#print axioms oldCrossAnchor
end PortChart.Exit.OldCross
