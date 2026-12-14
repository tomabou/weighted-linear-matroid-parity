import PortDeepReset
import PortOwnerAwake
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)
open PortGauge.Trim.Yard.Files.Repair (Registry Root readCmd readRun readFee)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files (priceAt)
open FiveStore (Store)
variable {b : Desk F P} {labels : Nat→Option Nat} {rr : PortRoster.Roster}
  {book : Books P} {num past : Nat→Nat} {st : Store F}
open PortEpoch.Later (Live Toll)
open PortChart.Exit.SignedSweep (Pulse Flags)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {e₁ : Store F} {X₁ : PortPrefix.Book F P} {g₁ : Live t sc u X₁ x}
theorem Flip.slopeAtAwake (h : Flip x y T N V N) (dir : Directory T N x b.s)
    (marks : Mirror x N (roles T N) V labels) (lo : 49≤T) (up : T+25*N≤V)
    (view : PortOwnerView.AwakeView a b tag labels)
    (words : ∀i∈a.shelf.axes,x.index (roles T N+i)=code (a.s.g.role i))
    (size : ∀i∈a.shelf.axes,i<N) (i : Nat) (hi : i∈a.shelf.axes) :
    rate y T N i=slope a tag i := by
  have eq (j : Nat) (hj : j∈a.shelf.axes) : y.index (roles T N+j)=code (a.s.g.role j) := by
    have m:=size _ hj
    rw [h.ix _ (by unfold roles;omega)
      (by unfold roles address mirror owner;intro k l;omega),words _ hj]
  rw [rate,word,h.marker dir marks lo up (size i hi),view.tags _ hi,eq i hi,slope]
  cases lab : tag (a.s.g.block i) with
  | none =>
    change decode (choose 0 _ _ _)=_
    rw [choose,ite_eq_left (Or.inl rfl),decodeCode]
  | some d =>
    have md := (view.anchors _ _ ((view.tags i hi).trans lab)).1
    change decode (choose (roles T N+d) _ _ (y.index (roles T N+d)))=_
    rw [eq d md,choose]
    by_cases e : i=d
    · subst d
      rw [ite_eq_left (Or.inr rfl),decodeCode];simp
    · rw [ite_eq_right (by unfold roles;omega),flipCode,decodeCode]
      simp only [ite_eq_right e]

theorem applyAwakeRun (sc : Scalars P) (u : Input F P) (g : Loaded x N T V)
    (lo : 49≤T) (up : T+25*N≤V)
    (net : Network u a tag w) (ports : Ports a tag w)
    (view : PortOwnerView.AwakeView a b tag labels) (dir : Directory T N x b.s)
    (marks : Mirror x N (roles T N) V labels)
    (words : ∀i∈a.shelf.axes,x.index (roles T N+i)=code (a.s.g.role i))
    (size : ∀i∈a.shelf.axes,i<N)
    (prev : Accurate x (base V N) a w) (pay : key x 12=δ) :
    ∃y,Runs sc u applyClock x y (57*N+15) ∧
      (∀i,i<10 ∨ 29<i → y.index i=x.index i) ∧
      (∀i,i<base V N ∨ base V N+2*N≤i → y.value i=x.value i) ∧
      y.field=x.field ∧ y.result=x.result ∧
      Accurate y (base V N) (a.bump δ) (w.tick a tag δ) := by
  obtain ⟨z,c,f⟩ := swapRaw sc u g.dim g.owners g.labels lo (by omega)
  have save (j : Nat) (e : j<24 ∨ j=28) : z.index j=x.index j :=
    f.ix _ (by omega) (by unfold owner address mirror;intro k l;omega)
  obtain ⟨z',r,s⟩ := pulseRun sc u ((save 1 (by decide)).trans g.dim)
    ((save 28 (by decide)).trans g.marked) ((save 21 (by decide)).trans g.tags)
    lo (by unfold base;omega) ((save 23 (by decide)).trans g.output) (f.safe dir marks lo up)
  obtain ⟨v,c',d⟩ := swapRaw sc u ((s.same 1 (by decide)).trans ((save _ (by decide)).trans g.dim))
    ((s.same 19 (by decide)).trans ((save _ (by decide)).trans g.owners))
    ((s.same 20 (by decide)).trans ((save _ (by decide)).trans g.labels)) lo (by omega)
  refine ⟨v,((c.seq r).seq c').mono (by omega),restored f s d lo (by omega),
    fun j h=>(congrFun d.val j).trans ((s.val j h).trans (congrFun f.val j)),
    d.field.trans (s.field.trans f.field),d.res.trans (s.res.trans f.res),?_⟩
  intro i hi
  change i∈a.shelf.axes at hi
  have same (j) : key v j=key z' j := by unfold key;rw [d.val]
  rw [same,s.affects _ (size i hi),f.slopeAtAwake dir marks lo up view words size i hi,
    allHeights net ports hi δ]
  have src (j) : key z j=key x j := by unfold key;rw [f.val]
  rw [src,src,pay,prev i hi]

theorem runAwake (sc : Scalars P)
    (p : Ready t u R x st rr book (b.bump δ) labels num past)
    (wide : 128≤header t)
    (net : Network u a tag w) (ports : Ports a tag w)
    (view : PortOwnerView.AwakeView a b tag labels)
    (prev : Exact u.n R x a w) (pay : key x 10=δ) :
    ∃ y,Runs sc u (program t) x y (1320*physical u.n+92) ∧
      Frame x y R u.n ∧ Exact u.n R y (a.bump δ) (w.tick a tag δ) := by
  obtain ⟨z,p₀,ix,val,field,res,loaded,amt⟩:=prepare sc p
  have lo:=(PortRole.space p.plan.arena wide).2.2
  have gap:=p.bank.space.upper
  have pos:=p.bank.space.nonzero
  have dr : Directory (mark u.n R) (physical u.n) z b.s :=
    (show Directory (mark u.n R) (physical u.n) x b.s from ⟨p.bank.dir.slots,
      ⟨p.bank.dir.links.prev,p.bank.dir.links.gate,p.bank.dir.links.name⟩⟩).copy
        (fun _ h _=>ix _ (by unfold mark at h;omega))
  have eq : roles (mark u.n R) (physical u.n)=PortRole.bank u.n R := by
    unfold roles mark PortRole.bank;omega
  have mr : Mirror z (physical u.n) (roles (mark u.n R) (physical u.n))
      (vault u.n R) labels := by
    rw [eq]
    refine ⟨fun i h=>(ix _ (by unfold mirror;omega)).trans (p.bank.keys.mark i h),
      fun i h=>(ix _ ?_).trans (p.bank.keys.addr i h)⟩
    unfold PortGauge.Trim.Yard.Files.Repair.auxBase;omega
  have words (i) (h : i∈a.shelf.axes) :
      z.index (roles (mark u.n R) (physical u.n)+i)=code (a.s.g.role i) := by
    rw [eq,ix _ (by unfold PortRole.bank;omega),←view.roles]
    exact p.plan.words i (show i∈b.shelf.axes by rwa [view.shelf])
  have size (i) (h : i∈a.shelf.axes) : i<physical u.n :=
    p.plan.bound i (show i∈b.shelf.axes by rwa [view.shelf])
  have old : Exact u.n R z a w := by
    intro i h
    rw [←prev i h]
    unfold key
    rw [val _ (by unfold ptr base;omega),val _ (by unfold ptr base;omega)]
  obtain ⟨y,c,idx,v,f,g,cur⟩:=applyAwakeRun sc u loaded (by unfold mark;omega) (by unfold mark;omega)
    net ports view dr mr words size old (amt.trans pay)
  exact ⟨y,(p₀.seq c).mono (by omega),
    ⟨fun i h=>(idx i (by omega)).trans (ix i h),f.trans field,g.trans res,
      fun i h k=>(v i k).trans (val i h)⟩,cur⟩

open PortChart.Exit (Station)
open PortOwnerView (AwakeView)
theorem refreshedAwake (view : AwakeView a b tag labels) (w : Books P) :
    AwakeView (priced a w) (priced b w) tag labels :=
  ⟨view.shelf,rfl,view.roles,view.side,view.candidate,view.active,view.owns,view.together,
    view.prev,view.gate,view.tags,view.anchors⟩

theorem freshenAwakeRun (h : Station sc u f w) (p : Ready t u R x st rr w b labels num past)
    (wide : 128≤header t) (view : AwakeView f.desk b f.mark labels)
    (old : Exact u.n R x f.desk w) (sign : PortShadow.Signed u.n R x f.desk w) :
    ∃y,Runs sc u (transfer t true) x y (488*physical u.n+75) ∧ Spill t u R x y ∧
      Ready t u R y st rr w (priced b w) labels num past ∧
      AwakeView h.freshen.desk (priced b w) f.mark labels ∧
      Exact u.n R y h.freshen.desk w ∧ PortShadow.Signed u.n R y h.freshen.desk w := by
  have o : Exact u.n R x b w := fun i hi=>old _ (view.shelf ▸ hi)
  have s : PortShadow.Signed u.n R x b w := fun i hi=>sign _ (view.shelf ▸ hi)
  obtain ⟨y,r,c⟩:=spillRun sc p wide
  refine ⟨y,r,c,c.ready p wide o,refreshedAwake view w,?_,?_⟩
  · intro i hi
    exact c.exact p wide o i (show i∈b.shelf.axes from view.shelf.symm ▸ (show i∈f.desk.shelf.axes from hi))
  intro i hi
  exact c.signed p wide s i (show i∈b.shelf.axes from view.shelf.symm ▸ (show i∈f.desk.shelf.axes from hi))

#print axioms Flip.slopeAtAwake
#print axioms applyAwakeRun
#print axioms runAwake
#print axioms refreshedAwake
#print axioms freshenAwakeRun

end PortDeep
