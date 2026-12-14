import PortDeepFrame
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

def pre (t : Table) := (load t ;;ₚ block [.lit 12 10,.lit 13 12]) ;;ₚ PortRefresh.twin false
def program (t : Table) := pre t ;;ₚ applyClock

theorem prepare (sc : Scalars P) (p : Ready t u R x st rr book b labels num past) :
    ∃y,Runs sc u (pre t) x y (1260*physical u.n+71) ∧
      (∀i,i<10 ∨ 48<i→y.index i=x.index i) ∧
      (∀i,i<12 ∨ 14≤i→y.value i=x.value i) ∧
      y.field=x.field ∧ y.result=x.result ∧
      Loaded y (physical u.n) (mark u.n R) (vault u.n R) ∧ key y 12=key x 10 := by
  obtain ⟨z,c,f,g⟩:=loadRun sc p.plan.space p.plan.arena p.plan.size p.reg p.bank.space.nonzero
  let z':=after sc z [.lit 12 10,.lit 13 12]
  have e : z'.index 12=10 := rfl
  have d : z'.index 13=12 := rfl
  obtain ⟨y,r,fr⟩:=PortRefresh.twinRun sc u false e d (by omega)
  have same (i) (m : i<12 ∨ 13<i) : y.index i=z.index i := by
    rw [fr.keep _ (by omega) (by omega)]
    simp only [z',after,act];rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  refine ⟨y,((c.seq (straight sc u z [.lit 12 10,.lit 13 12])).seq r).mono
    (by change _+2+8≤_;omega),fun i h=>(same i (by omega)).trans (f.same _ h),
    fun i h=>(fr.vals i h).trans (congrFun f.val _),
    fr.field.trans f.field,fr.res.trans f.res,
    ⟨(same _ (by decide)).trans g.dim,(same _ (by decide)).trans g.owners,
     (same _ (by decide)).trans g.labels,(same _ (by decide)).trans g.tags,
     (same _ (by decide)).trans g.output,(same _ (by decide)).trans g.marked⟩,?_⟩
  have k : key y 12=key z 10 := fr.copy
  rw [k,key,f.val];rfl

theorem run (sc : Scalars P)
    (p : Ready t u R x st rr book (b.bump δ) labels num past)
    (wide : 128≤header t)
    (net : Network u a tag w) (ports : Ports a tag w)
    (view : PortOwnerView.View a b tag labels)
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
  obtain ⟨y,c,idx,v,f,g,cur⟩:=applyRun sc u loaded (by unfold mark;omega) (by unfold mark;omega)
    net ports view dr mr words size old (amt.trans pay)
  exact ⟨y,(p₀.seq c).mono (by omega),
    ⟨fun i h=>(idx i (by omega)).trans (ix i h),f.trans field,g.trans res,
      fun i h k=>(v i k).trans (val i h)⟩,cur⟩

#print axioms prepare
#print axioms run

end PortDeep
