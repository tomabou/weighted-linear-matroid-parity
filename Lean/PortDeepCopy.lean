import PortDeepLive
import PortShadowBirth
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

def attach (t : Table) := ((readCmd t ;;ₚ atStep 23 30 8) ;;ₚ PortRoster.prep t)
def transfer (t : Table) (fromCache : Bool) := (attach t ;;ₚ
  block (if fromCache then [.mov 12 23,.mov 13 10] else [.mov 12 10,.mov 13 23])) ;;ₚ
  PortShadow.dense

structure Copied (x y : Ctrl F P) (U D N : Nat) : Prop where
  ix : ∀i,i<10∨48<i→y.index i=x.index i
  val : ∀i,i<D∨D+2*N≤i→y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  read : ∀j<N,key y (ptr D j)=key x (ptr U j)

theorem attachRun (sc : Scalars P) (p : Ready t u R x st rr book b labels num past)
    (wide : 128≤header t) :
    ∃y,Runs sc u (attach t) x y (477*physical u.n+71) ∧
      Untouched x y 10 48 ∧ y.index 23=base (vault u.n R) (physical u.n) ∧
      y.index 10=queueBase t u := by
  obtain ⟨z,m,f,h⟩:=readRun sc p.plan.space p.plan.arena p.plan.size p.reg p.bank.space.nonzero
  obtain ⟨v,c,r⟩:=atRun sc u z 23 30 8 (by decide) (by decide)
  have keep (i : Nat) (a : i<10∨48<i) := (r.fix i (by omega) (by omega)).trans (f.same _ a)
  have ord:=PortScanArena.order t u
  have low:=PortScanArena.below t u
  have lay : PortRoster.Layout t u v := by
    refine ⟨(keep _ (by omega)).trans p.plan.space.dim,
      (keep _ (by omega)).trans p.plan.space.pairs,p.plan.space.small,?_⟩
    rw [keep _ (by omega)];exact p.plan.space.room
  obtain ⟨y,k,a,j⟩:=PortRoster.prepRun sc lay
  refine ⟨y,((m.seq c).seq k).mono ?_,⟨fun i h=>(a.same _ (by omega)).trans (keep i h),
    a.field.trans (r.field.trans f.field),a.val.trans (r.val.trans f.val),a.res.trans (r.res.trans f.res)⟩,
    ?_,j.left⟩
  · rw [h.dim];unfold readFee PortScanMeta.fee physical;omega
  rw [a.same _ (by decide),r.sum,h.mine,h.dim]
  unfold base;omega

theorem transferRun (sc : Scalars P) (p : Ready t u R x st rr book b labels num past)
    (wide : 128≤header t) (fromCache : Bool) :
    let H₀:=base (vault u.n R) (physical u.n)
    let P₀:=queueBase t u
    ∃y,Runs sc u (transfer t fromCache) x y (488*physical u.n+75) ∧
      Copied x y (if fromCache then H₀ else P₀) (if fromCache then P₀ else H₀) (physical u.n) := by
  obtain ⟨v,c,f,l,r⟩:=attachRun sc p wide
  let ops : List Atom := if fromCache then [.mov 12 23,.mov 13 10] else [.mov 12 10,.mov 13 23]
  let z:=after sc v ops
  have e : Runs sc u (block ops) v z 2 := by
    cases fromCache <;> exact straight sc u v _
  have same (i : Nat) (h : i<10∨48<i) : z.index i=x.index i := by
    rw [←f.same _ h]
    cases fromCache <;> simp only [z,ops,Bool.false_eq_true,↓reduceIte,after,act] <;>
      rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have gate : z.index 12=(if fromCache then base (vault u.n R) (physical u.n) else queueBase t u) := by
    cases fromCache
    · exact r
    · exact l
  have aim : z.index 13=(if fromCache then queueBase t u else base (vault u.n R) (physical u.n)) := by
    cases fromCache
    · exact l
    · exact r
  have sep := p.bank.space.upper
  have h:=PortRole.space p.plan.arena wide
  have ord:=PortScanArena.order t u
  have low:=PortScanArena.below t u
  obtain ⟨y,g,b⟩:=PortShadow.denseRun sc u ((same 1 (by decide)).trans p.plan.size) gate aim
    (by cases fromCache <;> simp only [Bool.false_eq_true,↓reduceIte,base] <;> omega)
  have values : z.value=x.value := by cases fromCache <;> exact f.val
  refine ⟨y,((c.seq e).seq g).mono (by omega),
    fun i h=>(b.ix _ (by omega)).trans (same _ h),
    fun i h=>(b.val _ h).trans (congrFun values _),?_,?_,?_⟩
  · rw [b.field];cases fromCache <;>exact f.field
  · rw [b.res];cases fromCache <;>exact f.res
  intro i hi
  rw [b.read _ hi,key,values];rfl

#print axioms attachRun
#print axioms transferRun

end PortDeep
