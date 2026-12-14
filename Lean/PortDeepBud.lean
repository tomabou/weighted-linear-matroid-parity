import PortDeepPlant
import PortShadowStatic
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
open PortSwing (read plusRun Point)
open PortRefresh (Freshened emit emitRun)
open PortShadow (prefresh prefreshRun route routeRun plant plantRun)
variable {ys : List Nat}

def bud := (hop 23 1 16 ;;ₚ block [.get 23 23]) ;;ₚ hop 23 1 8
def shoots (t : Table) := ((prefresh t ;;ₚ bud) ;;ₚ route) ;;ₚ emit
def sprout (t : Table) := plant t ;;ₚ shoots t

theorem budRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N)
    (pre : x.index 23=R+282*N) (reg : x.index (R+298*N)=V) (wide : 128≤R) :
    ∃y,Runs sc u bud x y (30*N+5) ∧ Point x y 23 ∧ y.index 23=base V N := by
  obtain ⟨g,a,e,h⟩:=plusRun sc u x 23 1 16 (by decide) (by decide) (by decide)
  obtain ⟨b,r,l,v⟩:=read sc u g 23
  obtain ⟨y,s,w,m⟩:=plusRun sc u b 23 1 8 (by decide) (by decide) (by decide)
  have n : b.index 1=N:=((e.trans l).same _ (by decide) (by decide)).trans dim
  rw [dim] at a
  rw [n] at s
  refine ⟨y,((a.seq r).seq s).mono (by omega),(e.trans l).trans w,?_⟩
  rw [m,n,v,h,dim,pre,e.same _ (by omega) (by omega),
    show R+282*N+N*16=R+298*N by omega,reg]
  unfold base;omega

theorem over (hn : 0<n) (R : Nat) : R+312*physical n≤vault n R := by
  have w:=FiveBound.width_pos hn
  have p : 1≤physical n:=by unfold physical;omega
  have := Nat.mul_le_mul_left (physical n) (Nat.mul_le_mul p w)
  unfold vault
  omega

theorem shootsRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (raw : PortFreshBank.Stored t u x (k::ys))
    (size : x.index 1=physical u.n) (gate : x.index 25=m)
    (small : m<physical u.n) (fresh : 2*k+1<physical u.n) (wide : 128≤header t)
    (reg : x.index (R+298*physical u.n)=vault u.n R) :
    ∃y,Runs sc u (shoots t) x y (532*physical u.n+122) ∧
      Freshened x y (ptr (queueBase t u) m)
        (ptr (base (vault u.n R) (physical u.n)) (2*k)) := by
  have lo:=(PortRole.space ar wide).2.2
  have high:=over (n:=u.n) (by have:=sp.legal;omega) R
  have below:=(PortRole.space ar wide).2.1
  have := PortScanArena.order t u
  obtain ⟨b,c,g,p,tip,a₀⟩:=prefreshRun sc sp ar raw size
  obtain ⟨e,v,q,atV⟩:=budRun sc u ((g.same _ (by decide)).trans size) a₀
    ((g.same _ (by omega)).trans reg) lo
  obtain ⟨j,r,l,src,dst⟩:=routeRun sc u e ((q.same _ (by decide) (by decide)).trans p) atV
    ((q.same _ (by decide) (by decide)).trans ((g.same _ (by decide)).trans gate))
    ((q.same _ (by decide) (by decide)).trans tip)
  obtain ⟨y,s,out⟩:=emitRun sc u j src dst (by unfold ptr base;omega)
  have val:=l.val.trans (q.val.trans g.val)
  exact ⟨y,(((c.seq v).seq r).seq s).mono (by omega),fun i h=>(out.keep i h).trans
    ((l.same i h).trans ((q.same i (by omega) (by omega)).trans (g.same i h))),
    out.field.trans (l.field.trans (q.field.trans g.field)),
    out.res.trans (l.res.trans (q.res.trans g.res)),
    fun _ m=>(out.vals _ m).trans (congrFun val _),
    out.tip.trans (by rw [key,val];rfl),out.bud.trans (by rw [key,val];rfl)⟩

#print axioms budRun
#print axioms over
#print axioms shootsRun

end PortDeep
