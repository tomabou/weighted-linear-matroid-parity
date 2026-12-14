import PortChartGaugeRiseCode

/-! Locate the indexed roster and fresh mask, copy the current spare logical key and orient the resident endpoints. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 450000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

variable {past : Nat→Nat}
open PortSignedCap (exclude)

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open ForestLine.Executable (Desk)
open PortSeat (Locator freshMask table)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
namespace Rise
variable {m r' b k₁ v₁' prim raw p₁ t₀ : Nat} {x₀ : Ctrl F P}

open PortRoster (Slot)
def ports := runUp 17 12 18 1 ;;ₚ runUp 25 23 18 1
def setOps : List Atom := [.get 17 17,.inc 25,.get 25 25,.mov 19 15,.mov 26 40,
  .lit 10 0,.lit 13 1,.lit 14 2,.lit 16 3]
def inform := ports ;;ₚ (block setOps ;;ₚ compareCode)
def informFee (N : Nat) := 8*N+26

structure New (x : Ctrl F P) (n R k d : Nat) (w : Books P) (j : Nat) : Prop
    extends Seen x 2 w j j where
  mask : x.index 25=freshMask n R k
  stop : x.index 26=links (vault n R) (physical n) d
  count : x.index 1=physical n
  tag : x.index 29=PortScanArena.mark n R
  role : x.index 27=PortRole.bank n R
  axis : x.index 18=2*k
  base : x.index 30=vault n R


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem probeRun {rr₀ : Slot} (sc : Scalars P) (u : Input F P)
    (hi : 49≤x.index 25) (code : x.index (x.index 17)=rr₀.code)
    (loc : x.index (x.index 25+1)=M) (word : x.index 18=2*k) :
    ∃v,Runs sc u (block setOps ;;ₚ compareCode) x v 20 ∧ Untouched x v 10 48 ∧
      v.index 14=2 ∧ v.index 15=x.index 15 ∧ v.index 19=x.index 15 ∧
      v.index 20=(orient rr₀ k).1 ∧ v.index 21=(orient rr₀ k).2 ∧
      v.index 25=M ∧ v.index 26=x.index 40 ∧ v.index 27=x.index 27 ∧ v.index 29=x.index 29 ∧
      v.index 18=2*k ∧ v.index 30=x.index 30 := by
  let a:=setI x 17 (x.index (x.index 17))
  let b:=setI a 25 (a.index 25+1)
  let c:=setI b 25 (b.index (b.index 25))
  let e:=after sc c [.mov 19 15,.mov 26 40,.lit 10 0,.lit 13 1,.lit 14 2,.lit 16 3]
  have bit : c.index 25=M:=by
    have aa : a.index 25=x.index 25:=rfl
    unfold c b
    rw [set_eq,set_eq,aa,set_ne _ _ (by omega)]
    unfold a;rw [set_ne _ _ (by omega),loc]
  have doIt : Runs sc u (block setOps) x e 9:=straight sc u x setOps
  have look : e.index 17=rr₀.code:=code
  have read:=compareRun sc u rr₀ look rfl rfl rfl rfl
  let y:=allocated e rr₀
  have hold (i : Nat) (s : i<10 ∨ 49≤i) : y.index i=x.index i:=by
    unfold y
    rw [allocated.keep _ _ _ (by omega)]
    simp only [e,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have plain (x : Ctrl F P) (q : Slot) :
      (allocated x q).field=x.field ∧ (allocated x q).value=x.value ∧
        (allocated x q).result=x.result:=by
    unfold allocated
    split <;>exact ⟨rfl,rfl,rfl⟩
  have hr:=plain e rr₀
  refine ⟨y,doIt.seq read,⟨fun _ l=>hold _ (by omega),hr.1,hr.2.1,hr.2.2⟩,?_,?_,?_,
    allocated.left e _ word,allocated.right e _ word,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold y;rw [allocated.keep _ _ _ (by decide)]
  · rfl
  · rfl
  · rfl
  · exact bit
  · rfl
  · rfl
  · rfl
  · exact word
  rfl

theorem informRun (sc : Scalars P) (p : Stage x t u R (vault u.n R) v₀ k)
    (point : Locator x u.n R) (encode : PortRoster.Encoded t u rr x) (tip : 2*k+1<physical u.n)
    (link : v₁.link (Desk.spare v₀.cs)=orient (rr (2*k)) k) :
    ∃y,Runs sc u inform x y (informFee (physical u.n)) ∧
      Untouched x y 10 48 ∧ New y u.n R k v₀.cs.length v₁ (Desk.spare v₀.cs) := by
  obtain ⟨a,b,d⟩:=runUpRun sc u x 17 12 18 1 (by decide) (by unfold guard;omega)
    (by decide) (by decide)
  obtain ⟨m,c,f⟩:=runUpRun sc u a 25 23 18 1 (by decide) (by unfold guard;omega)
    (by decide) (by decide)
  rw [d.kept 18 (by decide) (by decide),p.tip] at c f
  rw [d.kept 23 (by decide) (by decide),p.locator,Nat.mul_one] at f
  have top:=PortFreshBank.before t u
  have hi : 49≤extent t u:=by unfold extent positions queueBase PortChart.flags archive;omega
  have big:49≤vault u.n R:=by
    have z:=space (n:=u.n) (by unfold physical at tip;omega) (Nat.zero_le _) R
    have :=z.upper
    omega
  have same (i : Nat) (e : i≠11 ∧ i≠17 ∧ i≠25) : m.index i=x.index i :=
    (f.kept _ e.1 e.2.2).trans (d.kept _ e.1 e.2.1)
  have pos : m.index 17=extent t u+2*k:=by
    rw [f.kept _ (by decide) (by decide),d.out,p.roster,p.tip,Nat.mul_one]
  have key : m.index (m.index 17)=(rr (2*k)).code:=by
    rw [pos,same _ (by omega),encode _ (by change _<physical u.n;omega)]
  have loc : m.index (m.index 25+1)=freshMask u.n R k:=by
    rw [f.out,same _ (by omega)]
    exact point.support _ tip

  have q :=f.out
  have low : 49≤m.index 25:=by omega
  obtain ⟨y,op,unch,h14,h15,h19,h20,h21,h25,h26,h27,h29,h18,h30⟩:=
    probeRun sc u low key loc ((same _ (by decide)).trans p.tip)
  rw [p.tip] at b
  have fg:=d.toSame.trans f.toSame
  rw [←link] at h20 h21
  exact ⟨y,((b.seq c).seq op).mono (by unfold informFee;omega),
    ⟨fun _ e=>(unch.same _ e).trans (same _ (by omega)),unch.field.trans fg.field,
      unch.val.trans fg.val,unch.res.trans fg.res⟩,
    ⟨h14,h15.trans ((same 15 (by decide)).trans p.fresh),
      h19.trans ((same 15 (by decide)).trans p.fresh),h20,h21⟩,h25,
    h26.trans ((same 40 (by decide)).trans p.stop), (unch.same _ (by decide)).trans
      ((same _ (by decide)).trans p.dim),h29.trans ((same _ (by decide)).trans p.tag),
    h27.trans ((same _ (by decide)).trans p.role),h18,h30.trans ((same _ (by decide)).trans p.mine)⟩

#print axioms informRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
