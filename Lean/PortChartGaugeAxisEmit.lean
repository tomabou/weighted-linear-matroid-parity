import PortChartGaugeAxisGates

/-! The reverse gate pass emits either T or C, using the physical orientation word and two physical raw endpoints. -/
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

set_option maxHeartbeats 2200000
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

namespace Axis
open PortChart.Replay (many manyRun)
open Form (write writeRun)
open Backup (tape)
variable {a₀ : Nat} {ds : List Nat} {o : Nat} {tag side : Bool}

variable {gs : List (Gate Nat)} {g : Gate Nat}

def gates (side : Bool) := loop (.le 36 21) (emit side)
def suffix (side : Bool) := block [.mov 36 18] ;;ₚ gates side

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem emitRun (sc : Scalars P) (u : Input F P) (side : Bool)
    (pos : x.index 36=J+7) (lo : 49≤J) (a : Face x J g)
    (out : x.index 27=X) (sep : J+7≤X) :
    ∃y,Runs sc u (emit side) x y 18 ∧ Sent x y X [endpoint side g] ∧ y.index 36=J := by
  obtain ⟨m,p,f,c,j,tip,bud,mode,zero⟩ := pullRun sc u X pos lo a
  cases z : g.tipRow
  · have b : ¬test m (.le 30 34) := by rw [test,mode,zero,z];decide
    obtain ⟨y,q,h,d,r,k⟩ := writeRun sc u (port (!side)) 1 (c.trans out) (by omega)
    have eq : m.index (port (!side))=endpoint side g := by
      cases side <;> simp [endpoint,port,tip,bud,PortTwin.tip,PortTwin.bud,z]
    exact ⟨y,p.seq (Runs.no b q (write (port side) 1)),Sent.prefix f
      ⟨h,⟨r.trans eq,trivial⟩,d⟩,(k _ (by decide) (by omega)).trans j⟩
  have b : test m (.le 30 34) := by rw [test,mode,zero,z];decide
  obtain ⟨y,q,h,d,r,k⟩ := writeRun sc u (port side) 1 (c.trans out) (by omega)
  have eq : m.index (port side)=endpoint side g := by
    cases side <;> simp [endpoint,port,tip,bud,PortTwin.tip,PortTwin.bud,z]
  exact ⟨y,(p.seq (Runs.yes b q (write (port (!side)) 1))).mono (by decide),Sent.prefix f
    ⟨h,⟨r.trans eq,trivial⟩,d⟩,(k _ (by decide) (by omega)).trans j⟩

theorem gatesRun (sc : Scalars P) (u : Input F P) (side : Bool)
    (pos : x.index 36=E) (last : x.index 21=J)
    (lo : 49≤J) (e : E=J+7*gs.length) (a : stack x E gs)
    (out : x.index 27=X) (sep : E≤X) :
    ∃y,Runs sc u (gates side) x y (20*gs.length+1) ∧ Sent x y X (gs.map (endpoint side)) := by
  induction gs generalizing x X E with
  | nil=>
    have endP : test x (.le 36 21) := by simp [test,pos,last,e]
    exact ⟨x,(Runs.stop sc u endP (emit side)).mono (by decide),Sent.start (Patch.refl _ _ _) out⟩
  | cons p gs ih=>
    rw [List.length_cons] at e ⊢
    have go : ¬test x (.le 36 21) := by rw [test,pos,last];omega
    obtain ⟨m,r,f,d⟩ := emitRun sc u side (J:=E-7) (by omega) (by omega) a.1 out (by omega)
    have nxt := (f.frame.low (i:=21) (by omega) (by decide) (by decide)).trans last
    obtain ⟨y,q,s⟩ := ih d nxt (by omega) (a.2.keep f.frame (by omega) (by omega))
      f.dst (by omega)
    exact ⟨y,(Runs.again go r q).mono (by omega),f.combine s (by omega)⟩

theorem suffixRun (sc : Scalars P) (u : Input F P) (side : Bool)
    (last : x.index 21=J) (endP : x.index 18=E)
    (lo : 49≤J) (e : E=J+7*gs.length) (a : Polish.list N M A x J gs)
    (out : x.index 27=X) (sep : E≤X) :
    ∃y,Runs sc u (suffix side) x y (1+(20*gs.length+1)) ∧
      Sent x y X (gs.map (endpoint side)).reverse := by
  let m := setI x 36 (x.index 18)
  have p : Runs sc u (block [.mov 36 18]) x m 1 := straight sc u x _
  have f : Patch x m X X := ⟨fun _ k _=>set_ne _ _ (by unfold Form.fixed at k;omega),rfl,rfl,rfl⟩
  have r := stack.unpack a
  rw [←e] at r
  have e' : E=J+7*gs.reverse.length := by rw [List.length_reverse];exact e
  obtain ⟨y,q,z⟩ := gatesRun sc u side ((set_eq _ _ _).trans endP) last lo e'
    (r.keep f (by omega) sep) out sep
  rw [List.length_reverse] at q
  rw [List.map_reverse] at z
  exact ⟨y,p.seq q,Sent.prefix f z⟩

#print axioms suffixRun

end Axis
end Trim
end PortGauge
