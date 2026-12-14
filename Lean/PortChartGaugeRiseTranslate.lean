import PortChartGaugeRiseGrow

/-! A constant-time tag translation at a given block. Only the common new donor can differ from the retained old donor, besides clearing; compute its absolute role address once for the whole sweep. -/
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

def inheritTag := block [.get 36 31]
def translate := fork (.le 35 33) (block [.lit 36 0])
  (fork (.le 35 18) (fork (.le 18 35) (block [.mov 36 39]) inheritTag) inheritTag)
def inspect := block [.get 35 30] ;;ₚ translate
def repaint := inspect ;;ₚ block [.save 31 36,.save 32 31,.inc 30,.inc 31,.inc 32]
def revise := loop (.le 34 30) repaint

def Correspond (x : Ctrl F P) (L T U j : Nat) :=
  x.index T≠0 → x.index T≠j+1 → x.index L=decode U (x.index T)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem translateRun (sc : Scalars P) (u : Input F P) (tag : x.index 35=i)
    (zero : x.index 33=0) (cur : x.index 31=L) (addr : x.index 39=U+j)
    (key : x.index 18=j+1) (keep : i≠0 → i≠j+1 → x.index L=decode U i) :
    Runs sc u translate x (setI x 36 (decode U i)) 7 := by
  by_cases z:i=0
  · have e : test x (.le 35 33):=by rw [test,tag,zero];omega
    rw [z]
    exact (Runs.yes e (straight sc u x [.lit 36 0]) _).mono (by decide)
  have no : ¬test x (.le 35 33):=by rw [test,tag,zero];omega
  by_cases eq:i=j+1
  · have l : test x (.le 35 18):=by rw [test,tag,key];omega
    have r : test x (.le 18 35):=by rw [test,key,tag];omega
    have p : Runs sc u (block [.mov 36 39]) x (setI x 36 (decode U i)) 1:=by
      rw [show decode U i=x.index 39 by rw [addr,decode,ite_eq_right z];omega]
      exact straight sc u x _
    exact (Runs.no no (Runs.yes l (Runs.yes r p _) _) _).mono (by decide)
  have old : Runs sc u inheritTag x (setI x 36 (decode U i)) 1:=by
    rw [←keep z eq,←cur]
    exact straight sc u x [.get 36 31]
  by_cases g : i≤j+1
  · have l : test x (.le 35 18):=by rw [test,tag,key];omega
    have r : ¬test x (.le 18 35):=by rw [test,key,tag];omega
    exact (Runs.no no (Runs.yes l (Runs.no r old _) _) _).mono (by decide)
  have l : ¬test x (.le 35 18):=by rw [test,tag,key];omega
  exact (Runs.no no (Runs.no l old _) _).mono (by decide)

theorem inspectRun (sc : Scalars P) (u : Input F P)
    (tag : x.index 30=T) (zero : x.index 33=0) (cur : x.index 31=L)
    (addr : x.index 39=U+j) (key : x.index 18=j+1)
    (lo : 49≤L) (keep : Correspond x L T U j) :
    ∃y,Runs sc u inspect x y 8 ∧ y.index 36=decode U (x.index T) ∧
      (∀i,i≠11 → i≠35 → i≠36 → y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let v:=setI x 35 (x.index (x.index 30))
  have p : Runs sc u (block [.get 35 30]) x v 1:=straight sc u x _
  have src : v.index 35=x.index T:=by unfold v;rw [set_eq,tag]
  have q:=translateRun sc u src zero cur addr key
    (fun z n=>(set_ne _ _ (by omega : L≠35)).trans (keep z n))
  refine ⟨_,p.seq q,set_eq _ _ _,?_,rfl,rfl,rfl⟩
  intro i _ a b
  unfold v;rw [set_ne _ _ b,set_ne _ _ a]

theorem repaintRun (sc : Scalars P) (u : Input F P)
    (tag : x.index 30=T) (zero : x.index 33=0)
    (cur : x.index 31=L) (dest : x.index 32=D) (lo : 49≤L) (high : L<D)
    (addr : x.index 39=U+j) (key : x.index 18=j+1) (sm : Correspond x L T U j) :
    ∃y,Runs sc u repaint x y 13 ∧ Painted x y T L D U 1 := by
  obtain ⟨v,s,r,h,f,q,e⟩:=inspectRun sc u tag zero cur addr key lo sm
  have c : v.index 31=L:=(h _ (by decide) (by decide) (by decide)).trans cur
  have d : v.index 32=D:=(h _ (by decide) (by decide) (by decide)).trans dest
  have a : v.index 30=T:=(h _ (by decide) (by decide) (by decide)).trans tag
  let y:=setI (setI (setI (setI (setI v L (v.index 36)) D L) 30 (T+1)) 31 (L+1)) 32 (D+1)
  have p : Runs sc u (block [.save 31 36,.save 32 31,.inc 30,.inc 31,.inc 32]) v y 5 := by
    have k : after sc v [.save 31 36,.save 32 31,.inc 30,.inc 31,.inc 32]=y := by
      simp [after,act,setI,put,a,c,d,y,show 32≠L by omega,show 31≠L by omega,
        show 30≠L by omega,show 30≠D by omega,show 31≠D by omega,show 32≠D by omega]
    rw [←k];exact straight sc u v _
  refine ⟨y,(s.seq p).mono (by omega),?_,?_,?_,?_,?_,?_,f,q,e⟩
  · intro i l
    have : i=0:=by omega
    subst i;unfold y
    simp only [Nat.add_zero]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),set_eq,r]
  · intro i l
    have : i=0:=by omega
    subst i;unfold y
    simp only [Nat.add_zero]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  · intro i l m n
    unfold y
    unfold cold at l
    repeat rw [set_ne _ _ (by omega)]
    exact h _ (by omega) (by omega) (by omega)
  · unfold y;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq]
  · unfold y;rw [set_ne _ _ (by decide),set_eq]
  unfold y;rw [set_eq]



theorem reviseRun (sc : Scalars P) (u : Input F P)
    (tag : x.index 30=T) (zero : x.index 33=0)
    (addr : x.index 39=U+j) (key : x.index 18=j+1)
    (cur : x.index 31=L) (dest : x.index 32=D) (stop : x.index 34=T+d)
    (lo : 49≤T) (room : T+d≤L) (high : L+d≤D)
    (sm : ∀i,i<d → Correspond x (L+i) (T+i) U j) :
    ∃y,Runs sc u revise x y (d*15+1) ∧ Painted x y T L D U d := by
  induction d generalizing x T L D with
  | zero=>
    have t : test x (.le 34 30):=by rw [test,tag,stop];omega
    exact ⟨x,(Runs.stop sc u t repaint).mono (by simp),by simp,by simp,fun _ _ _ _=>rfl,
      tag,cur,dest,rfl,rfl,rfl⟩
  | succ d ih=>
    have t : ¬test x (.le 34 30):=by rw [test,tag,stop];omega
    obtain ⟨v,b,g⟩:=repaintRun sc u tag zero cur dest (by omega) (by omega) addr key (sm 0 (by omega))
    have keep (i : Nat) (c : cold i) (l : i<L) :=g.keep i c (by omega) (by omega)
    have s : v.index 34=T+1+d:=by rw [keep _ (by unfold cold;decide) (by omega),stop];omega
    have a (i : Nat) (l : i<d) : Correspond v (L+1+i) (T+1+i) U j := by
      unfold Correspond
      rw [keep _ (by unfold cold;omega) (by omega),
        g.keep _ (by unfold cold;omega) (by omega) (by omega),
        show T+1+i=T+(i+1) by omega,show L+1+i=L+(i+1) by omega]
      exact sm _ (by omega)
    obtain ⟨y,r,f⟩:=ih g.tag ((keep _ (by unfold cold;decide) (by omega)).trans zero)
      ((keep _ (by unfold cold;decide) (by omega)).trans addr)
      ((keep _ (by unfold cold;decide) (by omega)).trans key)
      g.left g.right s (by omega) (by omega) (by omega) a
    exact ⟨y,(Runs.again t b r).mono (by omega),g.join f lo room high⟩

#print axioms reviseRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
