import WordGrowCampus
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace ColdRows
open WordBootCursor (write bump write_read write_other bump_read bump_other addAt)
open WordBootGate (save captured)
open WordBootPrimaryCPU (diff diff_eval)
open Flat (atAxis)
open Decode (rowAt nameAt)
variable {Q₀:Reg} {a₀ j₀ l₀ pos:Nat} {ls:List Nat}

def words (v p:Nat) (sz:Reg) : List Code :=
  [.branch (diff sz .inner) .zero (p+9),
   .ordinary (.mov (.reg 12) (.ptr 13)),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .capture .dig (.ptr 12),
   .execute false (.store .gram (lit 14) (lit v) (.reg .inner) (.reg .dig)),
   .compute false .inner (.add (.reg .inner) (.reg .labels)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.jump p),
   .lit .inner 0]

structure Fixed (σ τ:State b f) :Prop where
  keep:∀i,Small b i→i≠12→i≠13→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

structure ListAt (σ:State b f) (pos:Nat) (ls:List Nat):Prop where
  lo:27≤pos
  room:Small b (pos+ls.length)
  read:∀j<ls.length,∃r, index σ (pos+j)=r ∧ 27≤r ∧ Small b (r+2) ∧ index σ (r+2)=atAxis ls j

theorem ListAt.keep (a:ListAt σ pos ls) (f:Fixed σ τ):ListAt τ pos ls:=by
  refine ⟨a.lo,a.room,?_⟩
  intro i h
  obtain ⟨r,e,l,sm,d⟩:=a.read _ h
  have hi:=a.lo
  exact ⟨r,(f.keep _ (a.room.down (by omega)) (by omega) (by omega)).trans e,l,sm,
    (f.keep _ sm (by omega) (by omega)).trans d⟩

def advance (σ:State b f):=WordBootCursor.bump (nameAt σ) 13

theorem point (a:ListAt σ pos ls) (hd:index σ 13=pos+i) (hi:i<ls.length):
    labelAt (nameAt σ) (.ptr 12)=atAxis ls i ∧ Fixed σ (advance σ) ∧
      index (advance σ) 13=pos+(i+1):=by
  have low:=a.lo
  have cap:=a.room
  have small:Small b 13:=cap.down (by omega)
  have sm:=small.down (show 12≤13 by decide)
  have old (q:Nat) (sq:Small b q) (l:q≠12):index (nameAt σ) q=index σ q:=
    (bump_other _ sm sq l).trans ((bump_other _ sm sq l).trans (write_other _ _ sm sq l))
  obtain ⟨r,e,l,z,w⟩:=a.read _ hi
  have t:labelAt σ (.ptr 13)=r:=by rw [Scan.ptr,hd,e]
  have x:labelAt (Scan.load σ) (.reg 12)=r:=by unfold Scan.load;rw [t];exact write_read _ _ (z.down (by omega))
  have y:labelAt (rowAt σ) (.reg 12)=r+1:=(bump_read (Scan.load σ) 12 (z.down (by omega))).trans (congrArg Nat.succ x)
  have m:index (nameAt σ) 12=r+2:=(bump_read (rowAt σ) 12 (z.down (by omega))).trans (congrArg Nat.succ y)
  refine ⟨?_,⟨fun q sq ne g=>(bump_other _ small sq g).trans (old q sq ne),rfl,rfl⟩,?_⟩
  · rw [Scan.ptr,m,old _ z (by omega),w]
  have endp:labelAt (nameAt σ) (.reg 13)=pos+i:=(old 13 small (by decide)).trans hd
  exact (bump_read (nameAt σ) 13 (cap.down (by omega))).trans (by rw [endp];omega)

theorem decideAt (cap:Small b p) (loc:prog.getD p (.ordinary .abort)=.branch (diff Q₀ .inner) .zero (p+9))
    (c:Const H.env) (end_:atReg H.env Q₀ n) (cur:atReg H.env .inner i) (le:i≤n):
    Tick C I prog (atPC σ H p) (.step (atPC σ H (if i=n then p+9 else p+1))) 10:=by
  have fit:Fits b ((H.env Q₀).val-(H.env .inner).val):=by
    rw [show (H.env Q₀).val=(n:Int) from end_,show (H.env .inner).val=(i:Int) from cur]
    rw [←Int.natCast_sub le];exact nat_fits (end_.small.down (Nat.sub_le ..))
  have e:=diff_eval H.main H.env Q₀ .inner c.neg fit
  rw [show (H.env Q₀).val=(n:Int) from end_,show (H.env .inner).val=(i:Int) from cur] at e
  unfold Tick Native.fetch atPC
  change Do C I (go σ p) H (prog.getD (idx b p).val _) _ _
  rw [idx_eq cap,loc]
  have g:=Do.branch (C:=C) (I:=I) (σ:=go σ p) (H:=H) (target:=p+9) e zero_read
  simp only [chosen,Ordinary.next,Ordinary.go,idx_eq cap] at g
  split
  next hit=>rw [ite_eq_left (by omega)] at g;exact g
  next miss=>rw [ite_eq_right (by omega)] at g;exact g

structure Progress (H G:File b) (v:Nat) (ls:List Nat) (j:Nat):Prop where
  frame:Chrono.Frame H.main G.main 14 v
  aux:G.aux=H.aux
  keep:∀r,r≠.dig → r≠.inner → G.env r=H.env r
  cn:Const G.env
  atC:atReg G.env .inner j
  values:∀i<j,get G.main .gram 14 v i=atAxis ls i

theorem tick (loc:Lines b p (words j₀ p Q₀) prog)
    (v:j₀≤1) (cnt:atReg G.env Q₀ ls.length) (a:ListAt σ pos ls)
    (hd:index σ 13=pos+i) (cur:Progress H G j₀ ls i) (hi:i<ls.length):
    ∃Y,Run C I prog (atPC σ G p) (.step (atPC (advance σ) Y p)) (57+2*j₀) ∧
      Progress H Y j₀ ls (i+1) ∧ Fixed σ (advance σ) ∧ index (advance σ) 13=pos+(i+1):=by
  obtain ⟨val,frame,endp⟩:=point a hd hi
  have cap:Small b (p+10):=loc.cap
  have sm (j:Nat) (l:j<10):=cap.down (show p+j≤p+10 by omega)
  have site (j:Nat) (l:j<10):=loc.line j l
  have h₀:=decideAt (C:=C) (I:=I) (σ:=σ) (H:=G) (sm 0 (by decide))
    (site 0 (by decide)) cur.cn cnt cur.atC (Nat.le_of_lt hi)
  rw [ite_eq_right (Nat.ne_of_lt hi)] at h₀
  have h₁:=Scan.loadAt (C:=C) (I:=I) (σ:=σ) (H:=G) (sm 1 (by decide)) (site 1 (by decide))
  have h₂:=addAt (C:=C) (I:=I) (σ:=Scan.load σ) (H:=G) (r:=12) (sm 2 (by decide)) (site 2 (by decide))
  have h₃:=addAt (C:=C) (I:=I) (σ:=rowAt σ) (H:=G) (r:=12) (sm 3 (by decide)) (site 3 (by decide))
  have h₄:=captureAt (C:=C) (I:=I) (σ:=nameAt σ) (H:=G) (dst:=.dig) (a:=.ptr 12)
    (sm 4 (by decide)) (site 4 (by decide))
  rw [val] at h₄
  let A:=WordBootGate.save G .dig (atAxis ls i)
  have fit:Fits b (atAxis ls i):=val ▸ captured (nameAt σ) (.ptr 12)
  have key:atReg A.env .dig (atAxis ls i):=ownEnv G .dig fit
  have ci:atReg A.env .inner i:=cur.atC
  have ca:Const A.env:=⟨cur.cn.one,cur.cn.neg,cur.cn.space⟩
  let z:=WordRAM.put G.main .gram 14 j₀ i (atAxis ls i)
  have st:Exec A.main A.env (.store .gram (lit 14) (lit j₀) (.reg .inner) (.reg .dig)) z
      (29+(1+2*j₀)+1+1+1):=
    .store (ca.literal _ (by decide)) (ca.literal _ (by omega)) (var_read ci) (var_read key)
  have h₅:=Salary.Gather.putMem (C:=C) (I:=I) (σ:=nameAt σ) (file:=A)
    (sm 5 (by decide)) (site 5 (by decide)) st
  let B:File b:={A with main:=z}
  have add:=Ingest.Const.incAt (h:=B.main) ca .inner ci (cnt.small.down hi)
  have h₆:=compAt (C:=C) (I:=I) (σ:=nameAt σ) (H:=B) (r:=.inner)
    (sm 6 (by decide)) (site 6 (by decide)) add (nat_fits (cnt.small.down hi))
  let D:=WordBootGate.save B .inner (i+1:Nat)
  have h₇:=addAt (C:=C) (I:=I) (σ:=nameAt σ) (H:=D) (r:=13) (sm 7 (by decide)) (site 7 (by decide))
  have h₈:=jumpAt (C:=C) (I:=I) (σ:=advance σ) (H:=D) (dest:=p) (sm 8 (by decide)) (site 8 (by decide))
  rw [show 57+2*j₀=10+(1+(1+(1+(3+((29+(1+2*j₀)+1+1+1+1)+(5+(1+1))))))) by omega]
  refine ⟨D,.more h₀ (.more h₁ (.more h₂ (.more h₃ (.more h₄ (.more h₅ (.more h₆ (.more h₇
    (.one h₈)))))))),⟨cur.frame.put _ _,cur.aux,?_,⟨ca.one,ca.neg,ca.space⟩,ownEnv B .inner
      (nat_fits (cnt.small.down hi)),?_⟩,frame,endp⟩
  · intro r nd ni
    change WordRAM.bind (WordRAM.bind G.env .dig _) .inner _ r=_
    simp only [WordRAM.bind,ite_eq_right ni,ite_eq_right nd,cur.keep r nd ni]
  intro j mj
  change get z .gram 14 j₀ j=_
  unfold z
  rw [read_put _ _ _ (ca.space.down (by decide)) (ca.space.down (by omega))
    (cnt.small.down (by omega)) _ _ _ fit]
  split
  next g=>rw [g.2.2.2]
  next g=>
    have : j≠i:=by intro eq;apply g;simp [eq]
    exact cur.values j (by omega)

structure Results (H W:File b) (j₀:Nat) (ls:List Nat) : Prop where
  frame:Chrono.Frame H.main W.main 14 j₀
  aux:W.aux=H.aux
  keep:∀r,r≠.dig → r≠.inner → W.env r=H.env r
  cn:Const W.env
  zero:atReg W.env .inner 0
  stored:Salary.Roster.From W.main j₀ ls

theorem iterate (loc:Lines b p (words j₀ p Q₀) prog) (v:j₀≤1)
    (sz:atReg H.env Q₀ ls.length) (qd:Q₀≠.dig) (qi:Q₀≠.inner)
    (a:ListAt σ pos ls) (hd:index σ 13=pos+i) (cur:Progress H G j₀ ls i) (rest:i+k=ls.length):
    ∃τ W,Run C I prog (atPC σ G p) (.step (atPC τ W (p+10))) ((57+2*j₀)*k+11) ∧
       Results H W j₀ ls ∧ Fixed σ τ ∧ index τ 13=pos+ls.length:=by
  induction k generalizing σ G i with
  | zero =>
    have cnt:atReg G.env Q₀ ls.length:=by unfold atReg;rw [cur.keep Q₀ qd qi];exact sz
    have len:i=ls.length:=rest
    subst i
    have cap:Small b (p+10):=loc.cap
    have h₀:=decideAt (C:=C) (I:=I) (σ:=σ) (H:=G) (p:=p) (Q₀:=Q₀)
      (cap.down (show p≤p+10 by omega)) (loc.line 0 (by change 0<10;decide)) cur.cn cnt cur.atC (Nat.le_refl _)
    rw [ite_eq_left rfl] at h₀
    have h₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=G) (dst:=.inner) (z:=0)
      (cap.down (show p+9≤p+10 by omega)) (loc.line 9 (by change 9<10;decide)) fits_zero
    have run:=Run.more h₀ (.one h₁)
    refine ⟨σ,WordBootGate.save G .inner 0,run,⟨cur.frame,cur.aux,?_,⟨cur.cn.one,cur.cn.neg,cur.cn.space⟩,
       ownEnv G .inner fits_zero,cur.values⟩,⟨fun _ _ _ _=>rfl,rfl,rfl⟩,hd⟩
    intro r nd ni
    change WordRAM.bind G.env .inner _ r=_
    rw [WordRAM.bind,ite_eq_right ni,cur.keep r nd ni]
  | succ k ih =>
    have cnt:atReg G.env Q₀ ls.length:=by unfold atReg;rw [cur.keep Q₀ qd qi];exact sz
    obtain ⟨Y,r,h,w,u⟩:=tick (C:=C) (I:=I) loc v cnt a hd cur (by omega)
    obtain ⟨τ,W,g,t,b,d⟩:=ih (a.keep w) u h (by omega)
    rw [show (57+2*j₀)*(k+1)+11=57+2*j₀+((57+2*j₀)*k+11) by rw [Nat.mul_succ];omega]
    exact ⟨τ,W,r.append g,t,⟨fun i sm l s=>(b.keep i sm l s).trans (w.keep i sm l s),
      b.data.trans w.data,b.out.trans w.out⟩,d⟩

theorem scan (loc:Lines b p (words j₀ p Q₀) prog) (v:j₀≤1)
    (sz:atReg H.env Q₀ ls.length) (qd:Q₀≠.dig) (qi:Q₀≠.inner)
    (a:ListAt σ pos ls) (hd:index σ 13=pos) (cn:Const H.env) (zero:atReg H.env .inner 0):
    ∃τ W,Run C I prog (atPC σ H p) (.step (atPC τ W (p+10))) ((57+2*j₀)*ls.length+11) ∧
       Results H W j₀ ls ∧ Fixed σ τ ∧ index τ 13=pos+ls.length:=
  iterate (i:=0) (G:=H) loc v sz qd qi a hd ⟨.id,rfl,fun _ _ _=>rfl,cn,zero,
    fun _ h=>(Nat.not_lt_zero _ h).elim⟩ (Nat.zero_add _)

#print axioms scan
end ColdRows
end WordRAM.Native.Consult.Track
