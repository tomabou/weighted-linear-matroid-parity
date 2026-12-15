import WordGiftWired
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

namespace Flow
structure Hold (H G : File b) : Prop where
  main : G.main=H.main
  aux : G.aux=H.aux
  same : ∀r : Reg,r≠.terms→G.env r=H.env r

theorem Hold.trans (h : Hold H G) (k : Hold G J) : Hold H J :=
  ⟨k.main.trans h.main,k.aux.trans h.aux,fun r u=>(k.same r u).trans (h.same r u)⟩

theorem Hold.keeps (h : Hold H G) : Keeps H G :=
  ⟨h.main,h.aux,h.same .blocks (by decide),h.same .width (by decide)⟩

theorem Hold.save (H : File b) (v : Int) : Hold H (WordBootGate.save H .terms v) :=
  ⟨rfl,rfl,fun r u=>by simp [WordBootGate.save,bind,u]⟩

theorem Hold.keep (h : Hold H G) (v : Const H.env) : Const G.env :=
  ⟨by unfold atReg;rw [h.same .labels (by decide)];exact v.one,
    by unfold atReg;rw [h.same .scale (by decide)];exact v.neg,v.space⟩

def Ask (H : File b) (E : Expr) (n : Nat) := ∀G,Hold H G→Reads G.main G.env E n

def gate (E : Expr) := Expr.add E (.mul (.reg .scale) (.reg .terms))
def seek (p r : Nat) (E : Expr) : List Code :=
  [.ordinary (.lit (.reg r) 0),.capture .terms (.reg r),.branch (gate E) .zero (p+5),
   .ordinary (.inc (.reg r) (.reg r)),.ordinary (.jump (p+1))]

variable {r : Nat}
open WordBootCursor (addAt bump_other bump_read write_read write_other)
theorem seekStep (site : Lines b p (seek p r E) prog)
    (read : Ask H E n) (fixed : Const H.env) (fr : Hold H G)
    (curr : index σ r=i) (le : i≤n) (fit : Small b n) :
    ∃J t, Run C I prog (atPC σ G (p+1))
      (.step (atPC σ J (if n=i then p+5 else p+3))) t ∧ t≤Tint.load E+12 ∧ Hold H J :=by
  have cap : Small b (p+5):=site.cap
  let K:=WordBootGate.save G .terms i
  have held : Hold H K:=fr.trans (.save G i)
  have step:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=G) (dst:=.terms) (a:=.reg r)
    (cap.down (show p+1≤p+5 by omega)) (site.line 1 (by change 1<5;decide))
  rw [show labelAt σ (.reg r)=i from curr] at step
  have c:=held.keep fixed
  have t : atReg K.env .terms i:=ownEnv G .terms (nat_fits (fit.down le))
  obtain ⟨k,ev,w⟩:=read _ held
  have bval : Eval K.main K.env (gate E) (↑n+(-1)*↑i) (k+3+1):=by
    refine .add ev (.mul (var_read c.neg) (var_read t) ?_) ?_
    · simp only [Fits,neg_one_mul,Int.natAbs_neg,Int.natAbs_natCast];exact fit.down le
    · unfold Fits;unfold Small at fit;omega
  have ok:=cap.down (show p+2≤p+5 by omega)
  have z : Tick C I prog (atPC σ K (p+2)) (chosen (Ordinary.go σ (p+2)) K (↑n+(-1)*↑i) 0 (p+5)) (k+3+1+1+4):=by
    unfold Tick Native.fetch atPC
    change Do C I (Ordinary.go σ (p+2)) K (prog.getD (idx b (p+2)).val _) _ _
    rw [idx_eq ok,site.line 2 (by change 2<5;decide)]
    exact Do.branch (c:=k+3+1) (v:=1) bval .zero
  have eq : chosen (Ordinary.go σ (p+2)) K (↑n+(-1)*↑i) 0 (p+5) =
      .step (atPC σ K (if n=i then p+5 else p+3)):=by
    unfold chosen atPC Ordinary.next Ordinary.go
    rw [idx_eq ok]
    by_cases h : n=i
    · rw [ite_eq_left h,ite_eq_left (by omega)]
    · rw [ite_eq_right h,ite_eq_right (by omega)]
  rw [eq] at z
  exact ⟨K,_,.more step (.one z),by omega,held⟩

structure Wrote (σ τ : State b f) (r n : Nat) : Prop where
  data : τ.data=σ.data
  out : τ.out=σ.out
  val : index τ r=n
  same : ∀k,Small b k→k≠r→index τ k=index σ k

theorem loop (site : Lines b p (seek p r E) prog)
    (read : Ask H E n) (fixed : Const H.env) (fr : Hold H G)
    (sr : Small b r) (fit : Small b n) (curr : index σ r=i) (rest : i+k=n) :
    ∃τ J t,Run C I prog (atPC σ G (p+1)) (.step (atPC τ J (p+5))) t ∧
      t≤(Tint.load E+14)*(k+1) ∧ Hold H J ∧ Wrote σ τ r n:=by
  induction k generalizing i σ G with
  | zero =>
    obtain ⟨J,t,step,len,h⟩:=seekStep (C:=C) (I:=I) site read fixed fr curr (by omega) fit
    rw [ite_eq_left (by omega)] at step
    exact ⟨σ,J,t,step,by omega,h,rfl,rfl,by omega,fun _ _ _=>rfl⟩
  | succ k ih=>
    obtain ⟨J,t,step,len,h⟩:=seekStep (C:=C) (I:=I) site read fixed fr curr (by omega) fit
    rw [ite_eq_right (by omega)] at step
    have cap : Small b (p+5):=site.cap
    let υ:=WordBootCursor.bump σ r
    have j:=addAt (C:=C) (I:=I) (σ:=σ) (H:=J) (r:=r)
      (cap.down (show p+3≤p+5 by omega)) (site.line 3 (by change 3<5;decide))
    have g:=jumpAt (C:=C) (I:=I) (σ:=υ) (H:=J) (dest:=p+1)
      (cap.down (show p+4≤p+5 by omega)) (site.line 4 (by change 4<5;decide))
    have l : index υ r=i+1:=by
      have eq : labelAt σ (.reg r)=i:=curr
      exact (bump_read σ r (fit.down (by omega))).trans (by rw [eq])
    obtain ⟨τ,L,j₀,v,a,f₁,c⟩:=ih h l (by omega)
    refine ⟨τ,L,_,step.append (.more j (.more g v)),?_,f₁,c.data,c.out,c.val,
      fun k s ne=>(c.same _ s ne).trans (bump_other _ sr s ne)⟩
    rw [Nat.mul_succ];omega

theorem issue (site : Lines b p (seek p r E) prog)
    (read : Ask H E n) (fixed : Const H.env) (fr : Hold H G)
    (sr : Small b r) (fit : Small b n) :
    ∃τ J t,Run C I prog (atPC σ G p) (.step (atPC τ J (p+5))) t ∧
      t≤1+(Tint.load E+14)*(n+1) ∧ Hold H J ∧ Wrote σ τ r n:=by
  have cap : Small b (p+5):=site.cap
  have e:=WordBootRows.litAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=r) (z:=0)
    (cap.down (show p≤p+5 by omega)) (site.line 0 (by change 0<5;decide))
  obtain ⟨τ,J,t,v,a,k,c⟩:=loop (C:=C) (I:=I) (σ:=WordBootCursor.write σ r 0)
    site read fixed fr sr fit (write_read _ _ small_zero) (Nat.zero_add n)
  exact ⟨τ,J,_,.more e v,by omega,k,c.data,c.out,c.val,
    fun j sj ne=>(c.same _ sj ne).trans (write_other _ _ sr sj ne)⟩

#print axioms issue
end Flow
end WordRAM.Native.Consult.Track
