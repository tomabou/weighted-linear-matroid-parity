import WordGiftRig
import WordBootScanInit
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

namespace Bank
open WordBootCursor (write_read write_other)
structure Cmd where
  dst : Nat
  high : Bool
  code : Expr

def init (a:Cmd) : Code := if a.high then .ordinary (.mov (.reg a.dst) (.reg 16))
  else .ordinary (.lit (.reg a.dst) 0)
def source (a:Cmd) (D:Nat):=if a.high then D else 0

def bill (a:Cmd) (N:Nat):=2+(Tint.load a.code+14)*(N+1)

def put (a:Cmd) (p:Nat):List Code:=
  [init a,.ordinary (.jump (p+3))]++seek (p+2) a.dst a.code

theorem one {a:Cmd} (site:Lines b p (put a p) prog)
    (read : Ask H a.code n) (fixed : Const H.env) (fr : Hold H G)
    (sr : Small b a.dst) (fit : Small b n)
    (src : a.high=true→index σ 16=D)
    (lb : source a D≤n) (ub : n≤source a D+N) :
    ∃τ J t,Run C I prog (atPC σ G p) (.step (atPC τ J (p+7))) t ∧
      t≤bill a N ∧ Hold H J ∧ Wrote σ τ a.dst n:=by
  have cap : Small b (p+7):=site.cap
  let υ:=WordBootCursor.write σ a.dst (source a D)
  have start : Tick C I prog (atPC σ G p) (.step (atPC υ G (p+1))) 1:=by
    have line : prog.getD p (.ordinary .abort)=init a:=site.line 0 (by change 0<7;decide)
    by_cases h:a.high=true
    · rw [init,ite_eq_left h] at line
      exact WordBootScanInit.movAt (cap.down (by omega)) line (by rw [source,ite_eq_left h];exact src h)
    rw [init,ite_eq_right h] at line
    unfold υ;rw [source,ite_eq_right h]
    exact WordBootRows.litAt (cap.down (by omega)) line
  have go:=jumpAt (C:=C) (I:=I) (σ:=υ) (H:=G) (dest:=p+3)
    (cap.down (show p+1≤p+7 by omega)) (site.line 1 (by change 1<7;decide))
  obtain ⟨_,s⟩:=Sweep.split site
  obtain ⟨τ,J,t,v,l,k,c⟩:=loop (C:=C) (I:=I) (σ:=υ) (k:=n-source a D)
    s read fixed fr sr fit (write_read _ _ (fit.down lb)) (by omega)
  refine ⟨τ,J,_,.more start (.more go v),?_,k,c.data,c.out,c.val,
    fun j sj ne=>(c.same _ sj ne).trans (write_other _ _ sr sj ne)⟩
  have sz:=Nat.mul_le_mul_left (Tint.load a.code+14)
    (show n-source a D+1≤N+1 by omega)
  unfold bill;omega


def series : List Cmd→Nat→List Code
  | [],p=>[.ordinary (.jump (p+1))]
  | a::as,p=>put a p ++ series as (p+7)

def price : List Cmd→Nat→Nat
  | [],_=>1
  | a::as,N=>bill a N+price as N

def Safe : List Cmd→Prop
  | []=>True
  | a::as=>(a.dst=16→∀d∈as,d.high=true→False)∧Safe as

structure Plan (H:File b) (D N n:Nat) (target:Nat→Nat) (as:List Cmd):Prop where
  safe : Safe as
  cells : ∀a∈as, Small b a.dst ∧ Ask H a.code (target a.dst) ∧
    source a D ≤ target a.dst ∧ target a.dst ≤ source a D+N ∧ target a.dst≤n

structure Filled (σ τ : State b f) (target:Nat→Nat) (as:List Cmd):Prop where
  data : τ.data=σ.data
  out : τ.out=σ.out
  val : ∀a∈as,index τ a.dst=target a.dst
  same : ∀k,Small b k→(∀a∈as,k≠a.dst)→index τ k=index σ k

theorem batch {as:List Cmd} {target : Nat→Nat}
    (site:Lines b p (series as p) prog)
    (plan : Plan H D N n target as) (fixed : Const H.env) (fr : Hold H G)
    (fit : Small b n) (src : ∀a∈as,a.high=true→index σ 16=D) :
    ∃τ J t, Run C I prog (atPC σ G p) (.step (atPC τ J (p+7*as.length+1))) t ∧
      t≤price as N ∧ Hold H J ∧ Filled σ τ target as:=by
  induction as generalizing G σ p with
  | nil=>
    refine ⟨σ,G,1,?_,Nat.le_refl _,fr,rfl,rfl,by simp,fun _ _ _=>rfl⟩
    exact .one (jumpAt (site.cap.down (by change p≤p+1;omega)) (site.line 0 (by change 0<1;decide)))
  | cons a as ih=>
    rw [series] at site
    obtain ⟨f,g⟩:=Sweep.split site
    obtain ⟨sr,read,lb,ub,cap⟩:=plan.cells a (.head _)
    obtain ⟨υ,A,u,r,fee,h,bump⟩:=one (C:=C) (I:=I) f read fixed fr sr
      (fit.down cap) (src a (.head _)) lb ub
    have rest : Plan H D N n target as:=⟨plan.safe.2, fun d m=>plan.cells _ (.tail a m)⟩
    obtain ⟨τ,J,t,v,l,k,c⟩:=ih (p:=p+7) (σ:=υ) g rest h (fun d m y=>
      (bump.same 16 (fixed.space.down (by decide)) (fun e=>plan.safe.1 e.symm d m y)).trans
        (src d (.tail _ m) y))
    rw [show p+7*(a::as).length=p+7+7*as.length by simp;omega]
    refine ⟨τ,J,_,r.append v,Nat.add_le_add fee l,k,c.data.trans bump.data,c.out.trans bump.out,?_,?_⟩
    · intro d m
      rcases List.mem_cons.mp m with h|e
      · subst d
        by_cases e: ∃d∈as,a.dst=d.dst
        · obtain ⟨d,z,u⟩:=e
          rw [u];exact c.val d z
        exact (c.same a.dst sr (fun d z eq=>e ⟨d,z,eq⟩)).trans bump.val
      exact c.val d e
    exact fun i si ni=>(c.same i si (fun d z=>ni d (.tail a z))).trans
      (bump.same i si (ni _ (.head _)))
#print axioms batch

theorem fill {as:List Cmd} {target : Nat→Nat} {L:Nat} {a: Recipe .rect (2*k) (4*k+1)}
    (C:Codec F f) (I:InputROM b f)
    (site : Lines b p (series as p) prog)
    (plan : Plan H L N n target as) (fixed : Const H.env)
    (lo : ∀d∈as,10≤d.dst∧d.dst<27)
    (init : X.ix 16=L) (st : Start prog inp (pack x X p) n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (high : p+7*as.length+1≤n) (sn : Small b n):
    let q:=p+7*as.length+1
    ∃Z J t, Run C I prog (state C H (pack x X p)) (.step (state C J (pack x Z q))) t ∧
      t≤price as N ∧ Hold H J ∧ Start prog inp (pack x Z q) n ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Z.mem=X.mem ∧
      (∀j,(∀d∈as,j≠d.dst)→Z.ix j=X.ix j) ∧ ∀d∈as,Z.ix d.dst=target d.dst:=by
  intro q
  let σ:=lower b C (pack x X p)
  have eq (i : Nat) (si : Small b i) : index σ i=X.ix i:=by
    change (idx b (X.ix (idx b i).val)).val=X.ix i
    rw [idx_eq si];exact idx_eq (sn.down (st.moves.2 i))
  obtain ⟨τ,J,t,r,le,h,u⟩:=batch (C:=C) (I:=I) (σ:=σ)
    site plan fixed ⟨rfl,rfl,fun _ _=>rfl⟩ sn
    (fun _ _ _=>(eq _ (fixed.space.down (by decide))).trans init)
  let υ:=Ordinary.go τ q
  have view : Display C x X υ n:=by
    refine ⟨fun i si fix=>(u.same i si (fun d m=>by
      have high:=lo d m; unfold StencilQuiet.Fixed at fix;omega)).trans (eq i si),
      u.data,u.out,?_⟩
    intro i hi
    change index τ i≤n
    by_cases w:∃d∈as,i=d.dst
    · obtain ⟨d,m,rfl⟩:=w
      rw [u.val d m];exact (plan.cells _ m).2.2.2.2
    have si:=fixed.space.down (show i≤_ by omega)
    rw [u.same i si (fun d m e=>w ⟨d,m,e⟩),eq i si];exact st.moves.2 _
  obtain ⟨y,a₀,b₀,_⟩:=reloaded view (fixed.space.down (by decide))
    (idx_eq (sn.down high)) (Track.startAt st (Nat.le_refl _) high) buf
  let Y:=reload X υ
  have lit : state C J (pack x Y q)=atPC τ J q:=by
    unfold state;rw [show lower b C (pack x Y q)=υ from y];rfl
  refine ⟨Y,J,t,lit.symm ▸ r,le,h,a₀,b₀,rfl,?_,?_⟩
  · intro i ni
    unfold Y reload;dsimp only
    split
    · have si:=fixed.space.down (show i≤_ by omega)
      exact (u.same i si ni).trans (eq i si)
    rfl
  intro d m
  exact (ite_eq_left (lo _ m).2).trans (u.val d m)
#print axioms fill

#print axioms one
end Bank
end Flow
end WordRAM.Native.Consult.Track

