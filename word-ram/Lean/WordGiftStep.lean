import WordGiftRetreat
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


open Cross (Weak Light)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 350000

variable {S₀ : Shelf F}

def pending (src : Frontline F P) (i j z l : Nat):=
  (List.range' z l).filter (fun d=>decide (d∈priceAt src i j))

structure WalkSite (a : Recipe .rect (2*k) (4*k+1)) (b : Nat) (prog : List Code)
    (pc p q ret : Nat) : Prop extends DoubleSite a b prog p q (pc+4) where
  loop : Lines b pc (walk pc p ret) prog

structure Facts (H : File b) (s : Sheet F P) (name : Nat→Nat) (i j N pc p : Nat) (prog : List Code) : Prop where
  hit : ∀z,z∈priceAt s.line i j→get H.main .gram 8 13 z=name z ∧ name z<N
  check : ∀z G, Visit H G N z → z<N → ∀ (f : Nat) (C : Codec F f) (I : InputROM b f) (σ : State b f),
    ∃t,Run C I prog (atPC σ G (pc+2))
      (.step (atPC σ G (if z∈priceAt s.line i j then p else pc+4))) t ∧
      t≤Tint.load (sense .inner)+6

theorem step (sc : Scalars P) (C : Codec F f) (weights : Ix b→Word b)
    (sn:Small b (physical inp.n))
    (zv : Visit H G (physical inp.n) z) (lt:z<physical inp.n)
    (facts : Facts H s name i j (physical inp.n) pc p prog)
    (st : Start prog inp (pack x X pc) n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (paid : FiveStoreBudget.run (width inp.n) S
      (detach F ((pending s.line i j z (l+1)).map name))=some (U,d))
    (loc : WalkSite a b prog pc p q ret)
    (low : pc+4≤n) (hp : p+5≤n) (hq : q+5≤n)
    (space : Small b (n+tariffs a inp.n (2*(pending s.line i j z (l+1)).length) d)) :
    ∃Z B t T e,Run C (env C inp weights) prog (state C G (pack x X pc))
      (.step (state C B (pack x Z pc))) t ∧
      t+tariffs a inp.n (2*(pending s.line i j (z+1) l).length) e≤
        costWalk+tariffs a inp.n (2*(pending s.line i j z (l+1)).length) d ∧ Visit H B (physical inp.n) (z+1) ∧
      Start prog inp (pack x Z pc) (n+t) ∧
      Buffer a.tab T (physical inp.n) (width inp.n) D Z ∧ Frame a.tab (physical inp.n) D X Z ∧
      FiveStoreBudget.run (width inp.n) T (detach F ((pending s.line i j (z+1) l).map name))=some (U,e):=by
  let σ:=lower b C (pack x X pc)
  obtain ⟨u,s₀,b₀⟩:=test C (env C inp weights) σ zv sn (Nat.le_of_lt lt) loc.loop
  rw [ite_eq_right (Nat.ne_of_lt lt)] at s₀
  obtain ⟨v,s₁,b₁⟩:=facts.check z G zv lt _ C (env C inp weights) σ
  have h₀:=s₀.append s₁
  change Run _ _ _ (state C G (pack x X pc)) (.step (state C G
    (pack x X (if z∈priceAt s.line i j then p else pc+4)))) _ at h₀
  have eq : pending s.line i j z (l+1)=
      if z∈priceAt s.line i j then z::pending s.line i j (z+1) l else pending s.line i j (z+1) l:=by
    simp [pending,List.range'_succ,List.filter_cons]
  rw [eq] at space paid ⊢
  unfold costWalk
  by_cases yes:z∈priceAt s.line i j
  · rw [ite_eq_left yes] at space paid h₀ ⊢
    simp only [List.map_cons,detach,List.flatMap_cons,List.cons_append,List.nil_append] at paid
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 2] at space ⊢
    obtain ⟨tag,sz⟩:=facts.hit z yes
    rw [←zv.main] at tag
    obtain ⟨Z,L,t,T,_,e,path,fee,h,st',val,fr,end₀,_⟩:=both (ops:=detach F ((pending s.line i j (z+1) l).map name))
      sc C weights tag zv.pos zv.fixed sz (Track.startAt st (Nat.le_refl _) (by omega : p≤n)) buf
      paid loc.toDoubleSite low hp hq space
    have fee' := fee
    rw [Nat.add_comm 2] at fee'
    obtain ⟨B,t',r₀,a₁,vi⟩:=nextCell C (env C inp weights) (lower b C (pack x Z pc))
      (zv.hold h) sn lt loc.loop
    exact ⟨Z,B,_,T,e,h₀.append (path.append r₀),by omega,vi,
      Track.startAt st' (by omega) (by omega),val,fr,end₀⟩
  rw [ite_eq_right yes] at paid h₀ ⊢
  obtain ⟨B,t',r₀,a₁,vi⟩:=nextCell C (env C inp weights) σ zv sn lt loc.loop
  exact ⟨X,B,_,S,d,h₀.append r₀,by omega,vi,Track.startAt st (by omega) (by omega),
    buf,⟨Nat.le_refl _,fun _ _ _=>rfl,⟨rfl,rfl⟩,fun _ _ _=>rfl,Nat.le_refl _⟩,paid⟩

#print axioms step

def sweepRate (a : Recipe .rect (2*k) (4*k+1)) (m l r t : Nat) :=
  (l+1)*costWalk + tariffs a m (2*r) t

theorem sweep (sc : Scalars P) (C : Codec F f) (weights : Ix b→Word b)
    (sn:Small b (physical inp.n))
    (zv : Visit H G (physical inp.n) z) (lt:z+l=physical inp.n)
    (facts : Facts H s name i j (physical inp.n) pc p prog)
    (st : Start prog inp (pack x X pc) n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (paid : FiveStoreBudget.run (width inp.n) S
      (detach F ((pending s.line i j z l).map name))=some (U,d))
    (loc : WalkSite a b prog pc p q ret)
    (low : pc+4≤n) (hp : p+5≤n) (hq : q+5≤n) (hr : ret≤n)
    (space : Small b (n+sweepRate a inp.n l (pending s.line i j z l).length d)) :
    ∃Z B t,Run C (env C inp weights) prog (state C G (pack x X pc))
      (.step (state C B (pack x Z ret))) t ∧
      t≤sweepRate a inp.n l (pending s.line i j z l).length d ∧
      Visit H B (physical inp.n) (physical inp.n) ∧
      Start prog inp (pack x Z ret) (n+t) ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧ Frame a.tab (physical inp.n) D X Z:=by
  induction l generalizing z X G n S d with
  | zero=>
    have zz:z=physical inp.n:=lt
    subst z
    change some (S,0)=some (U,d) at paid
    cases paid
    obtain ⟨u,r₀,le⟩:=test C (env C inp weights) (lower b C (pack x X pc))
      zv sn (Nat.le_refl _) loc.loop
    rw [ite_eq_left rfl] at r₀
    refine ⟨X,G,u,r₀,?_,zv,Track.startAt st (by omega) (by omega),buf,
      ⟨Nat.le_refl _,fun _ _ _=>rfl,⟨rfl,rfl⟩,fun _ _ _=>rfl,Nat.le_refl _⟩⟩
    unfold sweepRate costWalk;rw [Nat.one_mul];omega
  | succ l ih=>
    unfold sweepRate at space ⊢
    obtain ⟨Z,B,t,T,e,r₀,le,vi,st',buf',fr,rest⟩:=step sc C weights sn zv
      (by omega) facts st buf paid loc low hp hq (space.down (by omega))
    rw [Nat.succ_mul] at space ⊢
    obtain ⟨Z',B',t',r₁,le',f₁,z₁,t₁,w₁⟩:=ih vi (by omega) st' buf' rest
      (by omega) (by omega) (by omega) (by omega)
      (space.down (by unfold sweepRate;omega))
    unfold sweepRate at le'
    exact ⟨Z',B',_,r₀.append r₁,by omega,f₁,
      Track.startAt z₁ (by omega) (by omega),t₁,fr.trans w₁⟩

#print axioms sweep

def firstTwo : List Code:= [.capture .outer (.reg 1),.lit .inner 0]

theorem enterAt (C : Codec F f) (I : InputROM b f) (fixed : Const H.env)
    (loc : Lines b pc firstTwo prog) (st : Start prog inp (pack x X pc) n) (sn:Small b n)
    (buf : Buffer T S N w D X) :
    ∃G,Run C I prog (state C H (pack x X pc)) (.step (state C G (pack x X (pc+2)))) 4 ∧
      Visit H G N 0:=by
  have cap:Small b (pc+2):=loc.cap
  have snn:N≤n:=buf.live.factors.dim ▸ st.moves.2 1
  let σ:=lower b C (pack x X pc)
  have first : labelAt σ (.reg 1)=N:=by
    change (idx b (X.ix (idx b 1).val)).val=N
    rw [idx_eq (fixed.space.down (show 1≤66 by decide)),buf.live.factors.dim,idx_eq (sn.down snn)]
  have start:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=.reg 1) (dst:=.outer)
    (cap.down (show pc≤pc+2 by omega)) (loc.line 0 (by change 0<2;decide))
  rw [first] at start
  let G:=WordBootGate.save H .outer ↑N
  have t:=WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=G) (dst:=.inner) (z:=0)
    (cap.down (show pc+1≤pc+2 by omega)) (loc.line 1 (by change 1<2;decide)) (by exact nat_fits small_zero)
  refine ⟨WordBootGate.save G .inner 0,.more start (.one t),rfl,rfl,
    fun z _ x y=>?_,ownEnv _ _ (nat_fits small_zero),ownEnv H .outer (nat_fits (sn.down snn)),
    fixed.one,fixed.neg,fixed.space⟩
  simp only [G,WordBootGate.save,bind,x,y,ite_false]

theorem marks_eq (src : Frontline F P) (i j N : Nat) :
    pending src i j 0 N = marks N src i j:=by
  simp [pending,marks,List.range_eq_range']


structure Dispatch (a : Recipe .rect (2*k) (4*k+1)) (b : Nat) (prog : List Code)
    (pc p q ret : Nat) : Prop extends WalkSite a b prog (pc+2) p q ret where
  front : Lines b pc firstTwo prog

theorem retire (sc : Scalars P) (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled T sc inp s)
    (v : Double.Valid (physical inp.n) (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest H.main (physical inp.n) (event s.line i j r))
    (mk : Marker.Stored H.main s.line) (con : Const H.env)
    (data : ∀y∈axes s, Decode.Data H.main s.line name y)
    (idx₀ : Indexed s.line name top) (size : top≤physical inp.n)
    (st : Start prog inp (pack x X pc) n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (paid : FiveStoreBudget.run (width inp.n) S
      (detach F ((marks (physical inp.n) s.line i j).map name))=some (U,t))
    (loc : Dispatch a b prog pc p q ret)
    (low : pc+6≤n) (hp : p+5≤n) (hq : q+5≤n) (hr : ret≤n)
    (space : Small b (n+sweepRate a inp.n (physical inp.n) (marks (physical inp.n) s.line i j).length t)) :
    ∃Z B cost,Run C (env C inp weights) prog (state C H (pack x X pc))
      (.step (state C B (pack x Z ret))) cost ∧
      cost≤4+sweepRate a inp.n (physical inp.n) (marks (physical inp.n) s.line i j).length t ∧
      Visit H B (physical inp.n) (physical inp.n) ∧
      Start prog inp (pack x Z ret) (n+cost) ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧ Frame a.tab (physical inp.n) D X Z:=by
  have small:=space.down (Nat.le_add_right n _)
  have fit : physical inp.n≤n:=buf.live.factors.dim ▸ st.moves.2 1
  have sn:=small.down fit
  obtain ⟨G,start,vi⟩:=enterAt C (env C inp weights) con loc.front st small buf
  have facts : Facts H s name i j (physical inp.n) (pc+2) p prog:=by
    constructor
    · intro z ok
      have mz:=((literal (i:=i) (j:=j) en r z).mp ok).1
      have m : z∈axes s:=(_root_.of_decide_eq_true mz).1
      exact ⟨(data _ m).fwd,(idx₀.lt _ m).trans_le size⟩
    intro z G u l _ C I σ
    exact selectDonor C I σ en r v d mk u l sn loc.loop
  rw [←marks_eq] at space paid ⊢
  obtain ⟨Z,B,k,paid₀,w₀,h₀,q₀,b₀,f₀⟩:=sweep sc C weights sn vi (Nat.zero_add _) facts
    (Track.startAt st (Nat.le_refl _) (show pc+2≤n by omega)) buf paid loc.toWalkSite
    (by omega) hp hq hr space
  exact ⟨Z,B,_,start.append paid₀,Nat.add_le_add_left w₀ _,h₀,
    Track.startAt q₀ (by omega) (by omega),b₀,f₀⟩

#print axioms retire

end Fuse
end Flow
end WordRAM.Native.Consult.Track

