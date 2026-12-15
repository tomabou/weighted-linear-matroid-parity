import WordGiftPrescan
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

namespace Sweep
open WordBootCursor (write bump write_read write_other bump_read bump_other addAt)
open WordBootScanInit (movAt)
open WordBootAuxCPU (leAt)
def code (T : TensorBlocks.Table) (p : Nat) : List Code :=
  [.ordinary (.mov (.reg 10) (.reg (header T))),
   .ordinary (.mov (.reg 13) (.reg (header T+5))),
   .ordinary (.lit (.reg 11) 0),
   .ordinary (.le (.reg 10) (.reg 11) (p+21)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.inc (.reg 11) (.reg 11)),.ordinary (.jump (p+3)),
   .ordinary (.lit (.reg 11) 0)]

theorem stride {j : Nat} (pos : 0<j) (cap : Small b (p+j))
    (a : ∀i<j,prog.getD (p+i) (.ordinary .abort)=.ordinary (.inc (.reg 13) (.reg 13)))
    (room : Small b 13) (fit : Small b (index σ 13+j)) :
    ∃τ,Run C I prog (atPC σ H p) (.step (atPC τ H (p+j))) j ∧
      τ.data=σ.data ∧ τ.out=σ.out ∧ index τ 13=index σ 13+j ∧
      ∀k,Small b k→k≠13→index τ k=index σ k:=by
  induction j generalizing σ p with
  | zero =>
    omega
  | succ j ih=>
    have step:=addAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=13)
      (cap.down (show p≤p+j.succ by omega)) (a 0 (by omega))
    have e : index (WordBootCursor.bump σ 13) 13=index σ 13+1:=bump_read _ _ (fit.down (show index σ 13+1≤_ by omega))
    cases Nat.eq_zero_or_pos j with
    | inl h =>
      subst j
      exact ⟨_,.one step,rfl,rfl,e,fun _ s ne=>bump_other _ room s ne⟩
    | inr pos =>
     obtain ⟨τ,v,d,c,h,g⟩:=ih pos (p:=p+1) (σ:=WordBootCursor.bump σ 13) (cap.down (by omega))
      (fun i l=>by rw [show p+1+i=p+(i+1) by omega];exact a _ (by omega)) (by rw [e];exact fit.down (by omega))
     rw [show p+j.succ=p+1+j by omega,show j+1=1+j by omega]
     exact ⟨τ,.more step v,d,c,by omega,fun k s n=>(g k s n).trans (bump_other _ room s n)⟩

def Ptr (σ : State b f) (D N i : Nat) : Prop :=
  index σ 10=N ∧ index σ 11=i ∧ index σ 13+15*(N-i)=D+14*N

theorem loop (loc : Lines b p (code T p) prog)
    (room : Small b 13) (fit : Small b (D+16*N))
    (v : Ptr σ D N i) (rest : i+k=N) :
    ∃τ,Run C I prog (atPC σ H (p+3)) (.step (atPC τ H (p+21))) (18*k+1) ∧
      τ.data=σ.data ∧ τ.out=σ.out ∧ Ptr τ D N N ∧
      ∀k,Small b k→k≠11→k≠13→index τ k=index σ k:=by
  have cap : Small b (p+22):=loc.cap
  induction k generalizing σ i with
  | zero =>
    have e:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=10) (c:=11) (dest:=p+21)
      (cap.down (show p+3≤p+22 by omega)) (loc.line 3 (by change 3<22;decide))
    have q : labelAt σ (.reg 10)≤labelAt σ (.reg 11):=by
      rw [show labelAt σ (.reg 10)=N from v.1,show labelAt σ (.reg 11)=i from v.2.1];omega
    rw [ite_eq_left q] at e
    exact ⟨σ,.one e,rfl,rfl,by have h : i=N:=rest;subst i;exact v,fun _ _ _ _=>rfl⟩
  | succ k ih=>
    have e:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=10) (c:=11) (dest:=p+21)
      (cap.down (show p+3≤p+22 by omega)) (loc.line 3 (by change 3<22;decide))
    have q : ¬labelAt σ (.reg 10)≤labelAt σ (.reg 11):=by
      rw [show labelAt σ (.reg 10)=N from v.1,show labelAt σ (.reg 11)=i from v.2.1];omega
    rw [ite_eq_right q] at e
    have inc : ∀j<15,prog.getD (p+4+j) (.ordinary .abort)=.ordinary (.inc (.reg 13) (.reg 13)):=by
      intro j l
      rw [Nat.add_assoc,loc.line (4+j) (by change _<22;omega)]
      have h : j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8∨j=9∨j=10∨j=11∨j=12∨j=13∨j=14:=by omega
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>rfl
    obtain ⟨τ,r,d,c,a,b'⟩:=stride (C:=C) (I:=I) (σ:=σ) (H:=H) (p:=p+4) (j:=15) (by decide)
      (cap.down (by omega)) inc room (fit.down (by have:=v.2.2;omega))
    have h:=addAt (C:=C) (I:=I) (σ:=τ) (H:=H) (r:=11)
      (cap.down (show p+19≤p+22 by omega)) (loc.line 19 (by change 19<22;decide))
    have g:=jumpAt (C:=C) (I:=I) (σ:=WordBootCursor.bump τ 11) (H:=H) (dest:=p+3)
      (cap.down (show p+20≤p+22 by omega)) (loc.line 20 (by change 20<22;decide))
    have sm (j : Nat) (x : j≤13):=room.down x
    have last : labelAt τ (.reg 11)=i:=(b' 11 (sm _ (by decide)) (by decide)).trans v.2.1
    have next : Ptr (WordBootCursor.bump τ 11) D N (i+1):=by
      refine ⟨(bump_other _ (sm _ (by decide)) (sm _ (by decide)) (by decide)).trans
        ((b' 10 (sm _ (by decide)) (by decide)).trans v.1),?_,?_⟩
      · exact (bump_read _ _ (fit.down (show labelAt τ (.reg 11)+1≤_ by omega))).trans (by rw [last])
      have t : index (WordBootCursor.bump τ 11) 13=index τ 13:=bump_other _ (sm _ (by decide)) room (by decide)
      have:=v.2.2;omega
    obtain ⟨υ,x,u,y,w,z⟩:=ih next (by omega)
    rw [show 18*(k+1)+1=1+(15+(1+(1+(18*k+1)))) by omega]
    refine ⟨υ,.more e (r.append (.more h (.more g x))),u.trans d,y.trans c,w,?_⟩
    exact fun k s i j=>(z k s i j).trans ((bump_other _ (sm _ (by decide)) s i).trans (b' k s j))

theorem ready (loc : Lines b p (code T p) prog)
    (room : Small b 26) (fit : D+16*N≤n) (space : Small b n) (head : Small b (header T+5))
    (buf : Buffer T S N w D X) (d : Display C x X σ n) :
    ∃τ,Run C I prog (atPC σ H p) (.step (atPC τ H (p+22))) (18*N+5) ∧
      Display C x X τ n ∧ Scan.Valid τ N D 0:=by
  have cap : Small b (p+22):=loc.cap
  have dim : labelAt σ (.reg (header T))=N:=
    (d.fixed _ (head.down (by omega)) (.inr (.inr (StencilQuiet.low T)))).trans buf.live.dim
  have h:=StencilQuiet.low T
  let B:=X.ix (header T+5)
  have k : D=B+N:=buf.ptr
  let A:=WordBootCursor.write σ 10 N
  let J:=WordBootCursor.write A 13 B
  let U:=WordBootCursor.write J 11 0
  have sm (j : Nat) (le : j≤13):=room.down (show j≤26 by omega)
  have room:=sm 13 (le_refl _)
  have start : labelAt A (.reg (header T+5))=B:=
    (write_other _ _ (sm _ (by decide)) head (by omega)).trans
      (d.fixed _ head (.inr (.inr (by omega))))
  have a:=movAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=10) (cap.down (show p≤p+22 by omega))
    (loc.line 0 (by change 0<22;decide)) dim
  have b₁:=movAt (C:=C) (I:=I) (σ:=A) (H:=H) (r:=13) (cap.down (show p+1≤p+22 by omega))
    (loc.line 1 (by change 1<22;decide)) start
  have c:=WordBootRows.litAt (C:=C) (I:=I) (σ:=J) (H:=H) (r:=11) (z:=0)
    (cap.down (show p+2≤p+22 by omega)) (loc.line 2 (by change 2<22;decide))
  have v : Ptr U D N 0:=by
    refine ⟨(write_other _ _ (sm _ (by decide)) (sm _ (by decide)) (by decide)).trans
      ((write_other _ _ room (sm _ (by decide)) (by decide)).trans (write_read _ _ (space.down (by omega)))),
      write_read _ _ small_zero,?_⟩
    have g : index U 13=B:=(write_other _ _ (sm _ (by decide)) room (by decide)).trans
      (write_read _ _ (space.down (by omega)))
    omega
  obtain ⟨τ,y,dat,out,curr,f⟩:=loop (C:=C) (I:=I) (H:=H) loc room (space.down fit) v (Nat.zero_add N)
  have fin:=WordBootRows.litAt (C:=C) (I:=I) (σ:=τ) (H:=H) (r:=11) (z:=0)
    (cap.down (show p+21≤p+22 by omega)) (loc.line 21 (by change 21<22;decide))
  let Z:=WordBootCursor.write τ 11 0
  have eq (i : Nat) (hi : Small b i) (ne : i≠10) (ne' : i≠11) (ne'' : i≠13) : index Z i=index σ i:=
    (write_other _ _ (sm _ (by decide)) hi ne').trans ((f i hi ne' ne'').trans
      ((write_other _ _ (sm _ (by decide)) hi ne').trans
        ((write_other _ _ room hi ne'').trans (write_other _ _ (sm _ (by decide)) hi ne))))
  have l₁ : index Z 10=N:=(write_other _ _ (sm _ (by decide)) (sm _ (by decide)) (by decide)).trans curr.1
  have l₂ : index Z 11=0:=write_read _ _ small_zero
  have l₃ : index Z 13=Pane.key D N 0:=by
    have e : index Z 13=index τ 13:=write_other _ _ (sm _ (by decide)) room (by decide)
    unfold Pane.key;have:=curr.2.2;omega
  rw [show 18*N+5=1+(1+(1+(18*N+1+1))) by omega]
  refine ⟨Z,.more a (.more b₁ (.more c (y.append (.one fin)))),⟨?_,dat.trans d.data,out.trans d.out,?_⟩,
    l₁,l₂,l₃⟩
  · intro i si m
    have m':=m;unfold StencilQuiet.Fixed at m'
    exact (eq _ si (by omega) (by omega) (by omega)).trans (d.fixed _ si m)
  intro i hi
  by_cases e : i=10
  · subst i;omega
  by_cases e' : i=11
  · subst i;omega
  by_cases e'' : i=13
  · subst i;unfold Pane.key at l₃;omega
  rw [eq i (head.down (by omega)) e e' e''];exact d.low i hi

#print axioms ready
end Sweep
end WordRAM.Native.Consult.Track
