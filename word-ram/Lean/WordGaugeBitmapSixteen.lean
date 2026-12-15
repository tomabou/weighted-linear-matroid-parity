import WordGaugeBitmapBill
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

theorem ready16 (loc : Lines b p (code T p) prog)
    (room : Small b 26) (fit : D+16*N≤n) (space : Small b n) (head : Small b (header T+5))
    (buf : Buffer T S N w D X) (d : Display C x X σ n) :
    ∃τ,Run C I prog (atPC σ H p) (.step (atPC τ H (p+22))) (18*N+5) ∧
      Display C x X τ n ∧ Scan.Valid τ N D 0 ∧ index τ 16=index σ 16:=by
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
    ⟨l₁,l₂,l₃⟩,eq 16 (head.down (by omega)) (by decide) (by decide) (by decide)⟩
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

#print axioms ready16
end Sweep
end WordRAM.Native.Consult.Track

namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

open Ordinary
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save ownEnv captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read)
open Pane (Directory key address)
open Probe (index)
namespace Prescan
variable {f₀ D pc : Nat} {C : Codec F f₀} {I : InputROM b f₀}
  {σ τ υ : State b f₀} {H L : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P} {ct : Ctrl F P}

open Scan (Keep Valid load ptr done loadAt exitAt)


open Decode (Lookup directory)
open Tint (number)
theorem scan16 (loc : Placed b pc prog) (d : Directory b n D N X s name)
    (disp : Consult.Display C ct X σ n) (model : WordField.Indexed s name t)
    (start : Scan.Valid σ N D 0) (live : tracks H.main 0 N (number s.desk)) (c : Const H.env) :
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+12))) q ∧
      q≤212*N+2 ∧ Progress H Y N N s name ∧ Consult.Display C ct X τ n ∧ index τ 16=index σ 16 := by
  have a:=directory d disp model
  obtain ⟨τ,Y,q,r,l,p,k,h,z⟩:=full (C:=C) (I:=I) loc a start (Nat.zero_le _) (initial (s:=s) live c name)
  have hi:=d.hi
  refine ⟨τ,Y,q,r,l,p,⟨?_,k.data.trans disp.data,k.out.trans disp.out,?_⟩,k.fixed _ (a.reg.down (by decide)) (by decide) (by decide) (by decide)⟩
  · intro i si f
    unfold StencilQuiet.Fixed at f
    rw [k.fixed _ si (by omega) (by omega) (by omega),disp.fixed _ si (by unfold StencilQuiet.Fixed;omega)]
  intro i u
  by_cases e : i=11
  · subst i;have q : index τ 11=N:=h.2.1;omega
  by_cases g : i=12
  · subst i;omega
  by_cases l : i=13
  · subst i;have q : index τ 13=Pane.key D N N:=h.2.2
    unfold Pane.key at q;omega
  rw [k.fixed _ (a.reg.down (by omega)) e g l];exact disp.low i u

#print axioms scan16
end Prescan
end WordRAM.Native.Low32.Chrono


