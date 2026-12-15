import WordGiftInput
namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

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

def Verdict (s : Sheet F P) (σ : State b f) (pc q : Nat) :=
  (σ.pc.val=pc+4 ∧ Contact s) ∨
  (σ.pc.val=q ∧ ∃i j,s.line.desk.meet=some (i,j) ∧
    s.line.desk.ancestorAt i=s.line.desk.ancestorAt j ∧
    s.line.next=some (s.line.joining i j))

theorem FrameIn.classify (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (d : Display C x X σ n) (pins : Roots H s s.line.desk.meet)
    (hit : s.line.desk.meet=some (i,j))
    (jump : Lines b ret [.ordinary (.jump p)] prog)
    (loc : Lines b p (forkAt T q) prog)
    (pos : σ.pc.val=ret) (small : Small b q)
    (head : Small b (header T)) (space : Small b (physical inp.n+1)) (room : Small b 66) :
    ∃G τ t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,G⟩) t ∧ t≤180*physical inp.n+44 ∧
      FrameIn T inp sc s name S X G n top Q V M D₀ m K ∧
      Display C x X τ n ∧ Roots G s s.line.desk.meet ∧ Verdict s τ p q:=by
  have cap : Small b (p+4):=loc.cap
  have ok : Small b (ret+1):=jump.cap
  have low:=StencilQuiet.low T
  have dim : index σ (header T)=physical inp.n:=
    (d.fixed _ head (.inr (.inr low))).trans buf.live.dim
  have start : atPC σ H ret=⟨σ,H⟩:=by
    rw [←pos]
    simp only [atPC,Ordinary.go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  have move:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dest:=p)
    (ok.down (show ret≤ret+1 by omega)) (jump.line 0 (by change 0<1;decide))
  rw [start] at move
  obtain ⟨G,t,z,le,fr,k⟩:=fork (C:=C) (I:=I) (σ:=Ordinary.go σ p)
    r.en r.rows r.live pins hit loc (idx_eq (cap.down (by omega))) dim space room
  let dest:=if s.line.desk.ancestorAt i=s.line.desk.ancestorAt j then q else p+4
  refine ⟨G,Ordinary.go (Ordinary.go σ p) dest,_,.more move z,by omega,r.restore fr,
    ⟨d.fixed,d.data,d.out,d.low⟩,k,?_⟩
  have atDest : (Ordinary.go (Ordinary.go σ p) dest).pc.val=dest:=by
    apply idx_eq;unfold dest;split <;> assumption
  unfold Verdict
  rw [atDest]
  by_cases h : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j
  · exact .inr ⟨ite_eq_left h,i,j,hit,h,by rw [Frontline.next,hit];simp [h]⟩
  exact .inl ⟨ite_eq_right h,by rw [Frontline.next,hit];simp [h],i,j,hit⟩

def goalBound (a : RollKernel.Recipe .rect (2*k) (4*k+1))
    (s : Sheet F P) (inp : Input F P) (n p q : Nat) :=
  n+(s.line.desk.domain .plus).length*bump a inp+p+4+q

def spent (a : RollKernel.Recipe .rect (2*k) (4*k+1))
    (s : Sheet F P) (inp : Input F P) (d : Nat) :=
  (s.line.desk.domain .plus).length*rate a inp d (highRows inp) (highWidth inp)+180*physical inp.n+52

theorem displayAt (d : Display C x X σ n) (le : n≤t) : Display C x X σ t:=
  ⟨d.fixed,d.data,d.out,fun i hi=>(d.low i hi).trans le⟩

theorem startAt (d : Start prog inp (pack x X pc) n) (le : n≤t) (r : p≤t) :
    Start prog inp (pack x X p) t:=
  ⟨⟨r,fun i=>(d.moves.2 i).trans le⟩,d.prog.trans le,d.rows.trans le,
    d.pairs.trans le,d.columns.trans le⟩

#print axioms FrameIn.classify
end WordRAM.Native.Consult.Cross
