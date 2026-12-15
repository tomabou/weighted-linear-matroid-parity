import WordGrowColdRows
import WordGrowColdSweep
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
open FieldCPU.Repair.Reseat (At)
open WordBootCursor (write write_read write_other)

def trim:List Code:=
  [.ordinary (.lit (.reg 10) 0),.ordinary (.lit (.reg 11) 0),
   .ordinary (.lit (.reg 12) 0),.ordinary (.lit (.reg 13) 0)]

def plan (T:TensorBlocks.Table) (p:Nat):List Code:=
  ColdSweep.code T p++(words 0 (p+23) .ti++(words 1 (p+33) .tj++trim))

theorem len (T:TensorBlocks.Table) (p:Nat):(plan T p).length=47:=rfl

structure Clean (σ τ:State b f):Prop where
  clear:∀i,10≤i→i≤13→index τ i=0
  keep:∀i,Small b i→(i<10 ∨ 13<i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem trimAt (loc:Lines b p trim prog) (size:Small b 13):
    ∃τ,Run C I prog (atPC σ H p) (.step (atPC τ H (p+4))) 4 ∧ Clean σ τ:=by
  have cap:Small b (p+4):=loc.cap
  have sm (j:Nat) (l:j<4):=cap.down (show p+j≤p+4 by omega)
  have site (j:Nat) (l:j<4):=loc.line j l
  let A:=WordBootCursor.write σ 10 0
  let B:=WordBootCursor.write A 11 0
  let D:=WordBootCursor.write B 12 0
  let E:=WordBootCursor.write D 13 0
  have h₀:=WordBootRows.litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=10) (z:=0)
    (sm 0 (by decide)) (site 0 (by decide))
  have h₁:=WordBootRows.litAt (C:=C) (I:=I) (σ:=A) (H:=H) (r:=11) (z:=0)
    (sm 1 (by decide)) (site 1 (by decide))
  have h₂:=WordBootRows.litAt (C:=C) (I:=I) (σ:=B) (H:=H) (r:=12) (z:=0)
    (sm 2 (by decide)) (site 2 (by decide))
  have h₃:=WordBootRows.litAt (C:=C) (I:=I) (σ:=D) (H:=H) (r:=13) (z:=0)
    (sm 3 (by decide)) (site 3 (by decide))
  refine ⟨E,.more h₀ (.more h₁ (.more h₂ (.one h₃))),?_,?_,rfl,rfl⟩
  · intro i l u
    have si:=size.down u
    by_cases a:i=13
    · subst i;exact write_read _ _ small_zero
    rw [show index E i=index D i from write_other _ _ size si a]
    by_cases c:i=12
    · subst i;exact write_read _ _ small_zero
    rw [show index D i=index B i from write_other _ _ (size.down (by decide)) si c]
    by_cases d:i=11
    · subst i;exact write_read _ _ small_zero
    rw [show index B i=index A i from write_other _ _ (size.down (by decide)) si d]
    rw [show i=10 by omega];exact write_read _ _ small_zero
  intro i si u
  exact (write_other D 0 size si (by omega)).trans
    ((write_other B 0 (size.down (by decide : 12≤13)) si (by omega)).trans
    ((write_other A 0 (size.down (by decide : 11≤13)) si (by omega)).trans
     (write_other σ 0 (size.down (by decide : 10≤13)) si (by omega))))

theorem gather (d:Directory b n D N X s.line id)
    (fixed:∀j,Small b j→27≤j→index σ j=X.ix j)
    (eq:∀i<ls.length, s.line.desk.shelf.axes[j₀+i]?=ls[i]?)
    (size:j₀+ls.length≤N) : ListAt σ (D+15*N+j₀) ls := by
  have hi:=d.hi
  have lo:=d.lo
  refine ⟨by omega,d.cap.down (by omega),?_⟩
  intro j mj
  have look:ls[j]?=some (atAxis ls j):=by rw [atAxis,List.getElem?_eq_getElem mj];rfl
  have hit: s.line.desk.shelf.axes[j₀+j]?=some (atAxis ls j):=(eq j mj).trans look
  have hdr:=d.hdr _ (List.mem_of_getElem? hit)
  refine ⟨Pane.address D N (atAxis ls j),?_,hdr.base,hdr.cap,
    (fixed _ hdr.cap (by have:=hdr.base;omega)).trans hdr.label⟩
  rw [Nat.add_assoc, fixed _ (d.cap.down (by omega)) (by omega)]
  exact d.list _ _ hit

structure Preserved (h z:Mem b) : Prop where
  gr:∀p,Small b p→p≠14→∀j k,get z .gram p j k=get h .gram p j k
  other:∀t,t≠.gram→z t=h t

theorem saved (f₀:Chrono.Frame H.main J.main 14 0) (f₁:Chrono.Frame J.main G.main 14 1) :
    Preserved H.main G.main:=by
  refine ⟨?_,fun t ne=>(f₁.other t ne).trans (f₀.other t ne)⟩
  intro p sp ne j k
  have c:= (f₁.gr p sp _ (idx b j).isLt (.inl ne) k).trans (f₀.gr p sp _ (idx b j).isLt (.inl ne) k)
  unfold get at *
  rw [show idx b (idx b j).val=idx b j by exact Fin.ext (idx_eq (idx b j).isLt)] at c
  exact c

def fee (s:Sheet F P) (N:Nat) :=
  (19*N+5)+(57*s.line.desk.shelf.B.length+11)+(59*s.line.desk.shelf.N.length+11)+4

structure Receipt (H G:File b) (s:Sheet F P):Prop where
  frame:Preserved H.main G.main
  aux:G.aux=H.aux
  keep:∀r,r≠.dig → r≠.inner → G.env r=H.env r
  cn:Const G.env
  zero:atReg G.env .inner 0
  journal:Salary.Roster.Journal.Placed G.main s

theorem board (site:At p (plan T p) prog) (room:Small b (p+47))
    (d:Directory b n D N X s.line id) (fixed:∀j,Small b j→27≤j→index σ j=X.ix j)
    (head:Small b (header T+5)) (dim:Native.labelAt σ (.reg (header T))=N)
    (ptr:D=index σ (header T+5)+N)
    (eq:s.line.desk.shelf.axes=s.line.desk.shelf.B++s.line.desk.shelf.N)
    (size:s.line.desk.shelf.axes.length≤N)
    (fmt:s.book.cs=[]) (count:get H.main .gram 5 0 9=0)
    (cn:Const H.env) (zero:atReg H.env .inner 0)
    (left:atReg H.env .ti s.line.desk.shelf.B.length)
    (right:atReg H.env .tj s.line.desk.shelf.N.length):
    ∃τ G,Run C I prog (atPC σ H p) (.step (atPC τ G (p+47))) (fee s N) ∧
      Clean σ τ ∧ Receipt H G s:=by
  unfold plan at site
  obtain ⟨up,down⟩:=site.split (n:=23) rfl
  obtain ⟨l,r₀⟩:=down.split (n:=10) rfl
  obtain ⟨r,z⟩:=r₀.split (n:=10) rfl
  obtain ⟨σ₁,a,dat,out,hd,saved₀⟩:=ColdSweep.ready (C:=C) (I:=I) (H:=H)
    (up.lines (n:=23) rfl (room.down (by omega))) (cn.space.down (by decide))
    (d.cap.down d.hi) head dim ptr
  have keep (j:Nat) (sm:Small b j) (hj:27≤j):index σ₁ j=X.ix j:=
    (saved₀ _ sm (by omega) (by omega) (by omega)).trans (fixed _ sm hj)
  rw [eq,List.length_append] at size
  have list₀:ListAt σ₁ (D+15*N) s.line.desk.shelf.B:=by
    refine gather (j₀:=0) d keep ?_ (by omega)
    intro i hi
    rw [Nat.zero_add,eq,List.getElem?_append_left hi]
  have list₁:ListAt σ₁ (D+15*N+s.line.desk.shelf.B.length) s.line.desk.shelf.N:=by
    refine gather d keep ?_ size
    intro i _
    rw [eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  obtain ⟨σ₂,J,a₀,r₁,k₁,old⟩:=scan (C:=C) (I:=I) (j₀:=0) (Q₀:=.ti)
    (l.lines (n:=10) rfl (room.down (by omega))) (by decide) left (by decide) (by decide) list₀ hd cn zero
  have right₁:atReg J.env .tj s.line.desk.shelf.N.length:=by
    unfold atReg
    rw [r₁.keep .tj (by decide) (by decide)]
    exact right
  obtain ⟨σ₃,G,a₁,r₂,k₂,_⟩:=scan (C:=C) (I:=I) (j₀:=1) (Q₀:=.tj)
    (r.lines (n:=10) rfl (room.down (by omega))) (by decide) right₁ (by decide) (by decide)
    (list₁.keep k₁) old r₁.cn r₁.zero
  obtain ⟨τ,rc,e⟩:=trimAt (C:=C) (I:=I) (σ:=σ₃) (H:=G) (z.lines (n:=4) rfl room)
    (cn.space.down (by decide))
  have preserve:=saved r₁.frame r₂.frame
  refine ⟨τ,G,((a.append a₀).append a₁).append rc,
    ⟨e.clear,?_,e.data.trans (k₂.data.trans (k₁.data.trans dat)),e.out.trans (k₂.out.trans (k₁.out.trans out))⟩,
    ⟨preserve,r₂.aux.trans r₁.aux,fun r u v=>(r₂.keep r u v).trans (r₁.keep r u v),
      r₂.cn,r₂.zero,⟨?_,r₂.stored,?_,?_⟩⟩⟩
  · intro j sm l
    exact (e.keep j sm l).trans ((k₂.keep j sm (by omega) (by omega)).trans
      ((k₁.keep j sm (by omega) (by omega)).trans (saved₀ j sm (by omega) (by omega) (by omega))))
  · intro j hj
    exact (r₂.frame.gr 14 (cn.space.down (by decide)) 0 small_zero (.inr (by decide)) j).trans (r₁.stored j hj)
  · rw [fmt]
    exact fun _ h=>(Nat.not_lt_zero _ h).elim
  rw [fmt,List.length_nil]
  exact (preserve.gr 5 (cn.space.down (by decide)) (by decide) _ _).trans count

#print axioms board
end ColdRows
end WordRAM.Native.Consult.Track
