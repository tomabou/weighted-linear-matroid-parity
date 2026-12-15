import WordBootPrimeAt
import WordAuditMixed
import WordFieldBootExact

/-! Produce a cold release template after reading the archived shape,
and prove that the numeric header remains the same in the running CPU.
The two local pieces execute on the same absolute instruction image. -/
namespace WordBootBoardAt
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.Native.Probe (index Lines)
open WordRAM.FieldCPU (Start state)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Gauss (arena high topAt)
open WordRAM.FieldCPU.Seal (kept slot)
open WordAudit.Foreign.Weave (cacheCost bootHere beginAt firstCost SafeAt OnHeader)
open StencilRelink (Buffer)
open StencilPort (header)
open PortController (grand)
open PortBill (physical)
open RollCode (Tape pack)
open TensorBlocks (Table)
open PortChart (Job fromResume fullStart)

set_option maxRecDepth 6400
set_option maxHeartbeats 1000000

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  {u : Input F P} {C : Codec F f} {I : InputROM b f}

theorem job [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] (T : Table) (sc : Scalars P)
    (legal : u.Legal) (even : u.m%2=0) (big : 4≤u.m) :
    ∃ J : Job F P, J.u=u ∧ J.header=header T ∧ J.reserve=RollRoute.reserve T := by
  obtain ⟨_,h,_,_,_,_,_,_⟩ := fullStart T PortChart.PriceBank.program 4 [] sc legal even big
    PortChart.PriceBank.uniform
  exact ⟨fromResume T h legal even,rfl,rfl,rfl⟩

def summaryBound (T : Table) (p n N : Nat) :=
  max (n+cacheCost N) (WordBootPrimeAt.next T p)

variable {T : Table} {prog : List Code} {p n resume w : Nat} {x : Ctrl F P}
  {X : Tape F} {H : File b} {S : FiveStore.Store F}

def Archived (σ : State b f) (u : Input F P) (D N : Nat) :=
  index σ (slot D N)=u.g ∧ index σ (slot D N+1)=ParityPriceDigits.count u

theorem segment [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] (J : Job F P)
    (h : J.header=header T) (restr : J.reserve=RollRoute.reserve T)
    (highJ : X.ix (header T+1)=topAt T J.u)
    (L : Lines b p (WordBootPrimeAt.text T p) prog)
    (R : Lines b (WordBootPrimeAt.next T p) (beginAt T (WordBootPrimeAt.next T p) resume) prog)
    (start : Start prog J.u (pack x X p) n) (buf : Buffer T S J.N w (arena T J) X)
    (saved : kept (arena T J) J.N J.u X)
    (room : Small b (summaryBound T p n J.N+firstCost J.u))
    (headerRoom : Small b (header T+5)) (archiveRoom : Small b (slot (arena T J) J.N+1))
    (dirRoom : Small b (arena T J+16*J.N))
    (endAt : Small b resume) :
    ∃ τ t, Run C I prog (state C H (pack x X p)) (.step ⟨τ,H⟩) t ∧
      t≤cacheCost J.N+firstCost J.u ∧ τ.pc.val=resume ∧ SafeAt T J τ ∧
      Shown C x T J.N (arena T J) X τ (summaryBound T p n J.N+firstCost J.u) ∧
      OnHeader τ X (arena T J) J.N ∧ Archived τ J.u (arena T J) J.N := by
  let B := summaryBound T p n J.N
  let p' := WordBootPrimeAt.next T p
  have small : Small b (n+cacheCost J.N) :=
    room.down (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
  have top : X.ix (header T+1)=high J := highJ.trans (WordRAM.FieldCPU.Gauss.top_eq restr h).symm
  have venue := WordAudit.Foreign.Weave.venue h top
  have hi : 27≤X.ix (header T+1) := by
    have l := venue.lo
    have t := venue.highEnd
    unfold WordAudit.Foreign.Weave.cursorAt at t
    omega
  obtain ⟨σ,a,r,hFee,pos,dim,shown,still⟩ := WordBootPrimeAt.segment
    (C:=C) (I:=I) (H:=H) T J.legal J.even L start buf saved hi small headerRoom archiveRoom
  have bigger (v : Nat) (act : v≤n) : v≤B :=
    Nat.le_trans act (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
  have start' : Start prog J.u (pack x X p') B :=
    ⟨⟨Nat.le_max_right _ _,fun i=>bigger _ (start.moves.2 i)⟩,
     bigger _ start.prog,bigger _ start.rows,bigger _ start.pairs,bigger _ start.columns⟩
  have shown' : Shown C x T J.N (arena T J) X σ B :=
    ⟨shown.keep,shown.data,shown.out,fun i s=>Nat.le_trans (shown.low i s) (Nat.le_max_left _ _)⟩
  obtain ⟨τ,c,s,fee',pc,safe,current,hold⟩ := bootHere (C:=C) (I:=I) (H:=H) h top R pos
    start' shown' buf dim room endAt
  change a≤cacheCost J.N at hFee
  have keep (i : Nat) (fit : Small b i) (low : 26<i)
      (left : i<WordAudit.Foreign.Weave.saveAt (arena T J) J.N) : index τ i=X.ix i :=
    (hold i fit low (.inl left)).trans
      (still i fit (by omega) (by omega) (by omega) (by omega))
  refine ⟨τ,a+c,r.append s,by omega,pc,safe,current,?_,?_⟩
  · intro i lo up
    have wide := (WordAudit.Foreign.Weave.scale_ok J).1
    exact keep i (dirRoom.down (Nat.le_of_lt up)) (by omega)
      (by unfold WordAudit.Foreign.Weave.saveAt; omega)
  · have wide := (WordAudit.Foreign.Weave.scale_ok J).1
    have each (a : Nat) (le : a≤1) : index τ (slot (arena T J) J.N+a)=X.ix (slot (arena T J) J.N+a) :=
      keep _ (archiveRoom.down (by omega)) (by unfold slot;omega)
        (by unfold WordAudit.Foreign.Weave.saveAt slot;omega)
    exact ⟨(by simpa only [Nat.add_zero] using (each 0 (by decide)).trans saved.1),
      (each 1 (by decide)).trans saved.2⟩

#print axioms segment
end WordBootBoardAt
