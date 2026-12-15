import WordFieldCapRead

namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 560000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)

variable {A : Desk F P} {e₂ : Expr}


theorem SeenAt.keep (s : SeenAt h N x) (a : Const ρ) (e : Same h g 5 4 1) : SeenAt g N x := by
  have fix (d : Nat) (sz : d≤66) (ne : d≠5) (j k : Nat) :
      get g .gram d j k=get h .gram d j k := by
    have t:=e.gr d (a.space.down sz) j _ (show Small b (WordRAM.idx b k).val from (WordRAM.idx b k).isLt) (.inl ne)
    have q : WordRAM.idx b (WordRAM.idx b k).val=WordRAM.idx b k:=Fin.ext (idx_eq (WordRAM.idx b k).isLt)
    unfold get at t;rw [q] at t
    exact t
  exact ⟨⟨fun k m=>(fix 2 (by decide) (by decide) _ _).trans (s.idx.first k m),
    fun k m=>(fix 2 (by decide) (by decide) _ _).trans (s.idx.last k m),
    fun k m i h=>(fix 7 (by decide) (by decide) _ _).trans (s.idx.bits k m i h)⟩,s.live,
    fun k m=>(fix 8 (by decide) (by decide) _ _).trans (s.block k m),
    fun k m=>(fix 8 (by decide) (by decide) _ _).trans (s.marks k m),
    fun k m i h=>(fix 8 (by decide) (by decide) _ _).trans (s.plus k m i h)⟩

theorem subsection (a : Const ρ) (src : SeenAt old N x) (n : Small b N)
    (jrn : Placed old x) (room : Small b x.book.cs.length) (cap : ∀i∈x.book.cs,i<N) :
    Segment old ρ 4 x.book.cs id (falling x) (label 2 .outer) (check (label 2 .outer)) 36 1200 := by
  intro i m g fr
  have ok : Const (bind ρ .outer i):=⟨a.one,a.neg,a.space⟩
  have idx : atReg (bind ρ .outer i) .outer i:=one_bound (room.down (Nat.le_of_lt m))
  have r:=lookup ok idx jrn.keys (by decide) m fr
  have z:=Flat.axis_mem m
  refine ⟨⟨_,r,by decide⟩,n.down (Nat.le_of_lt (cap _ z)),?_⟩
  obtain ⟨_,ev,le⟩:=holds ok (src.keep a fr) n (.raw r (by decide)) z
  have eq (a : Bool) : bit a=(a.toNat:Int):=by cases a <;>rfl
  rw [eq] at ev
  exact ⟨_,ev,Nat.le_trans le (by decide)⟩

def gather := Cmd.both (clear 4) (.loop .outer (read0 9) (emit 4 (label 2 .outer) (check (label 2 .outer))))

theorem collect (a : Const ρ) (src : SeenAt old N x) (n : Small b N)
    (jrn : Placed old x) (cap : ∀i∈x.book.cs,i<N) :
    ∃g fee, Exec old ρ gather g fee ∧ fee≤60+1369*x.book.cs.length ∧ Same old g 5 4 1 ∧
       Tape g 4 (x.book.cs.filter (falling x)) := by
  have room : Small b x.book.cs.length := by
    have f : Fits b (get old .gram 5 0 9):=(old .gram (WordRAM.idx b 5) (WordRAM.idx b 0) (WordRAM.idx b 9)).property
    rw [jrn.count] at f
    exact f
  obtain ⟨g,e,f,t⟩:=reset a (d:=4) (by decide) old
  have q : Eval g ρ (read0 9) x.book.cs.length 32 := by
    rw [←jrn.count,←f.gr 5 (a.space.down (by decide)) 0 9 (a.space.down (by decide)) (.inr (by omega))]
    exact .load (a.literal 5 (by decide)) zero_read (a.literal 9 (by decide))
  obtain ⟨y,k,r,l,s,u⟩:=walk a (by decide) t (room.down (by simp)) f (subsection a src n jrn room cap) q
  rw [List.map_id,List.nil_append] at u
  exact ⟨_,_,.both e r,by omega,s,u⟩

#print axioms collect
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
