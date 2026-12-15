import WordClockHeapService
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}


/-- A one-leaf service has no responsibility for the ancestor chain:
on a miss it changes only the elected payload, branches to the common
relink loop and returns a control invariant stable under that loop.
The final field edits and other ports remain outside this continuation. -/
structure Service (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P)
    (weights:Ix b→Word b) (prog:List Code) (S:FiveStore.Store F)
    (sc:Scalars P) (x:Sheet F P) (dec:Coord→Option Nat) (N R w K:Nat)
    (V:Store) (M:Nat→Int) (base start stop:Nat)
    (inv:Bank x→Machine b f→Prop) (out:Option Key→Machine b f→Prop) : Prop where
  empty:∀{t σ H},Live sc u x dec N R w K V M base stop inv t σ H →
    headKey t=none→ Part a C u weights prog S ⟨σ,H⟩ (out none) 0 128
  hit:∀{t σ H g},Live sc u x dec N R w K V M base stop inv t σ H →
    headKey t=some g→ Listed (task x) g→ FiveScan.lookup (task x) g≠0 →
    Part a C u weights prog S ⟨σ,H⟩ (out (some g)) 1 128
  miss:∀{t σ H g},Live sc u x dec N R w K V M base stop inv t σ H →
    headKey t=some g→ Listed (task x) g→ FiveScan.lookup (task x) g=0 →
    Part a C u weights prog S ⟨σ,H⟩
      (Served sc u x dec N R w K V M base start stop inv t σ) 1 128

def tally (o:FiveScan.Outcome Nat (ParityPrice.Lex P)) := o.misses.length+o.winner.toList.length

def expense (R w:Nat) (x:Sheet F P) (n:Nat) (t:Bank x) :=
  let z:=walk (task x) (FiveScanFast.step (task x)) n t
  128*(1+z.1.misses.length)+19*z.2+
    (path (task x) (FiveScanFast.step (task x)) n t).length*(268+2427*R+209*w)

theorem noWork (on:Live sc u x dec N R w K V M base stop inv t σ H)
    (len:(model (earlier (task x)) (FiveScanFast.series (task x)) t).length≤0) :
    headKey t=none:=by
  rw [headKey,FiveScanTree.front _ _ on.good,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)]
  rfl

theorem walkAll (L:WordAudit.Clock.Heap.Route b start pc q stop prog)
    (serve:Service a C u weights prog S sc x dec N R w K V M base start stop inv out)
    (on:Live sc u x dec N R w K V M base stop inv t σ H)
    (len:(model (earlier (task x)) (FiveScanFast.series (task x)) t).length≤n) :
    Part a C u weights prog S ⟨σ,H⟩
      (out (walk (task x) (FiveScanFast.step (task x)) n t).1.winner)
      (tally (walk (task x) (FiveScanFast.step (task x)) n t).1)
      (expense R w x n t) := by
  induction n generalizing σ H t with
  | zero =>
    simp only [expense,walk,path,List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.mul_one]
    exact serve.empty on (noWork on len)
  | succ n ih =>
    rw [expense,walk,path]
    cases eq:FiveScanTree.top t with
    | none =>
      simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.mul_one]
      exact serve.empty on eq
    | some g=>
      have listed:=WordClockTrace.head _ _ on.good on.listed eq
      by_cases zero:FiveScan.lookup (task x) g=0
      · simp only [ite_eq_left zero,List.length_cons,List.length_append]
        let p:=pop (earlier (task x)) (FiveScanFast.step (task x)) t
        have decLen:(model (earlier (task x)) (FiveScanFast.series (task x)) p.1).length≤n:=by
          obtain ⟨_,tail,_⟩:=FiveScanTree.serving _ _ _ (FiveScanFast.cursor _) on.good
          unfold p
          rw [tail,List.length_tail]
          omega
        let z:=walk (task x) (FiveScanFast.step (task x)) n p.1
        let fees:=19*p.2+(repair (earlier (task x)) (FiveScanFast.step (task x)) t).length*(268+2427*R+209*w)
        have after:∀s,Served sc u x dec N R w K V M base start stop inv t σ s→
            Part a C u weights prog S s (out z.1.winner) (tally z.1) (fees+expense R w x n p.1):=by
          intro s ok
          obtain ⟨τ,Y,cost,run,go,bill⟩:=progress (C:=C) (weights:=weights) L on ok
          have affordable:cost≤fees:=Nat.le_trans (Nat.le_add_right _ _) bill
          exact Part.pad (Nat.le_refl _) (Nat.add_le_add_right affordable _)
            (Part.host run (ih go decLen))
        have full:=(serve.miss on eq listed zero).more after
        refine Part.pad ?_ ?_ full
        · unfold tally z p;simp only [List.length_cons];omega
        unfold fees expense p
        dsimp only
        rw [Nat.add_mul]
        omega
      simp only [ite_eq_right zero,List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.mul_one]
      exact serve.hit on eq listed zero

#print axioms walkAll
end Repair
end WordRAM.FieldCPU


