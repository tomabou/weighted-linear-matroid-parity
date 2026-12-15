import WordHighStartup
import WordAuditRate
namespace WordRAM.Native.Centers
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A B G : File b} {L : Nat→Nat→Int}


open Reopen
open Reopen.Gauge (Docket)
open Reopen.Gauge.Spine (depths)
open Low32.Flat (top key_mem paid pay prior)
open WordOrbit.Address (axes)
open WordOrbit.Raw (relPrice)
open WordOrbit.Raw.Affine (charge)
open WordRelative.Signed (Tiny)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative (Tagged)
variable {i j p q t : Nat} {W : Books P} {x : Sheet F P}



open Alarm (Label Ground)
open Stitch (Resident putAt before)
open Linear (Rule RoomFor)
open WordSize (mainAxis maxPrice)
open WordOrbit.Address (axes)
open ParityPrice
variable {X Y Z U:ParityPrice.Lex P} {dec:Coord→Option Nat} {a:Bool} {n:Nat}


open Low32.Flat (atAxis key_mem)
open Low32.Ingest (dir)
open WordRAM.Native.Dynamic (Feed Exact Same)
open Reentry (Chart)
variable {base start N : Nat} {D E : File b} {e e' : Expr} {z : Int}

open WordRoll.Buckets (ReadyAt Core expression walk nextReg)
open WordBootAuxCPU (jumpAt)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {J:File b} {v:Coord→Int} {args:Terms Nat} {dest:Nat}

open WordAudit (blockCount blockWidth blockDims)

theorem inventory (en:Enabled T sc u (after c)) :
    (axes (after c)).length≤6*grand u ∧ (after c).book.cs.length≤2*grand u ∧
    output c≤23*grand u+2 := by
  obtain ⟨ok,_,_,_,_,live⟩:=en.reached.authorized
  have le : (axes (after c)).length≤6*grand u := (ok.state.bounded live).2
  have eq : (axes (after c)).length=2*(grand u+(after c).book.cs.length) :=
    RoundState.countAxes ok.state.mounted.st ok.state.even
  have len:=WordRoll.size en.reached
  have packs:(after c).book.cs.length=(reserve (contactAt c).x.harvest.board).cs.length:=by
    let W:=reserve (contactAt c).x.harvest.board
    change (W.cs.map (Compact.cut W).put).length=W.cs.length
    rw [List.length_map]
  unfold output Reentry.size shiftEnd shiftStart WordRoll.Buckets.cuts
  unfold remaining PortController.span at len
  unfold remaining PortController.span

  omega

theorem cost (n a C s : Nat) (pos:1≤n) (sz:a≤6*n) (cuts:C≤2*n) (hi:s+C+a≤23*n+2) :
    let r:=blockCount n
    let w:=blockWidth n
    72+Batch C s r w + Batch a (s+C) r w ≤ 300000*(n*n*w) := by
  intro r w
  have ⟨lo,le,_,sq⟩:=blockDims pos
  have sw : w ≤ 4*n := le_trans (Nat.le_mul_of_pos_left _ lo) sq
  have nw : n≤n*w:=Nat.le_mul_of_pos_right _ lo
  have nnw : n*w≤n*n*w:=Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos)
  have price (v : Nat) (ok : v≤26000*n) : r*v ≤ 26000*(n*w) :=
    Nat.le_trans (Nat.mul_le_mul le ok) (by apply Nat.le_of_eq;ring)
  have rate (m : Nat) (cap:m≤25*n) : fee r w m ≤ 30000*(n*w) := by
    have d : layerCost w m 3+3≤26000*n := by
      unfold layerCost digitFee offFee entryFee diagFee quadCost
      omega
    have pp:=price _ d
    unfold fee Dynamic.fee insertCost Linear.primFee;omega
  have p₁:=Nat.mul_le_mul cuts (rate (s+C) (by omega))
  have p₂:=Nat.mul_le_mul sz (rate (s+C+a) (by omega))
  rw [show 2*n*(30000*(n*w))=60000*(n*n*w) by ring] at p₁
  rw [show 6*n*(30000*(n*w))=180000*(n*n*w) by ring] at p₂
  unfold Batch
  omega

theorem tariff (en:Enabled T sc u (after c)) :
    phaseFee c (blockCount (grand u)) (blockWidth (grand u)) ≤
    300000*(grand u*grand u*blockWidth (grand u)) := by
  obtain ⟨a,d,s⟩:=inventory en
  exact cost _ _ _ _ (by have:=en.legal.1;unfold grand;omega) a d s

#print axioms inventory
#print axioms tariff
end WordRAM.Native.Centers
