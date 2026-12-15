import WordGaugeDeckDrive
import WordFieldDonorArchiveImage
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

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain Delta)
open WordBootAuxCPU (jumpAt)
open WordRAM.FieldCPU.DonorScan.Deck (test)
variable {halt:Nat}

open RollKernel (Recipe)
open WordRAM.FieldCPU.DonorScan (archiveImage archiveFront beforeBody retainedAt archiveCutpoint renewPC)
variable {l:Nat}

def prelude (front:List Code) (halt:Nat):=front++drive front.length halt
def image (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code) (halt:Nat):=
  archiveImage a (prelude front halt) front.length back
def returnPC (a:Recipe .rect (2*l) (4*l+1)) (front:List Code) (halt:Nat):=
  renewPC a (prelude front halt) front.length+1

theorem shortLength (front:List Code) (halt:Nat):(prelude front halt).length=front.length+75:=by
  rw [prelude,List.length_append,drive_length]
theorem longLength (front:List Code) (halt:Nat):
    (archiveFront (prelude front halt) front.length).length=front.length+79:=by
  rw [archiveFront,List.length_append,List.length_append,shortLength]
  rfl

theorem located (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (cap:Small b (front.length+75)):
    Site (image a front back halt) b front.length (drive front.length halt):=by
  obtain ⟨rest,h⟩:=beforeBody a (prelude front halt) front.length back
  refine ⟨by rw [drive_length];exact cap,?_⟩
  intro i mi
  rw [image,h,prelude,List.append_assoc,List.getD,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left mi]
  rfl

theorem leave (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (cap:Small b (front.length+75)) (pos:atReg file.env .ti 0):
    Run codec I (image a front back halt) (atPC σ file front.length)
      (.step (atPC σ file halt)) 6:=by
  have r:=depart (j:=0) (halt:=halt) (σ:=σ) (codec:=codec) (I:=I) (file:=file)
    (located a front back cap) pos
  rw [ite_eq_left rfl] at r;exact .one r

theorem oldLoad (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (cap:Small b (front.length+75)) (s:Boot file.env c p M)
    (u₀:Supply file.main c) (off:atReg file.env .ti (j+1:Nat))
    (cur:Chain file.main (physical u.n) c xs (j+1))
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (old:fromCut c j∉(contactAt c).x.harvest.board.new):
    let z:=stepFile file c j
    Run codec I (image a front back halt) (atPC σ file front.length)
      (.step (atPC σ z (prelude front halt).length)) 97 ∧
      Boot z.env c p M ∧ atReg z.env .ti j:=by
  have h:baseRow c j=0:=by
    by_contra! ne
    exact old ((born cur.limit).mp ne)
  have r:=advanceCut (σ:=σ) (I:=I) (codec:=codec) (halt:=halt)
    (located a front back cap) s u₀ off cur legal re
  rw [ite_eq_left h] at r
  rw [shortLength]
  exact r

theorem newLoad (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (cap:Small b (front.length+75)) (s:Boot file.env c p M)
    (u₀:Supply file.main c) (off:atReg file.env .ti (j+1:Nat))
    (cur:Chain file.main (physical u.n) c xs (j+1))
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (born₀:fromCut c j∈(contactAt c).x.harvest.board.new):
    ∃τ Y t,Run codec I (image a front back halt) (atPC σ file front.length)
      (.step (atPC τ Y (archiveFront (prelude front halt) front.length).length)) t ∧
      Served τ c p M j ∧ Changes σ τ M (physical u.n) ∧
      Y.main=file.main ∧ Y.aux=file.aux ∧ Boot Y.env c p M ∧ atReg Y.env .ti j ∧
      t≤98+charge (physical u.n) M (totalT c+j):=by
  have loc:=located a front back (halt:=halt) cap
  obtain ⟨r,v,q⟩:=advanceCut (σ:=σ) (I:=I) (codec:=codec) loc s u₀ off cur legal re
  rw [ite_eq_right ((born cur.limit).mpr born₀)] at r
  obtain ⟨τ,Y,t,run,sv,ch,st,b',q',fee⟩:=arm (σ:=σ) (I:=I) (codec:=codec) v
    (u₀.panel cur) legal re q loc.right.left
  have jump:=jumpAt (C:=codec) (I:=I) (σ:=τ) (H:=Y) (dest:=front.length+79)
    (cap.down (show front.length+74≤front.length+75 by omega))
    (loc.line 74 (by rw [drive_length];decide))
  rw [longLength]
  exact ⟨τ,Y,_,r.append (run.append (.one jump)),sv,ch,st.1.symm,st.2.1.symm,b',q',by omega⟩

theorem oldReturn (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (cap:Small b ((prelude front halt).length+2)):
    Tick codec I (image a front back halt) (atPC σ file ((prelude front halt).length+2))
      (.step (atPC σ file front.length)) 1:=
  jumpAt cap (retainedAt a (prelude front halt) front.length back).2.2

theorem newReturn (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (cap:Small b (returnPC a front halt)):
    Tick codec I (image a front back halt) (atPC σ file (returnPC a front halt))
      (.step (atPC σ file front.length)) 1:=by
  apply jumpAt cap
  obtain ⟨len,h⟩:=archiveCutpoint a (prelude front halt) front.length back
  rw [image,h,returnPC,List.append_assoc,List.getD,List.getElem?_append_right (by rw [len];omega),
    len,Nat.add_sub_cancel_left]
  rfl

#print axioms newLoad
#print axioms newReturn
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
