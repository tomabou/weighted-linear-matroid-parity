import WordAuditPairStamp
namespace WordAudit.Pairs.Build
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

variable {w:Books P}
def linkAt (e:Expr) (t:Nat):Expr:=.load .gram (lit 2) e (lit t)
def back (e:Expr):Expr:=.add e (.reg .scale)
def pickLive (e:Expr) (B:Bool):Expr:=
  back (.test (.load .gram (lit 7) e (linkAt e 0)) (linkAt e (if B then 0 else 1))
    (linkAt e (if B then 1 else 0)))

theorem Gets.down (c:Const ρ) (u:Gets h ρ e ((i+1:Nat):Int)):Gets h ρ (back e) i:=by
  intro a f
  obtain ⟨_,q,r⟩:=u _ f
  have fit:=q.fits
  have sm:Small b (i+1):=fit
  have z:=(Reads.raw q r).added (.reg c.neg) (by
    rw [show ((i+1:Nat):Int)+ -1=i by omega];exact nat_fits (sm.down (by omega)))
  rw [show ((i+1:Nat):Int)+ -1=i by omega] at z
  exact z

theorem Gets.lift (u:Gets h ρ e i) (v:Gets h ρ e₁ j) (sm:Small b (i+j)):
    Gets h ρ (.add e e₁) (i+j:Nat):=by
  intro a f
  rw [Int.natCast_add]
  exact (u _ f).added (v _ f) (by rw [←Int.natCast_add];exact nat_fits sm)

theorem Gets.link (c:Const ρ) (v:Tabs h N w) (r:Gets h ρ e j) (m:j∈w.cs) (B:Bool):
    Gets h ρ (pickLive e B) (if B then w.stalk j else w.tip j : Nat):=by
  have first:Gets h ρ (linkAt e 0) (Ingest.dir (w.link j).1):=by
    intro a f
    obtain ⟨_,z,le⟩:=r _ f
    rw [←v.all.first _ m,←f.block 2 (c.space.down (by decide)) j (v.sm m) (.inl (by decide))]
    exact ⟨_,.load (c.literal 2 (by decide)) z zero_read,by
      change 5+_+1+1≤5+load e+1+1;omega⟩
  have last:Gets h ρ (linkAt e 1) (Ingest.dir (w.link j).2):=by
    intro a f
    obtain ⟨_,z,le⟩:=r _ f
    rw [←v.all.last _ m,←f.block 2 (c.space.down (by decide)) j (v.sm m) (.inl (by decide))]
    exact ⟨_,.load (c.literal 2 (by decide)) z (c.literal 1 (by decide)),by
      change 5+_+3+1≤5+load e+3+1;omega⟩
  have flag:Gets h ρ (.load .gram (lit 7) e (linkAt e 0)) (bit (w.sets j (w.link j).1)):=by
    intro a f
    obtain ⟨_,z,le⟩:=r _ f
    obtain ⟨_,b,lt⟩:=first _ f
    rw [←v.all.bits _ m _ (v.sides _ m).1,←f.block 7 (c.space.down (by decide)) j (v.sm m) (.inl (by decide))]
    exact ⟨_,.load (c.literal 7 (by decide)) z b,by
      change 15+_+_+1≤15+load e+load (linkAt e 0)+1;omega⟩
  unfold pickLive
  apply Gets.down c
  intro a f
  have no:=flag _ f
  cases B <;> cases on:w.sets j (w.link j).1 <;>
    simp only [Books.stalk,Books.tip,on,ite_true,Bool.false_eq_true,ite_false] at no ⊢
  · exact no.yes (last _ f)
  · exact no.no (by decide) (first _ f)
  · exact no.yes (first _ f)
  exact no.no (by decide) (last _ f)

#print axioms Gets.link
end WordAudit.Pairs.Build
