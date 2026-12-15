import WordGaugeStationRun
import WordGaugeDepthRun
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
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Archive
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Packed (previous high back)
open WordOrbit.Address (axes)
open PortBill (physical)
open Ingest (Grid Same addr Config)
open Flat (baseBook fromAxis fromCut)
variable {c : Cursor sc u} {B H : File b} {L₀ : Nat→Nat→Int} {K R₀ w₀ : Nat}





def startAt (c : Cursor sc u) (j i : Nat) : Int :=
  bit (decide (previous (contactAt c).x.harvest u i ∈ (contactAt c).x.routes (fromCut c j)))
def refE := Expr.load .gram (lit 15) (addr .outer 5) (addr .inner 0)
def stageCmd := Ingest.plane 16 1 .tj .terms refE
def size (c : Cursor sc u) := span u+2*(baseBook c).cs.length

structure InputMap (h : Mem b) (c : Cursor sc u) : Prop where
  prev : Ingest.previousAt (contactAt c).x.harvest u h (size c)
  labels : ∀j<(baseBook c).cs.length,get h .gram 5 (j+1) 5=fromCut c j
  known : Record.Data h (physical u.n) (contactAt c).x

theorem copy (cfg : Config ρ (span u) (baseBook c).cs.length (size c))
    (map : InputMap h c) (legal : u.Legal) (re : Reach T sc u (contactAt c).x) :
    ∃ y,Exec h ρ stageCmd y (Ingest.cost 16 1 (baseBook c).cs.length (size c) 74) ∧
      Same h y 16 1 (size c) ∧ Grid y 16 1 (baseBook c).cs.length (size c) (startAt c) := by
  apply Ingest.load cfg.toConst (by decide) (by decide) cfg.cuts cfg.count (by decide)
    (cfg.room.down (by omega))
  intro j mj i mi g keep
  let σ := bind (bind ρ .outer j) .inner i
  have sc : Const σ := ⟨cfg.one,cfg.neg,cfg.space⟩
  have sj : atReg σ .outer j := decode (nat_fits (cfg.cuts.small.down (Nat.le_of_lt mj)))
  have si : atReg σ .inner i := decode (nat_fits (cfg.count.small.down (Nat.le_of_lt mi)))
  have a := Ingest.addrAt (h:=g) sc _ sj (cfg.room.down (by have := cfg.full;omega)) 5 (by decide)
  have d := Ingest.addrAt (h:=g) sc _ si (cfg.room.down (by omega)) 0 (by decide)
  rw [keep.gr 5 (cfg.space.down (by decide)) _ _ (cfg.space.down (by decide)) (.inl (by decide)),map.labels j mj] at a
  rw [keep.gr 5 (cfg.space.down (by decide)) _ _ small_zero (.inl (by decide)),map.prev i mi] at d
  have sl : Small b (dir (previous (contactAt c).x.harvest u i)) := by
    let z := h .gram (idx b 5) (idx b (i+1)) (idx b 0)
    exact (show atReg (fun _=>z) .labels _ from map.prev i mi).small
  have val := Eval.load (a:=.gram) (sc.literal (h:=g) (15:Nat) (by decide)) a d
  have rst:= (WordRelative.Source.cycle c).1.restart
  have mk : fromCut c j∈(contactAt c).x.book.cs:=back rst mj
  have mx:= WordOrbit.Packed.priorAxis rst mi
  have live:previous (contactAt c).x.harvest u i∈axes (contactAt c).x:=mx
  have oldRoute : get h .gram 15 (fromCut c j) (dir (previous (contactAt c).x.harvest u i))=startAt c j i:=
    map.known _ mk _ ((high legal re).2 _ live)
  rw [keep.gr 15 (cfg.space.down (by decide)) _ _ sl (.inl (by decide)),oldRoute] at val
  refine ⟨val,?_⟩
  unfold startAt bit;split
  · exact cfg.one.fit
  exact fits_zero

theorem aliasAt (c : Cursor sc u) (j i : Nat) :
    i∈(after c).routes j ↔ fromAxis c i∈nextRoutes (contactAt c).x.harvest (contactAt c).x.routes (fromCut c j) := by
  let a:=Compact.axis (span u) (baseBook c)
  let ys:=nextRoutes (contactAt c).x.harvest (contactAt c).x.routes (fromCut c j)
  change i∈ys.map a.put ↔ a.get i∈ys
  have z:=a.mem (i:=a.get i) (L:=ys)
  rw [a.encode] at z
  exact z

theorem oldExact (c : Cursor sc u) (mk : fromCut c j∈(contactAt c).x.harvest.board.old)
    (on : (after c).book.sets j i=true) :
    startAt c j i=bit (decide (i∈(after c).routes j)) := by
  let r:=(WordRelative.Source.cycle c).1.restart
  have mem: (reserve (contactAt c).x.harvest.board).sets (fromCut c j) (fromAxis c i)=true:=on
  have live:=oldSiteContact r.contact mk mem
  have eq : previous (contactAt c).x.harvest u i=fromAxis c i:=(contactAt c).x.harvest.ledger.present (a:=(contactAt c).x.harvest.front.desk) live
  simp only [startAt,aliasAt c,oldRoutesContact r.contact (contactAt c).x.routes mk,eq]

#print axioms oldExact
#print axioms copy
end Archive

end Tint
end WordRAM.Native.Low32.Chrono
