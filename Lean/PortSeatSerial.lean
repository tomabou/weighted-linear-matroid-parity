import PortSeatFlux
/-! One bounded physical pass executes the entire recorded stream of old and new cuts. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def serial := loop (.le 24 22) bindCard

theorem serialRun (sc : Scalars P) (u : Input F P)
    (p : Pegs x (physical n) B J E A T U I V O)
    (lo : 49≤L) (rank : R+281*physical n≤L) (first : L≤O)
    (fit : O+physical n*js.length≤U) (mid : U+physical n≤I)
    (top : I+physical n≤V) (endVis : V+physical n≤T)
    (cards : T+2*physical n≤B) (size : B+7*js.length=E) (high : E≤A)
    (b : Bundle x (physical n) L I U T J E w routes B A js)
    (on : ∀i<physical n,x.index (V+i)=(vis i).toNat)
    (a : Script w routes vis js) :
    ∃y,Runs sc u serial x y (js.length*(physical n*31+41)+1) ∧
      Flux x y (physical n) O U V B js.length ∧ Faces n R y w routes B (js.map Prod.fst) := by
  induction js generalizing x B A O vis with
  | nil =>
    have h : test x (.le 24 22):=by rw [test,p.card,p.endCard];rw [List.length_nil] at size;omega
    exact ⟨x,(Runs.stop sc u h bindCard).mono (by omega),
      ⟨fun _ _ _ _ _ _=>rfl,fun i m=>False.elim (by rw [List.length_nil] at m;omega),rfl,rfl,rfl⟩,trivial⟩
  | cons k js ih =>
    obtain ⟨k,m⟩:=k
    rw [List.length_cons,Nat.mul_succ] at fit
    rw [List.length_cons] at size
    have go : ¬test x (.le 24 22):=by rw [test,p.endCard,p.card];omega
    have pos : 49≤O:=by omega
    have g : Bounds (physical n) O U I V T B E A:=
      ⟨pos,by omega,mid,top,endVis,cards,by omega,high⟩
    obtain ⟨v,q,c,d,f,e⟩:=sheetRun sc u p g (b.1.raise first) on a.1
    have last : B+7+7*js.length=E:=by omega
    have h₁ : E≤advanceLog B J A:=by unfold advanceLog;split <;>omega
    have h₂ : T+2*physical n≤B+7:=by omega
    have tail:=b.2.move (y:=v) h₂ last h₁
      (fun _ l r=>c.keep _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun _ l r=>c.keep _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun _ l r=>c.keep _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun _ l=>c.keep _ (by omega) (by omega) (by omega) (by omega) (by omega))
    obtain ⟨y,r,h,f₁⟩:=ih d (by omega) (by omega) h₂ last h₁ tail f a.2
    refine ⟨y,(Runs.again go q r).mono ?_,Flux.next c h pos (by omega) (by omega) (by omega),
      b.1.face c h pos (by omega) (by omega) (by omega) last (by omega) e,f₁⟩
    rw [List.length_cons,Nat.succ_mul];omega
#print axioms serialRun

end PortSeat
