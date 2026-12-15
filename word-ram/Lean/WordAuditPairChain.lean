import WordAuditPairRedirect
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

namespace Entry
open WordOrbit.Parent BoardCalendar BoardWalk Trail
open Relay (parent Table)
variable {q₀ : Tiles} {v e : Nat} {Gph : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}
  {l : Log F P} {A : Desk F P} {c : Cutout}


variable {s : Log F P} {B : RebuildLive.State F (ParityPrice.Lex P)} {mk : k∈B.w.keys}
  {δ : ParityPrice.Lex P} {g₀ : Nat} {cells : Nat→Roster}
open RebuildMove (bud)


open Flat.Freeze (passage setReg)
open Probe (Lines)
variable {pc:Nat} {T₀:File b}

variable {t' d':Nat} {oldBook:Book P}
local notation "Z" => (Log.shade (s.openArm B k mk δ q₀ pool r p xs) cells)


theorem together (n:Trail.Narrow h q₀ d) (a:Const ρ) (fr:Frame h out 8 4):
    Trail.Narrow out q₀ d:=by
  refine ⟨?_,?_,?_⟩
  · intro i mi nt
    exact (fr.gr 8 (a.space.down (by decide)) 0 small_zero (by decide) _).trans (n.active _ mi nt)
  · intro i mi nt
    exact (fr.gr 8 (a.space.down (by decide)) 9 (a.space.down (by decide)) (by decide) _).trans
      (n.pairs _ mi nt)
  intro i mi nt ng
  exact (fr.gr 8 (a.space.down (by decide)) 10 (a.space.down (by decide)) (by decide) _).trans
    (n.mate _ mi nt ng)

theorem chain_run (a:Primed file.env N (bud B.w k) e r p)
    (L:Lines b pc applyPair prog) (m:tracks file.main 0 N f)
    (live:Relay.Live file.main N s.desk.s) (old:Wired file.main s.desk.s)
    (covered:∀i,s.desk.s.g.role i=.plus→Seen f N (s.desk.s.g.block i+1))
    (c:Station.Cascade s B k g₀ r mk sc δ q₀ pool e p xs cells Gph t' d' oldBook)
    (physical:Trail.Narrow file.main q₀ s.offset) (bound:bud B.w k<N) (len:q₀.units.length≤N):
    ∃Y,passage codec I σ prog pc 0 5 file Y (891*N+105) ∧
      Delta file.main Y.main ∧ Y.aux=file.aux ∧ Const Y.env ∧
      Relay.Live Y.main N (Z).desk.s ∧ Wired Y.main (Z).desk.s:=by
  obtain ⟨Y,run,f,eq,ready,table,prev⟩:=advancePrev (codec:=codec) (σ:=σ) (I:=I) a L m live covered
  have room:=spaceOf (cells:=cells) c.thread c.paid c.layout physical live.room
  have sm:Small b (pc+5):=L.cap
  have pos:(go σ (pc+4)).pc.val=pc+4:=idx_eq (sm.down (by omega))
  have step:Native.fetch prog (go σ (pc+4))=.execute false path:=by
    rw [Native.fetch,pos,L.line 4 (show 4<5 by decide)];rfl
  have wired:Wired Y.main s.desk.s:=by
    intro i mi
    exact (f.gr 8 (a.space.down (by decide)) 19 (a.space.down (by decide)) (by decide) _).trans (old _ mi)
  obtain ⟨h,op,fr,res,v⟩:=narrow (cells:=cells) (codec:=codec) (I:=I) c.thread c.paid c.layout
    c.seq ready (together physical a.toConst f) table wired prev bound len room step
  rw [Ordinary.next,pos,Nat.add_assoc pc 4 1] at op
  have shift:Delta file.main Y.main:=
    ⟨fun _ sx _ sy ne=>f.gr _ sx _ sy (by omega),f.other⟩
  rw [show 891*N+105=14+149*N+(742*N+91) by omega]
  exact ⟨{Y with main:=h},run.append op,shift.trans fr,eq,ready.toConst,res,v⟩

#print axioms chain_run
end Entry
end Tint
end WordRAM.Native.Low32.Chrono
