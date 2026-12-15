import WordGaugeDeckServe
import WordGaugeDeckImage
import WordFieldRange
import WordFieldDonorArchiveActual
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

open Reopen.Gauge.Device
open WordRAM.FieldCPU.DonorScan (RawReady Labels)
variable {g₁:Tray F} {ks:List Nat} {X:Ctrl F P}

open WordRAM.FieldCPU (Start state)
open ParityRectRun (jump)
open WordRAM.FieldCPU.DonorScan (archiveFront stateIndex activeQuery liveOpposite)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more reached)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live Returned)
open PortChart (tape)
open RollKernel (Recipe)
variable {S:FiveStore.Store F} {Y:Ctrl F P} {l halt:Nat}

structure Stowed (T:TensorBlocks.Table) (X:Ctrl F P) (c:Cursor sc u) (p M:Nat):Prop where
  low:directory T u.n+physical u.n*9≤p
  high:finish c p≤M
  top:M+physical u.n≤X.index (header T+1)
  words:∀i<totalT c,
    X.index (p+4*i)=logical c i ∧ X.index (p+4*i+1)=M+logical c i ∧
    X.index (p+4*i+2)=dense c i ∧ X.index (p+4*i+3)=0

theorem Stowed.tapeAt (s:Stowed T X c p M) (e:X.index 27=M):OnTape X c p:=by
  unfold OnTape;rw [e];exact s.words

theorem Stowed.held (s:Stowed T X c p M)
    (keep:∀i,p≤i→i<finish c p→Y.index i=X.index i)
    (top:X.index (header T+1)≤Y.index (header T+1)): Stowed T Y c p M:=by
  refine ⟨s.low,s.high,Nat.le_trans s.top top,?_⟩
  intro i mi
  rw [keep _ (by omega) (by unfold finish;omega),keep _ (by omega) (by unfold finish;omega),
    keep _ (by omega) (by unfold finish;omega),keep _ (by omega) (by unfold finish;omega)]
  exact s.words i mi

theorem Stowed.returned (s:Stowed T X c p M) (v:Returned T u S X Y) :Stowed T Y c p M:=by
  apply s.held _ v.frame.base
  intro i lo hi
  exact v.frame.free _ (Nat.le_trans s.low lo)
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi s.high) (Nat.le_trans (Nat.le_add_right ..) s.top))

def reload (X:Ctrl F P) (τ:Ordinary.State b f₀):Ctrl F P:=
  {X with index:=fun i=>if i<2^b then read τ i else X.index i}

theorem reload_eq (X:Ctrl F P) (τ:Ordinary.State b f₀) (si:Small b i):
    (reload X τ).index i=read τ i:=ite_eq_left si

theorem reloadSame (_s:Boot file.env c p M) (pre:Start prog u (jump X n) t) (fit:Small b t)
    (ch:Changes (lower b codec X) τ M (physical u.n))
    (hi:i<24∨36<i) (off:i<M∨M+physical u.n≤i):
    (reload X τ).index i=X.index i:=by
  by_cases si:Small b i
  · rw [reload_eq X τ si,ch.1 _ si hi off]
    exact stateIndex codec si (fit.down (pre.moves.2 i))
  exact ite_eq_right si

theorem reloadHeld (s:Stowed T X c p M) (a:Boot file.env c p M)
    (pre:Start prog u (jump X n) t) (fit:Small b t)
    (ch:Changes (lower b codec X) τ M (physical u.n))
    (v:Live T u S X):
    Live T u S (reload X τ) ∧ Stowed T (reload X τ) c p M:=by
  have h:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have l:header T+1<p:=by have :=s.low;unfold directory at *;omega
  have lim:p≤M:=by have :=s.high;unfold finish at *;omega
  have same:=fun i=>reloadSame (i:=i) a pre fit ch
  constructor
  · apply WordRAM.FieldCPU.Arena.preserve (Y:=tape (reload X τ)) v _ rfl
    intro i pin
    have lo:=s.low
    have top:=s.top
    change i<7 ∨ i=9 ∨ (header T≤i ∧ i<directory T u.n+physical u.n*9) ∨ X.index (header T+1)≤i at pin
    exact same i (by omega) (by omega)
  apply s.held
  · intro i lo hi
    exact same i (by omega) (by have:=s.high;omega)
  exact Nat.le_of_eq (same _ (by omega) (by omega)).symm

theorem reloadRun (pre:Start prog u (jump X n) t) (hi:d≤t)
    (r:Run codec I prog (atPC (lower b codec X) file n) (.step (atPC τ B d)) k)
    (ch:Changes (lower b codec X) τ M (physical u.n)):
    Run codec I prog (state codec file (jump X n))
      (.step (state codec B (jump (reload X τ) d))) k ∧
    Start prog u (jump (reload X τ) d) (t+k):=by
  have eq:(fun i:Ix b=>idx b ((reload X τ).index i.val))=τ.ix:=by
    funext i
    rw [reload_eq X τ i.isLt]
    change idx b (τ.ix (idx b i.val)).val=_
    rw [show idx b i.val=i from Fin.ext (idx_eq i.isLt)]
    exact Fin.ext (idx_eq (τ.ix i).isLt)
  have e:state codec B (jump (reload X τ) d)=atPC τ B d:=by
    change Machine.mk ⟨idx b d,fun i=>idx b ((reload X τ).index i.val),
      (lower b codec X).data,(lower b codec X).out⟩ B=_
    rw [eq,←ch.2.1,←ch.2.2];rfl
  have low:WordRAM.FieldCPU.Arena.Low (atPC (lower b codec X) file n).cpu t:=
    fun i=>Nat.le_trans (Nat.mod_le ..) (pre.moves.2 i.val)
  have limit:WordRAM.FieldCPU.Arena.Low τ (t+k):=WordRAM.FieldCPU.Arena.bound low pre.prog r
  rw [e]
  refine ⟨r,⟨⟨Nat.le_trans hi (by omega),?_⟩,Nat.le_trans pre.prog (by omega),
    Nat.le_trans pre.rows (by omega),Nat.le_trans pre.pairs (by omega),Nat.le_trans pre.columns (by omega)⟩⟩
  intro i
  change (reload X τ).index i≤t+k
  by_cases si:Small b i
  · rw [reload_eq X τ si];exact limit (idx b i)
  change (if i<2^b then _ else _)≤_
  rw [ite_eq_right (show ¬i<2^b from si)]
  exact Nat.le_trans (pre.moves.2 i) (by omega)

#print axioms reloadHeld
#print axioms reloadRun
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
