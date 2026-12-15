import WordGaugeProjectRun
import WordGaugeDeck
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

open WordRAM.FieldCPU.DonorScan.Deck (loader transfer Site read Input Filled Pad Stable)
open WordBootAuxCPU (atPC)
open WordBootGate (save)
def newE:=Expr.add (addr .inner 6) (.reg .scale)
def oldE:=Expr.add (.load .gram (lit 8) (lit 27) (addr .inner 6)) (.reg .scale)
def program (pc:Nat):=loader oldE newE pc
def dense (c:Cursor sc u) := atAxis (Flat.axes (after c))
def logical (c:Cursor sc u) (j:Nat) := fromAxis c (dense c j)

theorem dimensions (c:Cursor sc u) : (Flat.axes (after c)).length=totalT c :=by
  have r:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have z:=(Compact.Indexed.station r.state.mounted.st r.state.even).all.length_eq
  rw [Compact.count,Compact.capacity,show (after c).book.cs.length=totalC c from List.length_map _] at z
  exact z.symm

theorem dense_lt (mj:j<totalT c) : dense c j<totalT c:=by
  rw [←dimensions] at mj ⊢
  exact WordOrbit.Packed.bound (WordOrbit.Packed.renew c)
    (WordRelative.Source.cycle c).2.2.2.2.1 (Flat.axis_mem mj)

theorem subone {z i:Nat} (v:Eval h ρ e (dir i) z) (m:atReg ρ .scale (-1)) (l:Small b i):
    Eval h ρ (.add e (.reg .scale)) i (z+1+1):=by
  have eq:(dir i:Int)+ -1=i:=by unfold dir;omega
  exact eq ▸ (Eval.add v (var_read m) (by rw [eq];exact nat_fits l))

theorem prepared (a:Plan file.env c) (live:Found file.main c) (m:mapped file.main c (totalT c))
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (room:Small b (p+physical u.n)) (bound:totalT c≤physical u.n):
    WordRAM.FieldCPU.DonorScan.Deck.Source (save file .hit 0) oldE newE p (totalT c)
      (110+13*physical u.n) (logical c) (dense c):=by
  have start (j:Nat) (mj:j<totalT c):
      let ρ:=bind (save file .hit 0).env .inner j
      Const ρ ∧ Eval file.main ρ (addr .inner 6) (dir (dense c j)) 28:=by
    intro ρ
    have cn:Const ρ:=⟨a.one,a.neg,a.space⟩
    have v:=Ingest.addrAt (h:=file.main) cn .inner (one_bound (a.size.small.down (Nat.le_of_lt mj)))
      (a.size.small.down mj) 6 (by decide)
    rw [live.roster j (by rw [dimensions];exact mj)] at v
    exact ⟨cn,v⟩
  refine ⟨a.neg,?_,?_⟩
  · intro j mj
    obtain ⟨cn,v⟩:=start j mj
    have w:=Eval.load (a:=.gram) (cn.literal 8 (by decide)) (cn.literal 27 (by decide)) v
    rw [m _ (dense_lt mj)] at w
    have sz:logical c j<physical u.n:=high legal re (dense_lt mj)
    exact ⟨103,subone w cn.neg (a.wide.down (Nat.le_of_lt sz)),by omega,room.down (by omega)⟩
  intro j mj
  obtain ⟨cn,v⟩:=start j mj
  have sz:=dense_lt mj
  exact ⟨30,subone v cn.neg (a.size.small.down (Nat.le_of_lt sz)),by omega,a.size.small.down (Nat.le_of_lt sz)⟩


theorem fits (legal:u.Legal) (re:Reach T sc u (after c)):totalT c≤physical u.n:=by
  obtain ⟨D,n,p⟩:=re
  have r:=p.valid.1
  obtain ⟨_,tr⟩:=p.valid.2.1
  have s:=(WordAudit.sizes legal).2.1
  have z:(Flat.axes (after c)).length≤6*grand u:=(r.state.bounded tr).2
  rw [dimensions] at z;omega

theorem installed (a:Plan file.env c) (live:Found file.main c) (m:mapped file.main c (totalT c))
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (next:Reach T sc u (after c))
    (loc:Site prog b n (program n))
    (base:read σ 27=p) (zero:read σ 29=0) (ptr:read σ 30=q) (len:read σ 36=totalT c)
    (low:37≤q) (fit:Small b (q+4*totalT c)) (room:Small b (p+physical u.n)):
    ∃τ Y l,Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+38))) l ∧
      Input τ p (totalT c) (q+4*totalT c) (totalT c) ∧
      Filled τ p q 0 (totalT c) (logical c) (dense c) ∧ Pad σ τ q (4*totalT c) ∧
      Stable file Y ∧ l≤5+(55+3*(110+13*physical u.n))*totalT c:=
  transfer loc (prepared a live m legal re room (fits legal next)) base zero ptr len low fit
#print axioms installed
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
