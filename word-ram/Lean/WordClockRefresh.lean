
import WordClockPaint
import WordClockCursor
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



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}


open Native.Probe (set set_ok set_index setpc nextpc)
open WordAudit.Clock.Merge (value inside ptr)
variable {I:InputROM b f} {dest source r s₀ h₀ col:Nat}


theorem refresh (L:Lines b pc (live start) prog) (pos:σ.pc.val=pc)
    (lp:27≤p) (lq:p+4≤q) (ld:q+3≤dest)
    (sd:Small b (dest+1)) (low:Small b start)
    (three:index σ 3=p+1) (r17:index σ 17=q+1) (r18:index σ 18=q+2)
    (r7:index σ 7=dest) :
    ∃τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 6 ∧ τ.pc.val=start ∧
      Change σ τ p q ∧ index τ p=index σ p ∧
      index τ (q+1)=index σ dest ∧ index τ (q+2)=index σ 6 ∧
      index τ (p+2)=index σ (dest+1) := by
  have small:Small b (pc+6):=L.cap
  let a:=Probe.set σ (q+1) (index σ dest)
  let z:=Probe.set a (q+2) (index σ 6)
  let c:=Probe.set z 7 (dest+1)
  let d:=Probe.set c 3 (p+2)
  let e:=Probe.set d (p+2) (index σ (dest+1))
  have p₁:a.pc.val=pc+1:=setpc pos (small.down (by omega))
  have p₂:z.pc.val=pc+2:=setpc p₁ (small.down (by omega))
  have p₃:c.pc.val=pc+3:=setpc p₂ (small.down (by omega))
  have p₄:d.pc.val=pc+4:=setpc p₃ (small.down (by omega))
  have p₅:e.pc.val=pc+5:=setpc p₄ (small.down (by omega))
  have ea (i) (h:Small b i) (ne:i≠q+1):index a i=index σ i:=
    set_index h (sd.down (by omega)) ne
  have ez (i) (h:Small b i) (ne:i≠q+2):index z i=index a i:=
    set_index h (sd.down (by omega)) ne
  have ec (i) (h:Small b i) (ne:i≠7):index c i=index z i:=
    set_index h (sd.down (by omega)) ne
  have ed (i) (h:Small b i) (ne:i≠3):index d i=index c i:=
    set_index h (sd.down (by omega)) ne
  have ee (i) (h:Small b i) (ne:i≠p+2):index e i=index d i:=
    set_index h (sd.down (by omega)) ne
  have a18:index a 18=q+2:=(ea _ (sd.down (by omega)) (by omega)).trans r18
  have a6:index a 6=index σ 6:=ea _ (sd.down (by omega)) (by omega)
  have z7:index z 7=dest:=by rw [ez _ (sd.down (by omega)) (by omega),ea _ (sd.down (by omega)) (by omega),r7]
  have c3:index c 3=p+1:=by
    rw [ec _ (sd.down (by omega)) (by decide),ez _ (sd.down (by omega)) (by omega),
      ea _ (sd.down (by omega)) (by omega),three]
  have d3:index d 3=p+2:=set_ok (sd.down (by omega))
  have d7:index d 7=dest+1:=(ed _ (sd.down (by omega)) (by decide)).trans (set_ok sd)
  have after:index d (dest+1)=index σ (dest+1):=by
    rw [ed _ sd (by omega),ec _ sd (by omega),ez _ sd (by omega),ea _ sd (by omega)]
  have load:dispatch C I.data d (.mov (.ptr 3) (.ptr 7))=.step e:=by
    rw [copyAt (I:=I) d d3 d7,after]
  have inc7:dispatch C I.data z (.inc (.reg 7) (.reg 7))=.step c:=by
    change Next.step (Probe.set z 7 (index z 7+1))=_
    rw [z7]
  have inc3:dispatch C I.data c (.inc (.reg 3) (.reg 3))=.step d:=by
    change Next.step (Probe.set c 3 (index c 3+1))=_
    rw [c3]
  have run:Run C I prog ⟨σ,H⟩ (.step ⟨go e start,H⟩) 6:=
    .more (L.issue (i:=0) (show 0<6 by decide) pos rfl (copyAt (I:=I) σ r17 r7))
    (.more (L.issue (i:=1) (show 1<6 by decide) p₁ rfl (saveAt (I:=I) a a18 a6))
    (.more (L.issue (i:=2) (show 2<6 by decide) p₂ rfl inc7)
    (.more (L.issue (i:=3) (show 3<6 by decide) p₃ rfl inc3)
    (.more (L.issue (i:=4) (show 4<6 by decide) p₄ rfl load)
      (.one (L.issue (i:=5) (op:=.jump start) (show 5<6 by decide) p₅ rfl rfl))))))
  have stable (i) (h:Small b i) (f:i≠3) (j:i≠7) (l:i≠p+2) (m:i≠q+1)
      (n:i≠q+2):index e i=index σ i:=by rw [ee _ h l,ed _ h f,ec _ h j,ez _ h n,ea _ h m]
  refine ⟨_,run,idx_eq low,⟨fun i h f j _=>stable i h f j,rfl,rfl⟩,
    stable p (sd.down (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega),
    ?_,?_,set_ok (inside σ _)⟩
  · change index e (q+1)=_
    have h:Small b (q+1):=sd.down (by omega)
    rw [ee _ h (by omega),ed _ h (by omega),ec _ h (by omega),ez _ h (by omega)]
    exact set_ok (inside σ _)
  change index e (q+2)=_
  have h:Small b (q+2):=sd.down (by omega)
  rw [ee _ h (by omega),ed _ h (by omega),ec _ h (by omega)]
  exact set_ok (inside σ _)

#print axioms refresh
end Reseat
end Repair
end WordRAM.FieldCPU
