import WordGaugeLayoutProgram
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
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
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
namespace Layout
open WordRAM.FieldCPU.ContactSeed

open WordRAM.FieldCPU.DonorScan.Deck (Sample Cells Kept paintList printed)
open PortGauge.Reroll (control controlEq controlFloor)
open PortGauge.Trim (Region Words)
variable {Z:Region}

open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open PortChart (tape)
open ParityRectRun (jump)
open PortClip (Live)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
open WordRAM.FieldCPU
open WordRAM.FieldCPU.DonorScan (stateIndex)
variable {X Y:Ctrl F P} {S:FiveStore.Store F} {front back:List Code}


def setup:List Ink:=[(24,cards),(25,.reg .tj),(27,.zero),(29,.zero),
   (30,.add stopE (.reg .labels)),(35,maskE),(36,.reg .terms)]
def initial (z:Region) (c:Cursor sc u):List (Nat×Nat):=
  [(24,z.B),(25,totalC c),(27,0),(29,0),(30,z.R),(35,z.M),(36,physical u.n)]

structure Point (x:Nat→Nat) (T:TensorBlocks.Table) (c:Cursor sc u):Prop where
  dst:x 24=(region T u (src c)).B
  cursor:x 25=totalC c
  addr:x 27=0
  blank:x 29=0
  ptr:x 30=(region T u (src c)).R
  scratch:x 35=(region T u (src c)).M
  width:x 36=physical u.n

def issued (σ:Ordinary.State b f₀) (T:TensorBlocks.Table) (c:Cursor sc u):=
    putIx σ (initial (region T u (src c)) c)

theorem unchanged (a:Small b 66) (e:i<24∨36<i) (si:Small b i):
    read (issued σ T c) i=read σ i:=by
  refine frame si ?_
  intro y m
  simp [initial] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>exact ⟨a.down (by simp),by simp;omega⟩

def siteFee (T:TensorBlocks.Table) (c:Cursor sc u):=
   10*(550+80*totalC c+13*(region T u (src c)).S)

theorem initRun (legal:u.Legal) (next:Reach T sc u (after c))
    (p:Aim H.env T c) (f:Found H.main c) (room:Small b (region T u (src c)).S)
    (zero:H.env .hit=word b 0) (loc:Site prog b n (cmds setup n)):
    ∃j,Run codec I prog (atPC σ H n) (.step (atPC (issued σ T c) H (n+42))) j ∧
      Point (read (issued σ T c)) T c ∧ j≤siteFee T c:=by
  let z:=region T u (src c)
  have v:=values legal next p f room
  obtain ⟨_,dm,df⟩:=v.cellM
  obtain ⟨_,bd,bf⟩:=v.cellB
  have hi:control T u.n≤z.S:=by simp only [z,region];omega
  have m:z.M≤z.S:=by
    have e:=sizeRoom T legal
    unfold limit at e
    rw [gate] at hi
    change queueBase T u+physical u.n≤_
    omega
  have pB:z.B≤z.S:=by simp only [z,region];omega
  have pN:physical u.n≤z.S:=by simp only [z,region];omega
  have pR:z.R≤z.S:=by simp only [z,region];omega
  have ct:totalC c≤z.S:=by have:=CardWords.total c;simp only [z,region];omega
  have hh:Small b z.S:=room
  have l:Val H.main H.env (.reg .labels) 1 1:=⟨_,var_read p.one,by decide⟩
  obtain ⟨_,ptr,fee⟩:=(Val.add v.cellV l (hh.down pR))
  have r:=perform (C:=codec) (I:=I) (σ:=σ) (H:=H) (by simp [setup]) loc
    (.cons bd (hh.down pB) (.cons (var_read p.cuts) p.cuts.small
      (.cons (show Eval _ _ .zero (0:Nat) 1 from .zero) small_zero
      (.cons (show Eval _ _ .zero (0:Nat) 1 from .zero) small_zero
      (.cons ptr (hh.down pR) (.cons dm (hh.down m) (.cons (var_read p.dim) p.wide .nil))))))) p.neg zero
  refine ⟨_,r,?_,?_⟩
  · have s(i:Nat)(l:i≤36):Small b i:=p.space.down (by omega)
    change Point (read (putIx σ (initial z c))) T c
    constructor
    · change read (putIx σ (initial z c)) 24=z.B
      simp only [initial,putIx,write_other _ _ (s 36 (by decide)) (s 24 (by decide)) (by decide),
        write_other _ _ (s 35 (by decide)) (s 24 (by decide)) (by decide),
        write_other _ _ (s 30 (by decide)) (s 24 (by decide)) (by decide),
        write_other _ _ (s 29 (by decide)) (s 24 (by decide)) (by decide),
        write_other _ _ (s 27 (by decide)) (s 24 (by decide)) (by decide),
        write_other _ _ (s 25 (by decide)) (s 24 (by decide)) (by decide),write_read _ _ (hh.down pB)]
    · simp only [initial,putIx,write_other _ _ (s 36 (by decide)) (s 25 (by decide)) (by decide),
        write_other _ _ (s 35 (by decide)) (s 25 (by decide)) (by decide),
        write_other _ _ (s 30 (by decide)) (s 25 (by decide)) (by decide),
        write_other _ _ (s 29 (by decide)) (s 25 (by decide)) (by decide),
        write_other _ _ (s 27 (by decide)) (s 25 (by decide)) (by decide),write_read _ _ p.cuts.small]
    · simp only [initial,putIx,write_other _ _ (s 36 (by decide)) (s 27 (by decide)) (by decide),
        write_other _ _ (s 35 (by decide)) (s 27 (by decide)) (by decide),
        write_other _ _ (s 30 (by decide)) (s 27 (by decide)) (by decide),
        write_other _ _ (s 29 (by decide)) (s 27 (by decide)) (by decide),write_read _ _ small_zero]
    · simp only [initial,putIx,write_other _ _ (s 36 (by decide)) (s 29 (by decide)) (by decide),
        write_other _ _ (s 35 (by decide)) (s 29 (by decide)) (by decide),
        write_other _ _ (s 30 (by decide)) (s 29 (by decide)) (by decide),write_read _ _ small_zero]
    · change read (putIx σ (initial z c)) 30=z.R
      simp only [initial,putIx,write_other _ _ (s 36 (by decide)) (s 30 (by decide)) (by decide),
        write_other _ _ (s 35 (by decide)) (s 30 (by decide)) (by decide),write_read _ _ (hh.down pR)]
    · change read (putIx σ (initial z c)) 35=z.M
      simp only [initial,putIx,write_other _ _ (s 36 (by decide)) (s 35 (by decide)) (by decide),write_read _ _ (hh.down m)]
    · simp only [initial,putIx,write_read _ _ p.wide]
  unfold siteFee
  unfold z at *
  have e:(region T u (src c)).V+1=(region T u (src c)).R:=rfl
  omega

#print axioms initRun
end Layout

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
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
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
namespace Layout
open WordRAM.FieldCPU.ContactSeed

open WordRAM.FieldCPU.DonorScan.Deck (Sample Cells Kept paintList printed)
open PortGauge.Reroll (control controlEq controlFloor)
open PortGauge.Trim (Region Words)
variable {Z:Region}

open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open PortChart (tape)
open ParityRectRun (jump)
open PortClip (Live)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
open WordRAM.FieldCPU
open WordRAM.FieldCPU.DonorScan (stateIndex)
variable {X Y:Ctrl F P} {S:FiveStore.Store F} {front back:List Code}

def pump (T:TensorBlocks.Table) (n:Nat):List Code:=
    [.compute false .seen (.reg .old),.compute false .outer (.reg .hit)]++
    (warm T++(cmds setup (n+4)++cool))
theorem pumpLength (T:TensorBlocks.Table) (n:Nat):(pump T n).length=49:=rfl

theorem pumpAt (legal:u.Legal) (next:Reach T sc u (after c))
    (w:Charged c H H L₀ R₀ w₀ K) (p:Plan H.env c) (dim:atReg H.env .terms (physical u.n))
    (f:Found H.main c) (room:Small b (region T u (src c)).S) (cap:Small b (limit T u))
    (loc:Site prog b n (pump T n)):
    ∃Y j,Run codec I prog (atPC σ H n) (.step (atPC (issued σ T c) Y (n+49))) j ∧
      Charged c Y Y L₀ R₀ w₀ K ∧ Y.main=H.main ∧ Y.aux=H.aux ∧ Plan Y.env c ∧
      atReg Y.env .terms (physical u.n) ∧ Point (read (issued σ T c)) T c ∧ j≤19+siteFee T c:=by
  let A:=save H .seen (H.env .old).val
  let B:=save A .outer (H.env .hit).val
  have first₀:=compute (C:=codec) (I:=I) (σ:=σ) (H:=H) (dst:=.seen)
    (loc.cap.down (show n≤n+49 by omega)) (loc.line 0 (show 0<49 by decide))
      (var_read (show atReg H.env .old (H.env .old).val from rfl)) (H.env .old).property
  have next₀:=compute (C:=codec) (I:=I) (σ:=σ) (H:=A) (dst:=.outer)
    (loc.cap.down (show n+1≤n+49 by omega)) (loc.line 1 (show 1<49 by decide))
      (var_read (show atReg A.env .hit (H.env .hit).val from rfl)) (H.env .hit).property
  have saved:Saved H.env B.env c:=by
    refine ⟨⟨⟨p.one,p.neg,p.space⟩,p.size,p.cuts,p.wide⟩,dim,show atReg B.env .seen (H.env .old).val from ownEnv H .seen (H.env .old).property,
      ownEnv A .outer (H.env .hit).property,?_⟩
    rintro r (rfl|rfl|rfl) <;>rfl
  obtain ⟨D,run,v,a,clear,main,aux⟩:=warming (codec:=codec) (I:=I) (σ:=σ) saved legal cap
    (show Site prog b (n+2) (warm T) from loc.right.left)
  have eq:D.main=H.main:=main
  obtain ⟨j,mid,point,price⟩:=initRun (codec:=codec) (I:=I) (σ:=σ) legal next a (by rw [eq];exact f)
    room clear loc.right.right.left
  obtain ⟨Y,last₀,ok,m,plan,terms⟩:=coolingPlan (codec:=codec) (I:=I) (σ:=issued σ T c)
    v w.reg.blk w.reg.fixed (by rw [eq];exact ⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩) aux loc.right.right.right
  exact ⟨_,_,.more first₀ (.more next₀ (run.append (mid.append last₀))),ok.full w,m.trans eq,ok.aux,
    plan,terms,point,by omega⟩

def landed (T:TensorBlocks.Table) (front:List Code):=
   deposit T front++pump T (front.length+204)
theorem landedLen (T:TensorBlocks.Table) (front:List Code):(landed T front).length=front.length+253:=by
  simp only [landed,deposit,List.length_append,pumpLength,feedLength,Nat.add_assoc]

theorem engage (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (next:Reach T sc u (after c)) (w:Charged c B B L₀ R₀ w₀ K)
    (f:Found B.main c) (room:Small b (region T u (src c)).S)
    (cap:Small b (limit T u)) (loc:Small b (front.length+253))
    (phys:read σ (header T)=physical u.n)
    (cell:read σ (register T u)=nodes u):
    let q:=landed T front++back
    ∃τ Y j,Run codec I q (atPC σ B front.length)
      (.step (atPC (issued τ T c) Y (front.length+253))) j ∧
      Written (Recover.patch σ T false u) τ T c ∧
      Charged c Y Y L₀ R₀ w₀ K ∧ Y.main=B.main ∧ Y.aux=B.aux ∧
      Plan Y.env c ∧ atReg Y.env .terms (physical u.n) ∧ Point (read (issued τ T c)) T c ∧
      (∀i,Small b i→i≠16→ read (Recover.patch σ T false u) i=read σ i) ∧
      j≤totalBill T c+(19+siteFee T c):=by
  intro q
  let cmd:=pump T (front.length+204)
  obtain ⟨τ,A,j,run,v,a,m,u₀,plan,terms,off,price⟩:=armed (codec:=codec) (I:=I)
      (front:=front) (back:=cmd++back) legal re next w f room cap
      (loc.down (by omega)) phys cell
  have eq:q=deposit T front++(cmd++back):=List.append_assoc _ _ _
  rw [←eq] at run
  have place:Site q b (front.length+204) cmd:=by
    have len:(deposit T front).length=front.length+204:=by rw [deposit,List.length_append,feedLength]
    refine ⟨loc,fun i hi=>?_⟩
    rw [←len]
    exact WordBootCell.embedded (deposit T front) cmd back _ hi
  obtain ⟨Y,t,r,ac,my,ay,l,d,point,fee⟩:=pumpAt (codec:=codec) (I:=I) (σ:=τ) legal next a plan terms
    (by rw [m];exact f) room cap place
  exact ⟨_,_,_,run.append r,v,ac,my.trans m,ay.trans u₀,l,d,point,off,Nat.add_le_add price fee⟩
#print axioms engage
end Layout

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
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
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
namespace Layout
open WordRAM.FieldCPU.ContactSeed

open WordRAM.FieldCPU.DonorScan.Deck (Sample Cells Kept paintList printed)
open PortGauge.Reroll (control controlEq controlFloor)
open PortGauge.Trim (Region Words)
variable {Z:Region}

open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open PortChart (tape)
open ParityRectRun (jump)
open PortClip (Live)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
open WordRAM.FieldCPU
open WordRAM.FieldCPU.DonorScan (stateIndex)
variable {X Y:Ctrl F P} {S:FiveStore.Store F} {front back:List Code}

def immune (T:TensorBlocks.Table) (c:Cursor sc u) (i:Nat) :=
  (i<24∨36<i) ∧ (i<control T u.n∨control T u.n+16≤i) ∧
   (i<(region T u (src c)).E∨(region T u (src c)).V≤i)
theorem safe (legal:u.Legal) (p:Pocket T c X H name L₀ R₀ w₀ K)
    (ch:Charged c B B L₀ R₀ w₀ K) (main:B.main=H.main)
    (off:∀i,immune T c i→i≠16→Y.index i=X.index i):
    Pocket T c Y B name L₀ R₀ w₀ K:=by
  have wide:=large legal
  have hh:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have lo:header T≤directory T u.n:=by unfold directory;omega
  have e:directory T u.n+105*physical u.n≤(region T u (src c)).E:=by simp only [region,gate];omega
  have same (i:Nat) (l:directory T u.n≤i) (r:i≤directory T u.n+12*physical u.n):Y.index i=X.index i:=
    off _ (by unfold immune;rw [gate];omega) (by omega)
  have dim:=sizeRoom T legal
  have low:directory T u.n≤queueBase T u:=by rw [ptrEq];unfold StencilPivotCursor.key;omega
  unfold limit at dim
  refine ⟨ch,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  · rw [main];exact p.hints
  · rw [main];exact p.route
  · rw [main];exact p.current
  · rw [main];exact p.panel
  · intro i mi
    exact (show Y.index _≠0 ↔ _ from by
      rw [same (queueBase T u+i) (by omega) (by omega)];exact p.flags.rows i mi)
  · intro i mi
    exact (show Y.index _≠0 ↔ _ from by
      rw [same (queueBase T u+physical u.n+i) (by omega) (by omega)];exact p.flags.cols i mi)
  · exact (same _ (by unfold StencilPivotCursor.key;omega) (by unfold StencilPivotCursor.key;omega)).trans p.countAt
  · refine (off _ ?_ ?_).trans p.archive.1
    all_goals simp only [immune,Seal.slot,gate];omega
  · refine (off _ ?_ ?_).trans p.archive.2
    all_goals simp only [immune,Seal.slot,gate];omega

theorem pinnedSafe (legal:u.Legal) (next:Reach T sc u (after c)) (high:HighAt T u X)
    (s:Arena.pinned T (physical u.n) (directory T u.n) (tape X) i):
    immune T c i ∧ i≠16:=by
  have hh:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have lo:header T≤directory T u.n:=by unfold directory;omega
  have e:control T u.n+16≤(region T u (src c)).E:=by simp only [region];omega
  have v:(region T u (src c)).V≤(region T u (src c)).S:=by simp only [region];omega
  have ev:(region T u (src c)).E≤(region T u (src c)).V:=by simp only [region];omega
  have m:=Nat.le_trans (extent legal next) high
  have eq:=gate T u
  unfold Arena.pinned at s
  change _∨_∨_∨X.index (header T+1)≤i at s
  unfold immune;omega


theorem layoutAt (v:Written σ τ T c) (room:Small b (region T u (src c)).S)
    (matchAt:∀i,Small b i→36<i→X.index i=read τ i):Loaded T c X:=by
  have lo:=controlFloor T u.n
  let z:=region T u (src c)
  have e:control T u.n+16≤z.E:=by simp only [z,region];omega
  have h:z.E≤z.S:=by simp only [z,region];omega
  have w:z.X+totalT c≤z.S:=by have:=totalLen c;simp only [z,region];omega
  have s:Small b z.S:=room
  obtain ⟨a,d⟩:=ofWords (X:=X) (p:=control T u.n) v.table (fun i lo₀ hi=>matchAt i (s.down (by omega)) (by omega))
  exact ⟨a,d,(matchAt _ (s.down h) (by omega)).trans v.sent,
    ofFilled v.raw (fun i lo₀ hi=>matchAt i (s.down (by change i<z.X+totalT c at hi;omega)) (by change z.X≤i at lo₀;have q:z.X=z.E+1:=rfl;omega))⟩

theorem charge (legal:u.Legal) (next:Reach T sc u (after c)):
    totalBill T c+(19+siteFee T c)≤2*allowance T u.n:=by
  have z:=fee legal next
  have m:19+siteFee T c≤totalBill T c:=by unfold totalBill siteFee bill;omega
  omega

theorem landing (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (next:Reach T sc u (after c)) (p:Pocket T c X B name L₀ R₀ w₀ K)
    (live:Live T u S X) (high:HighAt T u X)
    (pre:Start (landed T front++back) u (jump X front.length) n)
    (len:front.length+253≤n) (fit:Small b n):
    let L:=landed T front
    ∃Y A j,Run codec I (L++back) (state codec B (jump X front.length))
      (.step (state codec A (jump Y L.length))) j ∧
      j≤2*allowance T u.n ∧ Start (L++back) u (jump Y L.length) (n+j) ∧
      Live T u S Y ∧ HighAt T u Y ∧ Pocket T c Y A name L₀ R₀ w₀ K ∧
      A.main=B.main ∧ A.aux=B.aux ∧ Plan A.env c ∧ atReg A.env .terms (physical u.n) ∧
      Loaded T c Y ∧ Point Y.index T c ∧ (∀i,immune T c i→i≠16→Y.index i=X.index i) ∧
      Y.field=X.field ∧ Y.result=X.result:=by
  intro L
  let q:=L++back
  let σ:=lower b codec (jump X front.length)
  have hi:Small b (X.index (header T+1)):=fit.down (pre.moves.2 _)
  have room:=hi.down (Nat.le_trans (extent legal next) high)
  have bound:limit T u≤X.index (header T+1):=by
    have x:=sizeRoom T legal
    have y:=Nat.mul_le_mul_right (physical u.n) (large legal)
    unfold HighAt at high;omega
  have cap:=hi.down bound
  have lh:=cap.down (show header T≤limit T u by unfold limit queueBase PortChart.flags PortChart.archive;omega)
  have low:=cap.down (Nat.le_trans (Nat.le_of_lt (ptrLow T u)) (Nat.le_add_right ..))
  have same (i:Nat) (si:Small b i):read σ i=X.index i:=stateIndex codec si (fit.down (pre.moves.2 _))
  have cell:read σ (register T u)=nodes u:=by rw [same _ low,regEq];exact p.countAt
  obtain ⟨τ,A,j,run,v,a,m,u₀,plan,terms,point,off,price⟩:=engage (codec:=codec) (I:=I)
      (front:=front) (back:=back) legal re next p.charged p.panel.old room cap
      (fit.down len) ((same _ lh).trans live.live.dim) cell
  let τ':=issued τ T c
  let Z:=liftTape (tape X) τ'
  let Y:=pack X Z L.length
  have keep (i:Nat) (si:Small b i) (e:immune T c i) (ne:i≠16):read τ' i=X.index i:=
      (unchanged plan.space e.1 si).trans
        ((v.other _ si ⟨by have:=e.1;omega,e.2⟩).trans ((off _ si ne).trans (same i si)))
  have guard (i:Nat) (e:immune T c i) (ne:i≠16):Y.index i=X.index i:=by
    by_cases si:Small b i
    · exact (show Y.index i=read τ' i from ite_eq_left si).trans (keep _ si e ne)
    exact ite_eq_right si
  have sl:L.length=front.length+253:=landedLen ..
  rw [←sl] at run len
  have pre₀:Start q u (pack X (tape X) front.length) n:=pre
  have sh:Arena.Shown codec X T (physical u.n) (directory T u.n) (tape X) (go τ' L.length) (n+j):=by
    refine ⟨?_,v.data,v.out,?_⟩
    · intro i si l
      have z:=pinnedSafe legal next high l
      exact keep _ si z.1 z.2
    have lo:Arena.Low (atPC σ B front.length).cpu n:=Arena.init pre₀
    have bd:=Arena.bound lo pre.prog run
    intro i _
    exact bd (idx b i)
  have up:Start q u (pack X (tape X) L.length) (n+j):=
    ⟨⟨Nat.le_trans len (by omega),fun i=>Nat.le_trans (pre.moves.2 i) (by omega)⟩,
      Nat.le_trans pre.prog (by omega),Nat.le_trans pre.rows (by omega),Nat.le_trans pre.pairs (by omega),
      Nat.le_trans pre.columns (by omega)⟩
  obtain ⟨e,r,h⟩:=Arena.unpack sh (idx_eq (fit.down len)) up live
  have fin:state codec A (jump Y L.length)=atPC τ' A L.length:=congrArg (fun x=>Machine.mk x A) e
  have vis:=pinnedSafe legal next high (i:=header T+1) (by
    have d:header T+1<directory T u.n:=by unfold directory;omega
    exact .inr (.inr (.inl ⟨by omega,by omega⟩)))
  have hi':HighAt T u Y:=by unfold HighAt;rw [guard _ vis.1 vis.2];exact high
  refine ⟨Y,A,j,?_,Nat.le_trans price (charge legal next),r,h,hi',safe legal p a m guard,m,u₀,plan,terms,
    layoutAt v room (fun _ si gt=>(show Y.index _=read τ' _ from ite_eq_left si).trans
      (unchanged plan.space (.inr gt) si)),?_,guard,rfl,rfl⟩
  · rw [fin];exact run
  have same₀ (i:Nat) (hi:i≤36):Y.index i=read τ' i:=ite_eq_left (plan.space.down (by omega))
  exact ⟨(same₀ 24 (by decide)).trans point.dst,
    (same₀ 25 (by decide)).trans point.cursor,
    (same₀ 27 (by decide)).trans point.addr,
    (same₀ 29 (by decide)).trans point.blank,
    (same₀ 30 (by decide)).trans point.ptr,
    (same₀ 35 (by decide)).trans point.scratch,
    (same₀ 36 (by decide)).trans point.width⟩

#print axioms landing
end Layout

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
