import WordGaugeLayoutOld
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

open PortGauge.Reroll (control controlEq)
def Val (h:Mem b) (ρ:Env b) (e:Expr) (v k:Nat) :=
  ∃t,Eval h ρ e v t ∧ t≤k

theorem Val.add (x:Val h ρ e₁ i k) (y:Val h ρ e₂ j t) (sp:Small b (i+j)):
    Val h ρ (.add e₁ e₂) (i+j) (k+t+1):=by
  obtain ⟨_,r,f⟩:=x;obtain ⟨_,a,g⟩:=y
  have fit:=nat_fits sp;rw [Int.natCast_add] at fit
  exact ⟨_,by rw [Int.natCast_add];exact Eval.add r a fit,by omega⟩

theorem Val.mul (x:Val h ρ e₁ i k) (y:Val h ρ e₂ j t) (sp:Small b (i*j)):
    Val h ρ (.mul e₁ e₂) (i*j) (k+t+1):=by
  obtain ⟨_,r,f⟩:=x;obtain ⟨_,a,g⟩:=y
  have fit:=nat_fits sp;rw [Int.natCast_mul] at fit
  exact ⟨_,by rw [Int.natCast_mul];exact Eval.mul r a fit,by omega⟩

theorem literal (p:Const ρ) (i:Nat) (hi:i≤33) :
    Val h ρ (lit i) i (1+2*i):=⟨_,p.literal i (by omega),by simp⟩

def triple:=Expr.add realE (.mul (.reg .scale) (.quot (.reg .terms) (.mul (lit 8) (lit 8))))
def rowsE:=Expr.add (.quot triple (lit 3)) (.reg .tj)
def ctrl:=Expr.add stemE (.mul (lit 32) (.reg .terms))
def root:=Expr.add (.add ctrl (.mul (.mul (lit 8) (lit 8)) (.reg .terms))) (lit 16)
def colsE:=Expr.add root (.mul (lit 4) rowsE)
def endE:=Expr.add root (.mul (lit 4) (.reg .ti))
def cards:=Expr.add root (.mul (lit 4) (.reg .terms))
def middle:=Expr.add cards (.mul (lit 7) oldCount)
def last:=Expr.add cards (.mul (lit 7) (.reg .tj))
def rawE:=Expr.add last (.reg .labels)
def labelE:=Expr.add rawE rowsE
def stopE:=Expr.add rawE (.reg .ti)
def maskE:=Expr.add headE (.reg .terms)
def saveE:=Expr.add (.add (.add stopE (lit 2)) (.mul (.reg .terms) (.reg .tj))) (.mul (lit 2) (.reg .terms))
def cacheE:=Expr.add saveE (.mul (lit 2) (.reg .terms))

theorem rowsAt (a:Aim ρ T c):Val h ρ rowsE (rack (src c).board).rows.length 80:=by
  have sm:=a.wide
  have w:=a.width
  unfold Small physical at sm
  have l:=Eval.mul (h:=h) (a.literal 8 (by decide)) (a.literal 8 (by decide)) (a.fits (by decide))
  have n:Eval h ρ (.quot (.reg .terms) (.mul (lit 8) (lit 8))) u.n 37:=.quot (var_read a.dim) l
    (by decide) (by unfold physical;omega) (nat_fits (a.wide.down (by unfold physical;omega)))
  have x:=Eval.mul (var_read a.neg) n (by unfold Fits;omega)
  have y:=Eval.add a.real x (by unfold Fits span;omega)
  have z:Eval h ρ (.quot triple (lit 3)) u.m 59:=.quot y (a.literal 3 (by decide)) (by decide)
    (by unfold span;omega) (by unfold Fits;omega)
  have m:Val h ρ (.quot triple (lit 3)) u.m 59:=⟨_,z,by decide⟩
  have nk:Val h ρ (.reg .tj) (totalC c) 20:=⟨_,var_read a.cuts,by decide⟩
  have q:span u+2*totalC c=totalT c:=rfl
  have lim:Small b (u.m+totalC c):=a.size.small.down (by unfold span at q;omega)
  exact Eq.mpr (congrArg (fun i=>Val h ρ rowsE i 80) (dimensionRows c)) (m.add nk lim)

theorem ctrlAt (a:Aim ρ T c) (room:Small b (region T u (src c)).S):
    Val h ρ ctrl (control T u.n) 97:=by
  have l:Small b (header T+8+12*physical u.n+32*physical u.n):=room.down (by
    simp only [region,controlEq];omega)
  have x:Val h ρ stemE (header T+8+12*physical u.n) 29:=⟨_,stem a,by decide⟩
  have n:Val h ρ (.reg .terms) (physical u.n) 1:=⟨_,var_read a.dim,by decide⟩
  rw [show control T u.n=header T+8+12*physical u.n+32*physical u.n by rw [controlEq];omega]
  exact x.add ((literal a.toConst 32 (by decide)).mul n (l.down (by omega))) l

#print axioms ctrlAt
#print axioms rowsAt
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

open PortGauge.Reroll (control controlEq)


structure Values (h:Mem b) (ρ:Env b) (T:TensorBlocks.Table) (c:Cursor sc u):Prop where
  cellfix:Val h ρ ctrl (control T u.n) (500+80*totalC c)
  cellJ:Val h ρ middle (region T u (src c)).J (500+80*totalC c)
  cellE:Val h ρ last (region T u (src c)).E (500+80*totalC c)
  cellB:Val h ρ cards (region T u (src c)).B (500+80*totalC c)
  cellM:Val h ρ maskE (region T u (src c)).M (500+80*totalC c)
  cellT:Val h ρ root (region T u (src c)).T (500+80*totalC c)
  cellC:Val h ρ colsE (region T u (src c)).C (500+80*totalC c)
  cellL:Val h ρ endE (region T u (src c)).L (500+80*totalC c)
  cellX:Val h ρ rawE (region T u (src c)).X (500+80*totalC c)
  cellY:Val h ρ labelE (region T u (src c)).Y (500+80*totalC c)
  cellV:Val h ρ stopE (region T u (src c)).V (500+80*totalC c)
  cellD:Val h ρ saveE (region T u (src c)).D (500+80*totalC c)
  cellS:Val h ρ cacheE (region T u (src c)).S (500+80*totalC c)
  cellU:Val h ρ headE (region T u (src c)).U (500+80*totalC c)

theorem Val.raise (x:Val h ρ e i k) (bound:k≤t):Val h ρ e i t:=by
  obtain ⟨_,ev,g⟩:=x;exact ⟨_,ev,Nat.le_trans g bound⟩

theorem Val.align (x:Val h ρ e i k) (eq:i=j) (bound:k≤t):Val h ρ e j t:=eq ▸ x.raise bound

theorem values (legal:u.Legal) (next:Reach T sc u (after c)) (a:Aim ρ T c) (f:Found h c) (room:Small b (region T u (src c)).S):
    Values h ρ T c:=by
  have ax:=totalLen c
  have cuts:=CardWords.total c
  have m:=a.width
  have wide:=room
  simp only [region,List.length_append,←cuts] at wide
  have ax₀:totalT c≤physical u.n:=by
    exact Alumni.fits legal next
  have hd:Val h ρ headE (queueBase T u) 117:=⟨_,head a,by decide⟩
  have n:Val h ρ (.reg .terms) (physical u.n) 1:=⟨_,var_read a.dim,by decide⟩
  have one:Val h ρ (.reg .labels) 1 1:=⟨_,var_read a.one,by decide⟩
  have nk:Val h ρ (.reg .tj) (totalC c) 1:=⟨_,var_read a.cuts,by decide⟩
  have nt:Val h ρ (.reg .ti) (totalT c) 1:=⟨_,var_read a.size,by decide⟩
  have oldN:Val h ρ oldCount (src c).board.old.length (4+80*totalC c):=tally a.toPlan f
  have l (i:Nat) (lim:i≤33):=literal (h:=h) a.toConst i lim
  have C₀:=ctrlAt (h:=h) a room
  have R₀:=rowsAt (h:=h) a
  have h64:= (l 8 (by decide)).mul (l 8 (by decide)) (a.space.down (by decide))
  have oneN:=(l 2 (by decide)).mul n (wide.down (by omega))
  have fourN:=(l 4 (by decide)).mul n (wide.down (by omega))
  have t₀:=(C₀.add (h64.mul n (wide.down (by omega))) (wide.down (by omega))).add
    (l 16 (by decide)) (wide.down (by omega))
  have b₀:=t₀.add fourN (wide.down (by omega))
  have c₀:=t₀.add ((l 4 (by decide)).mul R₀ (wide.down (by omega))) (wide.down (by omega))
  have l₀:=t₀.add ((l 4 (by decide)).mul nt (wide.down (by omega))) (wide.down (by omega))
  have j₀:=b₀.add ((l 7 (by decide)).mul oldN (wide.down (by omega))) (wide.down (by omega))
  have e₀:=b₀.add ((l 7 (by decide)).mul nk (wide.down (by omega))) (wide.down (by omega))
  have x₀:=e₀.add one (wide.down (by omega))
  have y₀:=x₀.add R₀ (wide.down (by omega))
  have v₀:=x₀.add nt (wide.down (by omega))
  have h₀:=(v₀.add (l 2 (by decide)) (wide.down (by omega))).add
    (n.mul nk (wide.down (by omega))) (wide.down (by omega))
  have d₀:=h₀.add oneN (wide.down (by omega))
  have s₀:=d₀.add oneN (wide.down (by omega))
  have m₀:=hd.add n (a.cap.down (by unfold limit;omega))
  constructor <;> try simp only [region,List.length_append,←cuts]
  · exact C₀.align (by omega) (by omega)
  · exact j₀.align (by omega) (by omega)
  · exact e₀.align (by omega) (by omega)
  · exact b₀.align (by omega) (by omega)
  · exact m₀.align (by omega) (by omega)
  · exact t₀.align (by omega) (by omega)
  · exact c₀.align (by omega) (by omega)
  · exact l₀.align (by omega) (by omega)
  · exact x₀.align (by omega) (by omega)
  · exact y₀.align (by omega) (by omega)
  · exact v₀.align (by omega) (by omega)
  · exact d₀.align (by omega) (by omega)
  · exact s₀.align (by omega) (by omega)
  · exact hd.align (by omega) (by omega)
#print axioms values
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
open PortGauge.Reroll (control controlEq)
open PortGauge.Trim (Region Words)
def ink:List Ink:=[(29,middle),(29,last),(29,cards),(29,maskE),(29,root),(29,colsE),(29,endE),(29,rawE),(29,labelE),(29,stopE),(29,saveE),(29,cacheE),(29,headE),(29,.zero),(29,.zero),(29,last)]
def words (z:Region):List Nat:=[z.J,z.E,z.B,z.M,z.T,z.C,z.L,z.X,z.Y,z.V,z.D,z.S,z.U,0,0,z.E]

def Print (σ:Ordinary.State b f₀) (H:File b) (M k:Nat) (ins:List Ink) (xs:List Nat):Prop:=
  ∃j,Sample σ H ins xs j ∧ j≤(11+k+13*M)*xs.length

theorem Print.cons {ins:List Ink}
    (zero:read σ 29=0) (cap:Small b M) (a:Val H.main H.env e i k) (hi:i≤M)
    (r:Print σ H M k ins xs):
    Print σ H M k ((29,e)::ins) (i::xs):=by
  obtain ⟨t,x,p⟩:=a
  obtain ⟨j,v,q⟩:=r
  have e₀:=Sample.cons (by decide:29<30) zero x (by simpa using cap.down hi) v
  rw [Nat.zero_add] at e₀
  exact ⟨_,e₀,by rw [List.length_cons,Nat.mul_succ];omega⟩

theorem Print.nil: Print σ H M k [] []:=⟨_,.nil,by simp⟩

theorem emit (legal:u.Legal) (le:4*totalT c≤physical u.n) (a:Aim H.env T c) (zero:read σ 29=0)
    (v:Values H.main H.env T c) (room:Small b (region T u (src c)).S):
    Print σ H (region T u (src c)).S (500+80*totalC c) ink (words (region T u (src c))):=by
  have v₀:Val H.main H.env .zero 0 (500+80*totalC c):=⟨_,.zero,by omega⟩
  have m:=a.width
  have h:=totalLen c
  have q:span u+2*totalC c=totalT c:=rfl
  have g:=CardWords.total c
  have n:=(WordRelative.Source.cycle c).1.restart.present.even
  have positive:0<u.n:=Nat.lt_of_lt_of_le legal.1 m
  have q₀:queueBase T u+physical u.n≤control T u.n:=by
    rw [controlEq]; unfold queueBase PortChart.flags PortChart.archive ParityPriceDigits.count physical Input.n
    unfold Input.n at m positive;omega
  unfold ink words
  exact Print.cons zero room v.cellJ (by simp only [region];omega) (
    Print.cons zero room v.cellE (by simp only [region];omega) (
    Print.cons zero room v.cellB (by simp only [region];omega) (
    Print.cons zero room v.cellM (by simp only [region];omega) (
    Print.cons zero room v.cellT (by simp only [region];omega) (
    Print.cons zero room v.cellC (by simp only [region];omega) (
    Print.cons zero room v.cellL (by simp only [region];omega) (
    Print.cons zero room v.cellX (by simp only [region];omega) (
    Print.cons zero room v.cellY (by simp only [region];omega) (
    Print.cons zero room v.cellV (by simp only [region];omega) (
    Print.cons zero room v.cellD (by simp only [region];omega) (
    Print.cons zero room v.cellS (by simp only [region];omega) (
    Print.cons zero room v.cellU (by simp only [region];omega) (
    Print.cons zero room v₀ (by simp only [region];omega) (
    Print.cons zero room v₀ (by simp only [region];omega) (
    Print.cons zero room v.cellE (by simp only [region];omega) (Print.nil))))))))))))))))

variable {X:Ctrl F P}
theorem ofWords {z:Region} (v:Cells σ p (words z))
    (same:∀i,p≤i→i<p+16→X.index i=read σ i):
    Words X p z ∧ X.index (p+15)=z.E:=by
  have x (j:Nat) (hj:j<16):X.index (p+j)=atAxis (words z) j:=
    (same _ (by omega) (by omega)).trans (v j hj)
  exact ⟨⟨x 0 (by decide),x 1 (by decide),x 2 (by decide),x 3 (by decide),x 4 (by decide),x 5 (by decide),x 6 (by decide),x 7 (by decide),x 8 (by decide),x 9 (by decide),x 10 (by decide),x 11 (by decide),x 12 (by decide)⟩,x 15 (by decide)⟩
#print axioms emit
#print axioms ofWords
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

def startInk:List Ink:=[(29,.zero),(30,ctrl),(36,.reg .ti)]
def pointInk:List Ink:=[(30,last)]
def tailInk:List Ink:=[(29,middle)]
def cmd (n:Nat):List Code:=cmds startInk n++(paintList ink (n+18)++
    (cmds pointInk (n+146)++paintList tailInk (n+152)))
theorem length (n:Nat):(cmd n).length=160:=rfl

structure Board (σ τ:Ordinary.State b f₀) (T:TensorBlocks.Table) (c:Cursor sc u):Prop where
  table:Cells τ (control T u.n) (words (region T u (src c)))
  sent:read τ (region T u (src c)).E=(region T u (src c)).J
  zero:read τ 29=0
  ptr:read τ 30=(region T u (src c)).X
  len:read τ 36=totalT c
  other:∀i,Small b i→(i<29∨36<i)→(i<control T u.n∨control T u.n+16≤i)→
    i≠(region T u (src c)).E→ read τ i=read σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

def bill (T:TensorBlocks.Table) (c:Cursor sc u):=
  100*(550+80*totalC c+13*(region T u (src c)).S)

theorem runCmd (legal:u.Legal) (next:Reach T sc u (after c)) (a:Aim H.env T c)
    (f:Found H.main c) (room:Small b (region T u (src c)).S)
    (clear:H.env .hit=word b 0) (loc:Site prog b n (cmd n)):
    ∃τ j,Run codec I prog (atPC σ H n) (.step (atPC τ H (n+160))) j ∧
      Board σ τ T c ∧ j≤bill T c:=by
  let z:=region T u (src c)
  let g:=control T u.n
  have v:=values legal next a f room
  obtain ⟨_,ef,kf⟩:=v.cellfix
  obtain ⟨_,ee,ke⟩:=v.cellE
  obtain ⟨_,ej,kj⟩:=v.cellJ
  have eq:z.X=z.E+1:=rfl
  have low:49≤g:=controlFloor ..
  have next₀:g+16≤z.E:=by simp only [z,g,region];omega
  have stop:z.E+1≤z.S:=by simp only [z,region];omega
  have mid:z.J≤z.S:=by simp only [z,region];omega
  have small:Small b z.S:=room
  have sg:=small.down (show g≤z.S by omega)
  have se:=small.down (show z.E≤z.S by omega)
  have sj:=small.down mid
  have st:totalT c≤z.S:=by have:=Alumni.fits legal next;simp only [z,region];omega
  let y:=putIx σ [(29,0),(30,g),(36,totalT c)]
  have q₀:=perform (C:=codec) (I:=I) (σ:=σ) (H:=H) (by simp [startInk])
    (show Site prog b n (cmds startInk n) from loc.left)
    (.cons (show Eval _ _ .zero (0:Nat) 1 from .zero) small_zero (.cons ef sg
      (.cons (var_read a.size) a.size.small .nil))) a.neg clear
  have s(i:Nat)(l:i≤36):Small b i:=a.space.down (by omega)
  have zp:read y 29=0:=(write_other _ _ (s 36 (by decide)) (s 29 (by decide)) (by decide)).trans
    ((write_other _ _ (s 30 (by decide)) (s 29 (by decide)) (by decide)).trans (write_read _ _ small_zero))
  have ptr:read y 30=g:=(write_other _ _ (s 36 (by decide)) (s 30 (by decide)) (by decide)).trans
      (write_read _ _ sg)
  have len:read y 36=totalT c:=write_read _ _ a.size.small
  obtain ⟨_,r,fee⟩:=emit legal (four legal next) a zp v room
  change _≤_*16 at fee
  have l₁:Site prog b (n+18) (paintList ink (n+18)):=loc.right.left
  obtain ⟨m,r₁,_,cs,kp⟩:=printed (C:=codec) (I:=I) l₁ r a.neg clear (by omega) ptr
    (small.down (by change g+16≤_;omega)) (by simp [ink])
  let w:=WordBootCursor.write m 30 z.E
  have sel:=perform (C:=codec) (I:=I) (σ:=m) (H:=H) (by simp [pointInk])
    (show Site prog b (n+146) (cmds pointInk (n+146)) from loc.right.right.left)
    (.cons ee se .nil) a.neg clear
  have keep (i:Nat) (sp:Small b i) (u:i≠30) (v:i≠32) (off:i<g∨g+16≤i):read w i=read y i:=
    (write_other _ _ (s 30 (by decide)) sp u).trans (kp.other _ sp u v off)
  have z₀:read w 29=0:=(keep _ (s _ (by decide)) (by decide) (by decide) (by omega)).trans zp
  have s₀:=Sample.cons (by decide:29<30) z₀ ej (by simpa using sj) .nil
  rw [Nat.zero_add] at s₀
  obtain ⟨τ,last₀,p,cell,kf₀⟩:=printed (C:=codec) (I:=I)
    (show Site prog b (n+152) (paintList tailInk (n+152)) from loc.right.right.right)
    s₀ a.neg clear (by omega) (show read w 30=z.E from write_read _ _ se)
      (small.down stop) (by simp [tailInk])
  have after₀ (i:Nat) (si:Small b i) (x:i≠30) (y:i≠32) (o:i≠z.E):read τ i=read w i:=
    kf₀.other i si x y (by change i<z.E∨z.E+1≤i;omega)
  refine ⟨_,_,q₀.append (r₁.append (sel.append last₀)),⟨?_,cell 0 (by simp),?_,p,?_,?_,
    kf₀.data.trans kp.data,kf₀.out.trans kp.out⟩,?_⟩
  · intro i hi
    change i<16 at hi
    have sg':=small.down (show g+i≤z.S by omega)
    exact (after₀ _ sg' (by omega) (by omega) (by omega)).trans
      ((write_other _ _ (s 30 (by decide)) sg' (by omega)).trans (cs i hi))
  · exact (after₀ _ (s _ (by decide)) (by decide) (by decide) (by omega)).trans z₀
  · exact (after₀ _ (s _ (by decide)) (by decide) (by decide) (by omega)).trans
      ((keep _ (s _ (by decide)) (by decide) (by decide) (by omega)).trans len)
  · intro i si lo off nz
    refine (after₀ _ si (by omega) (by omega) nz).trans
      ((keep _ si (by omega) (by omega) off).trans (frame (xs:=[(29,0),(30,g),(36,totalT c)]) si ?_))
    intro x h
    simp at h;rcases h with rfl|rfl|rfl <;>exact ⟨s _ (by simp),by simp;omega⟩
  unfold bill
  unfold g z at *
  omega
#print axioms runCmd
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

open WordRAM.FieldCPU.DonorScan.Deck.Bits (Filled)
theorem coolingPlan (a:Saved B.env file.env c) (blk:atReg B.env .blk 0) (cfg:Const B.env)
    (same:Decode.Pad B.main file.main) (aux:file.aux=B.aux)
    (loc:Site prog b n cool):
    ∃Y,Run codec I prog (atPC σ file n) (.step (atPC σ Y (n+3))) 9 ∧ Intact B Y ∧ Y.main=file.main ∧ Plan Y.env c ∧ atReg Y.env .terms (physical u.n):=by
  let x:=save file .old (B.env .old).val
  let y:=save x .hit (B.env .hit).val
  let z:=save y .blk 0
  have first:=compute (C:=codec) (I:=I) (σ:=σ) (H:=file) (dst:=.old)
    (loc.cap.down (show n≤n+3 by omega)) (loc.line 0 (by decide)) (var_read a.prior) (B.env .old).property
  have s:atReg x.env .outer (B.env .hit).val:=a.saved
  have sc:=compute (C:=codec) (I:=I) (σ:=σ) (H:=x) (dst:=.hit)
    (loc.cap.down (show n+1≤n+3 by omega)) (loc.line 1 (by decide)) (var_read s) (B.env .hit).property
  have end₀:=compute (C:=codec) (I:=I) (σ:=σ) (H:=y) (dst:=.blk)
    (loc.cap.down (show n+2≤n+3 by omega)) (loc.line 2 (by decide)) Eval.zero fits_zero
  refine ⟨z,.more first (.more sc (.one end₀)),⟨same,aux,?_⟩,rfl,⟨⟨a.one,a.neg,a.space⟩,a.size,a.cuts,a.wide⟩,a.dim⟩
  have eq : ∀r:Reg,r=.blocks∨r=.width∨r=.dig→(file.env r).val=(B.env r).val:=
     fun r h=>congrArg Subtype.val (a.carry r h)
  intro r i j t l m v
  have e₀:(z.env .blk).val=0:=ownEnv y .blk fits_zero
  have e₁:(file.env .labels).val=1:=a.one
  have e₂:(file.env .scale).val=(-1):=a.neg
  cases r <;> first | contradiction | exact ownEnv file .old (B.env .old).property |
    exact ownEnv x .hit (B.env .hit).property | exact e₀.trans (Eq.symm blk) |
    exact e₁.trans (Eq.symm cfg.one) | exact e₂.trans (Eq.symm cfg.neg) |
    exact eq .blocks (by simp) | exact eq .width (by simp) | exact eq .dig (by simp)

def block (T:TensorBlocks.Table) (n:Nat) :List Code :=
  warm T++(cmd (n+2)++(loader entryE (n+162)++cool))
theorem blockLength (T:TensorBlocks.Table) (n:Nat):(block T n).length=179:=rfl

def billRaw (c:Cursor sc u):=5+(17+(50+1200*totalC c+13*physical u.n))*totalT c
def apart (T:TensorBlocks.Table) (c:Cursor sc u) (i:Nat) :=
  (i<29∨36<i) ∧ (i<control T u.n∨control T u.n+16≤i) ∧
   (i<(region T u (src c)).E∨(region T u (src c)).V≤i)

structure Written (σ τ:Ordinary.State b f₀) (T:TensorBlocks.Table) (c:Cursor sc u):Prop where
  table:Cells τ (control T u.n) (words (region T u (src c)))
  sent:read τ (region T u (src c)).E=(region T u (src c)).J
  raw:Filled τ (region T u (src c)).X 0 (totalT c) (logical c)
  other:∀i,Small b i→apart T c i→ read τ i=read σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem runBlock (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (next:Reach T sc u (after c)) (w:Charged c B B L₀ R₀ w₀ K)
    (a:Saved B.env file.env c) (f:Found file.main c) (main:file.main=B.main) (aux:file.aux=B.aux)
    (room:Small b (region T u (src c)).S) (cap:Small b (limit T u))
    (loc:Site prog b n (block T n)):
    ∃τ Y j,Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+179))) j ∧
      Written σ τ T c ∧ Intact B Y ∧ Y.main=B.main ∧ Plan Y.env c ∧
      atReg Y.env .terms (physical u.n) ∧ j≤13+bill T c+billRaw c:=by
  obtain ⟨A,one,v,p,z,g,d⟩:=warming (codec:=codec) (I:=I) (σ:=σ) a legal cap loc.left
  have s:Found A.main c:=g.symm ▸ f
  obtain ⟨η,i,two,r,fee⟩:=runCmd (codec:=codec) (I:=I) (σ:=σ) legal next p s room z loc.right.left
  let R:=region T u (src c)
  have lo:=controlFloor T u.n
  have ctrl:control T u.n+16≤R.E:=by simp only [R,region];omega
  have ax:=totalLen c
  have le:R.X+totalT c=R.V:=by simp only [R,region];omega
  have xeq:R.X=R.E+1:=rfl
  have high:R.V≤R.S:=by simp only [R,region];omega
  obtain ⟨τ,L,k,three,_,raw,fr,e,f₂⟩:=WordRAM.FieldCPU.DonorScan.Deck.Bits.transfer (C:=codec) (I:=I)
    (show Site prog b (n+162) (loader entryE (n+162)) from loc.right.right.left)
    (source p.toPlan s legal re) (rfl:read η 27=_) r.zero r.ptr r.len
      (show 37≤R.X by omega) (room.down (show R.X+totalT c≤R.S by omega))
  change Pad η τ R.X (totalT c) at fr
  have done:Saved B.env L.env c:=v.keep (fun r _ _ h m=>(e.2.2 r m h).symm)
  have hmain:L.main=B.main:=e.1.symm.trans (g.trans main)
  obtain ⟨Y,four,fix,y,pm,terms⟩:=coolingPlan (codec:=codec) (I:=I) (σ:=τ) done w.reg.blk w.reg.fixed
    (by rw [hmain];exact ⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩) (e.2.1.symm.trans (d.trans aux)) loc.right.right.right
  have sm:Small b R.S:=room
  refine ⟨_,_,_,one.append (two.append (three.append four)),⟨?_,?_,raw,?_,fr.data.trans r.data,
    fr.out.trans r.out⟩,fix,y.trans hmain,pm,terms,?_⟩
  · intro i hi
    change i<16 at hi
    exact (fr.other _ (sm.down (by omega)) (by omega) (.inl (by omega))).trans (r.table i hi)
  · exact (fr.other R.E (sm.down (by omega)) (by omega) (.inl (by omega))).trans r.sent
  · rintro i si ⟨o,x,y⟩
    change i<R.E∨R.V≤i at y
    exact (fr.other _ si (by omega) (by omega)).trans
      (r.other _ si o x (show i≠R.E by omega))
  unfold billRaw;omega

#print axioms runBlock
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

variable {front back : List Code}
def feed (T:TensorBlocks.Table) (p:Nat):List Code:=
   Recover.code T false p ++ (guardCode T++block T (p+25))
theorem feedLength (T:TensorBlocks.Table) (p:Nat):(feed T p).length=204:=rfl
def deposit (T:TensorBlocks.Table) (front:List Code):=front++feed T front.length
def totalBill (T:TensorBlocks.Table) (c:Cursor sc u):=
    Recover.fee T false u+30+(13+bill T c+billRaw c)

theorem armed (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (next:Reach T sc u (after c)) (w:Charged c B B L₀ R₀ w₀ K)
    (f:Found B.main c) (room:Small b (region T u (src c)).S)
    (cap:Small b (limit T u)) (loc:Small b (front.length+204))
    (phys:read σ (header T)=physical u.n)
    (cell:read σ (register T u)=nodes u):
    let q:=deposit T front++back
    ∃τ Y j,Run codec I q (atPC σ B front.length)
      (.step (atPC τ Y (front.length+204))) j ∧
      Written (Recover.patch σ T false u) τ T c ∧
      Charged c Y Y L₀ R₀ w₀ K ∧ Y.main=B.main ∧ Y.aux=B.aux ∧
      Plan Y.env c ∧ atReg Y.env .terms (physical u.n) ∧
      (∀i,Small b i→i≠16→ read (Recover.patch σ T false u) i=read σ i) ∧ j≤totalBill T c:=by
  intro q
  let p:=front.length
  let start:=front++Recover.code T false p
  let x:=Recover.patch σ T false u
  let rest:=block T (p+25)
  have sl:start.length=p+19:=by rw [List.length_append];rfl
  have eq:q=start++guardCode T++(rest++back):=by
    simp only [q,deposit,feed,start,p,rest,List.append_assoc]
  have site:Site q b p (Recover.code T false p):=by
    refine ⟨loc.down (show p+19≤p+204 by omega),fun i hi=>?_⟩
    rw [eq,List.append_assoc]
    exact WordBootCell.embedded _ _ _ _ hi
  have kt:register T u≤limit T u:=Nat.le_trans (Nat.le_of_lt (ptrLow T u)) (Nat.le_add_right ..)
  have hook:Recover.atCell T false u=register T u:=by rw [Recover.normal,regEq]
  obtain ⟨A,run,e,main,hg,ok⟩:=Recover.rise (codec:=codec) (I:=I) (σ:=σ)
    site legal (WordRelative.Source.cycle c).1.restart.present.even w.reg.fixed phys
      (by rw [hook];exact cell) (cap.down (by rw [hook];exact kt))
  have lo:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have si:Small b (header T):=cap.down (by unfold limit queueBase PortChart.flags PortChart.archive;omega)
  have hs:read x (header T)=physical u.n:=(ok _ si (by omega)).trans phys
  obtain ⟨D,z,a,vm,va⟩:=guardPrice (codec:=codec) (I:=I) start (rest++back)
    (loc.down (by rw [sl];unfold p;omega)) (e.full w) hg hs
  rw [sl,←eq] at z
  have here:Site q b (p+25) rest:=by
    have hw:(start++guardCode T).length=p+25:=by rw [List.length_append,sl];rfl
    refine ⟨loc,fun i hi=>?_⟩
    rw [eq,←hw,←List.append_assoc (start++guardCode T)]
    exact WordBootCell.embedded _ _ _ _ hi
  obtain ⟨τ,Y,j,end₀,g,fin,m,plan,dim,price⟩:=runBlock (codec:=codec) (I:=I) (σ:=x) legal re next
    (e.full w) a (by rw [vm,main];exact f) vm va room cap here
  exact ⟨_,_,_,run.append (z.append end₀),g,fin.full (e.full w),m.trans main,fin.aux.trans e.aux,
    plan,dim,ok,by unfold totalBill;omega⟩
#print axioms armed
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

theorem gate (T:TensorBlocks.Table) (u:Input F P):
    control T u.n=directory T u.n+41*physical u.n:=by
  rw [controlEq];unfold directory physical;omega

theorem kept (legal:u.Legal) (p:Pocket T c X H name L₀ R₀ w₀ K)
    (ch:Charged c B B L₀ R₀ w₀ K) (main:B.main=H.main)
    (off:∀i,apart T c i→i≠16→Y.index i=X.index i):
    Pocket T c Y B name L₀ R₀ w₀ K:=by
  have wide:=large legal
  have hh:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have lo:header T≤directory T u.n:=by unfold directory;omega
  have e:directory T u.n+105*physical u.n≤(region T u (src c)).E:=by simp only [region,gate];omega
  have same (i:Nat) (l:directory T u.n≤i) (r:i≤directory T u.n+12*physical u.n):Y.index i=X.index i:=
    off _ (by unfold apart;rw [gate];omega) (by omega)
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
    all_goals simp only [apart,Seal.slot,gate];omega
  · refine (off _ ?_ ?_).trans p.archive.2
    all_goals simp only [apart,Seal.slot,gate];omega

theorem protect (legal:u.Legal) (next:Reach T sc u (after c)) (high:HighAt T u X)
    (s:Arena.pinned T (physical u.n) (directory T u.n) (tape X) i):
    apart T c i ∧ i≠16:=by
  have hh:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have lo:header T≤directory T u.n:=by unfold directory;omega
  have e:control T u.n+16≤(region T u (src c)).E:=by simp only [region];omega
  have v:(region T u (src c)).V≤(region T u (src c)).S:=by simp only [region];omega
  have ev:(region T u (src c)).E≤(region T u (src c)).V:=by simp only [region];omega
  have m:=Nat.le_trans (extent legal next) high
  have eq:=gate T u
  unfold Arena.pinned at s
  change _∨_∨_∨X.index (header T+1)≤i at s
  unfold apart;omega

structure Loaded (T:TensorBlocks.Table) (c:Cursor sc u) (X:Ctrl F P):Prop where
  controlAt:Words X (control T u.n) (region T u (src c))
  previousAt:X.index (control T u.n+15)=(region T u (src c)).old
  sentinel:X.index (region T u (src c)).E=(region T u (src c)).J
  vector:PortGauge.Form.Raw X (region T u (src c)).X (rack (src c).board).axes

theorem layout (v:Written σ τ T c) (room:Small b (region T u (src c)).S)
    (matchAt:∀i,Small b i→X.index i=read τ i):Loaded T c X:=by
  let z:=region T u (src c)
  have e:control T u.n+16≤z.E:=by simp only [z,region];omega
  have h:z.E≤z.S:=by simp only [z,region];omega
  have w:z.X+totalT c≤z.S:=by have:=totalLen c;simp only [z,region];omega
  have s:Small b z.S:=room
  obtain ⟨a,d⟩:=ofWords (X:=X) (p:=control T u.n) v.table (fun i _ hi=>matchAt i (s.down (by omega)))
  exact ⟨a,d,(matchAt _ (s.down h)).trans v.sent,
    ofFilled v.raw (fun i _ hi=>matchAt i (s.down (by change i<z.X+totalT c at hi;omega)))⟩
#print axioms kept
#print axioms layout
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


def allowance (T:TensorBlocks.Table) (n:Nat):=200000*(header T+physical n*physical n+1)
theorem fee (legal:u.Legal) (next:Reach T sc u (after c)):totalBill T c≤allowance T u.n:=by
  let N:=physical u.n
  have total:=Alumni.fits legal next
  have eq:span u+2*totalC c=totalT c:=rfl
  have l:totalC c≤N:=by unfold N;omega
  have m:=Nat.mul_le_mul l total
  have n:=Nat.mul_le_mul_left N total
  have a:=large legal
  have q:=Nat.mul_le_mul_right N a
  have g:=(WordAudit.sizes legal).2.1
  have cap:=extent legal next
  have d:directory T u.n=header T+8+3*N:=by unfold directory N physical;omega
  rw [d] at cap
  rw [totalBill,Recover.fee,Recover.normal,←regEq,register,bill,billRaw,allowance]
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul, Nat.mul_assoc 1200,Nat.mul_assoc 13]
  unfold N at *
  omega

theorem native (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (next:Reach T sc u (after c)) (p:Pocket T c X B name L₀ R₀ w₀ K)
    (live:Live T u S X) (high:HighAt T u X)
    (pre:Start (deposit T front++back) u (jump X front.length) n)
    (len:front.length+204≤n) (fit:Small b n):
    let L:=deposit T front
    ∃Y A j,Run codec I (L++back) (state codec B (jump X front.length))
      (.step (state codec A (jump Y L.length))) j ∧
      j≤allowance T u.n ∧ Start (L++back) u (jump Y L.length) (n+j) ∧
      Live T u S Y ∧ HighAt T u Y ∧ Pocket T c Y A name L₀ R₀ w₀ K ∧
      A.main=B.main ∧ A.aux=B.aux ∧ Plan A.env c ∧ atReg A.env .terms (physical u.n) ∧
      Loaded T c Y ∧ (∀i,apart T c i→i≠16→Y.index i=X.index i) ∧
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
  obtain ⟨τ,A,j,run,v,a,m,u₀,plan,terms,off,price⟩:=armed (codec:=codec) (I:=I)
      (front:=front) (back:=back) legal re next p.charged p.panel.old room cap
      (fit.down len) ((same _ lh).trans live.live.dim) cell
  let Z:=liftTape (tape X) τ
  let Y:=pack X Z L.length
  have keep (i:Nat) (si:Small b i) (e:apart T c i) (ne:i≠16):read τ i=X.index i:=
      (v.other _ si e).trans ((off _ si ne).trans (same i si))
  have guard (i:Nat) (e:apart T c i) (ne:i≠16):Y.index i=X.index i:=by
    by_cases si:Small b i
    · exact (show Y.index i=read τ i from ite_eq_left si).trans (keep _ si e ne)
    exact ite_eq_right si
  have sl:L.length=front.length+204:=by rw [show L=front++feed T front.length from rfl,List.length_append,feedLength]
  rw [←sl] at run len
  have pre₀:Start q u (pack X (tape X) front.length) n:=pre
  have sh:Arena.Shown codec X T (physical u.n) (directory T u.n) (tape X) (go τ L.length) (n+j):=by
    refine ⟨?_,v.data,v.out,?_⟩
    · intro i si l
      have z:=protect legal next high l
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
  have fin:state codec A (jump Y L.length)=atPC τ A L.length:=congrArg (fun x=>Machine.mk x A) e
  have vis:=protect legal next high (i:=header T+1) (by
    have d:header T+1<directory T u.n:=by unfold directory;omega
    exact .inr (.inr (.inl ⟨by omega,by omega⟩)))
  have hi':HighAt T u Y:=by unfold HighAt;rw [guard _ vis.1 vis.2];exact high
  refine ⟨Y,A,j,?_,Nat.le_trans price (fee legal next),r,h,hi',kept legal p a m guard,m,u₀,plan,terms,
    layout v room (fun _ si=>ite_eq_left si),guard,rfl,rfl⟩
  rw [fin];exact run
#print axioms native
end Layout

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
