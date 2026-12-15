import WordAuditPairDispatch
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x y:Ctrl F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}

def firstExpr:=Expr.test (.reg .old) mate crown
def nextExpr:=Expr.test (.reg .old) crown mate

def supply (head:Nat):List Native.Code:=
  [.capture .terms (.reg head),.capture .old (.reg 21),
   .compute false .ti budExpr,.compute false .blk via,
   .compute false .seen firstExpr,.compute false .tj nextExpr]

theorem choose (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (c:Const ρ) (bit:atReg ρ .old v)
    (vis:Present h N X w k name) (answer:get h .gram 8 10 (w.tip k)=j):
    Reads h ρ firstExpr (pick v g₀ j).1 ∧ Reads h ρ nextExpr (pick v g₀ j).2:=by
  obtain ⟨_,tip,_,g⟩:=vis.unpack c a mk pay
  have m:Reads h ρ mate j:=field c 10 (by decide) tip answer
  have cond:Reads h ρ (.reg .old) v:=.reg bit
  by_cases hz:v=0
  · subst v;exact ⟨cond.yes m,cond.yes g⟩
  rw [pick,ite_eq_right hz]
  exact ⟨cond.no (by omega) g,cond.no (by omega) m⟩

theorem supplied {head:Nat} (L:Lines b pc (supply head) prog)
    (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (c:Const H.env) (sz:index σ head=N) (bit:index σ 21=v)
    (vis:Present H.main N X w k name) (answer:get H.main .gram 8 10 (w.tip k)=j):
    ∃ (Y:File b) (fee:Nat),passage C I σ prog pc 0 6 H Y fee ∧ fee≤4000 ∧
      Y.main=H.main ∧ Y.aux=H.aux ∧
      Primed Y.env N (w.stalk k) (pick v g₀ j).1 p₀ (pick v g₀ j).2:=by
  let A:=setReg H .terms N
  let B:=setReg A .old v
  let J:=setReg B .ti (w.stalk k)
  let K:=setReg J .blk p₀
  let L₀:=setReg K .seen (pick v g₀ j).1
  let Y:=setReg L₀ .tj (pick v g₀ j).2
  have α:passage C I σ prog pc 0 1 H A 3:=Flat.Shuttle.grab L ⟨by simp [supply],rfl⟩ sz
  have β:passage C I σ prog pc 1 2 A B 3:=Flat.Shuttle.grab L ⟨by simp [supply],rfl⟩ bit
  have vfit:Small b v:=bit ▸ (σ.ix (idx b 21)).isLt
  have nfit:Small b N:=sz ▸ (σ.ix (idx b head)).isLt
  have wide:atReg A.env .terms N:=one_bound nfit
  have flag:atReg B.env .old v:=one_bound vfit
  have cb:Const B.env:=⟨c.one,c.neg,c.space⟩
  have cj:Const J.env:=⟨c.one,c.neg,c.space⟩
  have ck:Const K.env:=⟨c.one,c.neg,c.space⟩
  have cl:Const L₀.env:=⟨c.one,c.neg,c.space⟩
  obtain ⟨n₁,u₁,v₁⟩:=(vis.unpack cb a mk pay).1
  obtain ⟨n₂,u₂,v₂⟩:=(vis.unpack cj a mk pay).2.2.1
  obtain ⟨n₃,u₃,v₃⟩:=(choose a mk pay ck (v:=v) flag vis answer).1
  obtain ⟨n₄,u₄,v₄⟩:=(choose a mk pay cl (v:=v) flag vis answer).2
  have γ:passage C I σ prog pc 2 3 B J (n₁+2):=Flat.Shuttle.pass
    (op:=.compute false .ti budExpr) L ⟨by simp [supply],rfl⟩ (.compute u₁ u₁.fits)
  have η:passage C I σ prog pc 3 4 J K (n₂+2):=Flat.Shuttle.pass
    (op:=.compute false .blk via) L ⟨by simp [supply],rfl⟩ (.compute u₂ u₂.fits)
  have θ:passage C I σ prog pc 4 5 K L₀ (n₃+2):=Flat.Shuttle.pass
    (op:=.compute false .seen firstExpr) L ⟨by simp [supply],rfl⟩ (.compute u₃ u₃.fits)
  have ξ:passage C I σ prog pc 5 6 L₀ Y (n₄+2):=Flat.Shuttle.pass
    (op:=.compute false .tj nextExpr) L ⟨by simp [supply],rfl⟩ (.compute u₄ u₄.fits)
  have old:atReg J.env .ti (w.stalk k):=one_bound (show Small b (w.stalk k) from u₁.fits)
  have pr:atReg K.env .blk p₀:=one_bound (show Small b p₀ from u₂.fits)
  have fst:atReg L₀.env .seen (pick v g₀ j).1:=one_bound (show Small b (pick v g₀ j).1 from u₃.fits)
  have nxt:atReg Y.env .tj (pick v g₀ j).2:=one_bound (show Small b (pick v g₀ j).2 from u₄.fits)
  have sum:load budExpr+load via+load firstExpr+load nextExpr≤3986:=by decide
  exact ⟨Y,_,((((α.andThen β).andThen γ).andThen η).andThen θ).andThen ξ,by omega,rfl,rfl,
    ⟨⟨c.one,c.neg,c.space⟩,wide,old,nxt,fst,pr⟩⟩

#print axioms supplied
end WordAudit.Schur
