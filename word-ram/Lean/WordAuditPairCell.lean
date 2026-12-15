import WordAuditPairFlat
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

variable {A:Mem b}
theorem flat_cell (c:Base ρ u g) (a:Aim h x.pre.line name N) (v:Pack h N u x k t name)
    (r:Realized sc u x k t) (w:Anchor.Witness sc u x k A name) (fj:Frame h a')
    (tr:atReg ρ .ti d) (amt:atReg ρ .seen (amount A name x k d))
    (width:2*grand u≤N) (lo:d<grand u) (sz:Small b (g+grand u))
    (old:Draft M a' N x.pre.line name Q g (touch Q (flats A name x k d))):
    ∃y n,Exec a' ρ flatCmd y n ∧ Frame a' y ∧
      Draft M y N x.pre.line name Q g (touch Q (flats A name x k (d+1))) ∧ n≤700:=by
  have sm:Small b (2*d+1):=a.low.down (by omega)
  obtain ⟨n,test,le⟩:=sensed c.toConst v fj tr amt (by omega) sm
  have bd:n≤80:=le.trans (by decide)
  have eq:flats A name x k (d+1)=flats A name x k d ++ [d].filter (free A name x k):=by
    rw [flats,List.range_succ,List.filter_append];rfl
  rw [eq]
  cases on:free A name x k d
  · rw [on] at test
    rw [List.filter_cons_of_neg (p:=free A name x k) (by rw [on];decide),List.filter_nil,List.append_nil]
    exact ⟨_,_,.loop (k:=0) test .start,.refl _,old,by omega⟩
  rw [on] at test
  rw [List.filter_cons_of_pos (p:=free A name x k) on,List.filter_nil]
  have m: d∈(Q).units:=(flat r w lo).mp on
  obtain ⟨i,j⟩:=r.small lo m
  have c':Base (bind ρ .old 0) u g:=⟨⟨c.one,c.neg,c.space⟩,c.funds,c.fee⟩
  have st:atReg (bind ρ .old 0) .ti d:=tr
  obtain ⟨x₁,x₂⟩:=double (h:=a') c'.toConst st sm
  rw [←i] at x₁
  rw [←j] at x₂
  have sg:Small b (g+d+1):=sz.down (by omega)
  obtain ⟨y,p,z,f,e,l⟩:=emitted c'.toConst (a.shift fj) (q₀:=Q) r.sites.lay
    (fun _ m=>physical r m) old m x₁ x₂ ((Gets.register st).key c' sg) sg
  have bound:p≤600:=l.trans (by decide)
  exact ⟨_,_,.loop (k:=1) test (.step .start small_zero z),f,e,by omega⟩

#print axioms flat_cell
end WordAudit.Pairs.Build
