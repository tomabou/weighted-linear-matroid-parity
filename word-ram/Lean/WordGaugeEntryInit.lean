import WordGaugeEntryRun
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

namespace Entry
open WordOrbit.Parent Relay
variable {s₁ : Book P}

theorem starts (ok : Good T sc u (boot T sc u)) :
    (seed ok).x.line.desk.s.gate=(fun _=>0):=rfl
theorem restarts (c : Cursor sc u) :
    (after c).line.desk.s.gate=(fun _=>0):=rfl

def clear := Cmd.loop .inner (.reg .terms) (Double.putAt 19 (readAt 0) .zero)

theorem init (a : Const ρ) (len : atReg ρ .terms N)
    (rows : tracks h 0 N f) (zero : G.gate=(fun _=>0))
    (covered : ∀i,G.g.role i=.plus → Seen f N (G.g.block i+1)) :
    ∃y,Exec h ρ clear y (4+N*81) ∧ Frame h y 8 19 ∧ Wired y G := by
  have v:∃y,Exec h ρ clear y (4+N*81) ∧ Frame h y 8 19 ∧
      ∀j<N, j<N → get y .gram 8 19 (f j)=0 := by
    apply GaugeClass.loop len (fun t y=>Frame h y 8 19 ∧
      ∀j<t,j<N→get y .gram 8 19 (f j)=0) ⟨.id,by simp⟩
    rintro i m y ⟨fr,prior⟩
    have c:Const (bind ρ .inner i):=⟨a.one,a.neg,a.space⟩
    have si:atReg (bind ρ .inner i) .inner i:=one_bound (len.small.down (by omega))
    have tr:tracks y 0 N f:=fun j l=>(fr.gr _ (a.space.down (by decide)) _ small_zero (by decide) _).trans (rows j l)
    obtain ⟨e,_⟩:=trackRead c tr m si (by decide)
    refine ⟨_,.store (c.literal _ (by decide)) (c.literal _ (by decide)) e zero_read,fr.put _ _,?_⟩
    intro j mj l
    have sm : Fits b (f j) := by rw [←tr _ l];exact Subtype.property _
    rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by decide)) (show Small b (f j) from sm)
      _ _ _ (nat_fits small_zero)]
    split
    · rfl
    next ne=>
      have : j≠i:=by rintro rfl;simp at ne
      exact prior _ (by omega) l
  obtain ⟨y,e,f,all⟩:=v
  refine ⟨y,e,f,?_⟩
  intro i mi
  obtain ⟨j,mj,q⟩:=covered i mi
  rw [view,←q,zero];exact all _ mj mj

theorem single (a : Const file.env) (blk : atReg file.env .blocks (k+1:Nat))
    (addr : atReg file.env .ti i)
    (ready : ReadyAt s₁ (assign (view file.main) k i))
    (space : ∀i,s₁.g.role i=.plus → Small b (s₁.g.block i+1))
    (code : Native.fetch prog σ=.execute false setCmd) :
    ∃y,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=y}⟩)
      60 ∧ Frame file.main y 8 19 ∧ Wired y s₁ := by
  obtain ⟨y,e,fr,w⟩:=put (h:=file.main) a blk addr
  refine ⟨y,.one ?_,fr,fun j sj=>(w _ (space j sj)).trans (ready j sj)⟩
  unfold Tick;rw [code];exact .execute e

#print axioms init
#print axioms single
end Entry

end Tint
end WordRAM.Native.Low32.Chrono
