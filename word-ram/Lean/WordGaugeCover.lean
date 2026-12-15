import WordGaugeMerge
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

namespace Start
open PortChart (Job)
open SinglePortStart PortPivot
open ParityPriceDigits (count)
variable {J : Job F P} {Y : Ctrl F P} {program : PortChart.Cmd}

def fill (r : Reg) (y : Expr) := Cmd.loop .inner (.reg r) (cell 3 y)
def compile := Cmd.both (fill .terms .zero) (fill .old (.reg .labels))

theorem prefixAt (a : Const ρ) (z : atReg ρ R n) (h : Mem b)
    (stable : ∀m i,i<n→ Frame h m 8 3 → Eval m (bind ρ .inner i) e x₁ 1)
    (fit : Fits b x₁) :
    ∃y, Exec h ρ (fill R e) y (4+n*30) ∧ Frame h y 8 3 ∧
      ∀j,Small b j → get y .gram 8 3 j=if j<n then x₁ else get h .gram 8 3 j := by
  apply GaugeClass.loop z (fun i y=>Frame h y 8 3 ∧
    ∀j,Small b j→get y .gram 8 3 j=if j<i then x₁ else get h .gram 8 3 j)
    ⟨.id,fun j _=>by simp⟩
  rintro i mi y ⟨f,p⟩
  have c : Const (bind ρ .inner i):=⟨a.one,a.neg,a.space⟩
  have si : atReg (bind ρ .inner i) .inner i:=one_bound (z.small.down (by omega))
  refine ⟨_,.store (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read si)
    (stable y i mi f),f.put _ _,?_⟩
  intro j sj
  rw [read_put _ _ _ (c.space.down (by decide)) (c.space.down (by decide)) sj _ _ _ fit,p j sj]
  grind

theorem writePresent (a : Const ρ) (len : atReg ρ .terms N) (st : atReg ρ .old n) (h : Mem b) :
    ∃z, Exec h ρ compile z (4+N*30+(4+n*30)) ∧ Frame h z 8 3 ∧
      Present z N (List.range n) := by
  obtain ⟨y,e,f,v⟩:=prefixAt (e:=.zero) a len h (fun _ _ _ _=>.zero) fits_zero
  obtain ⟨z,d,t,u⟩:=prefixAt (e:=.reg .labels) a st y
    (fun _ _ _ _=>var_read a.one) a.one.fit
  refine ⟨z,.both e d,f.trans t,?_⟩
  intro i mi
  have si:=len.small.down (Nat.le_of_lt mi)
  simp only [u _ si,v _ si,ite_eq_left mi,List.mem_range]

def rootBit (J : Job F P) (i : Nat) :=
  decide (ParityPriceDigits.count J.u≤i/2 ∧ i/2≠Seed.up J ∧ i/2≠Seed.down J)

theorem exactBit (J : Job F P) (mi : i<span J.u) :
    (residual J.u J.d).any (fun k=>k/2==i/2)=rootBit J i := by
  have t:=PortController.totalColumns J.u J.even
  unfold grand span at t
  unfold span at mi
  apply Bool.eq_iff_iff.mpr
  rw [rootBit,_root_.decide_eq_true_eq]
  simp only [List.any_eq_true,beq_iff_eq,residual,((distinct J.u).erase _).mem_erase_iff,
    (distinct J.u).mem_erase_iff,Seed.up,Seed.down]
  constructor
  · rintro ⟨k,⟨ne,ne',m⟩,eq⟩
    obtain ⟨r,_,rfl⟩:=List.mem_map.mp m
    unfold root at *
    omega
  rintro ⟨a,l,r⟩
  refine ⟨root J.u (i/2-ParityPriceDigits.count J.u),⟨?_,?_,root_mem (by omega)⟩,?_⟩ <;> unfold root <;> omega

def color (J : Job F P) (i : Nat) : Tags :=
  let t := decide (i<span J.u) && rootBit J i
  ⟨t,!t,t⟩

theorem source (v : PortWeighted.Started T program J Y) :
    ∀i∈(initialSheet T J.sc J.u Y).line.desk.shelf.axes,
      color J i=read (initialSheet T J.sc J.u Y).line.desk.s i := by
  have p:=WordRelative.Source.initialReady v
  intro i mi
  have on: i<span J.u:=by
    have h := (WordOrbit.Stamp.full p.1).mem_iff.mp mi
    change i∈ParityBud.ends (graph J.u) ++ (@List.nil Nat) at h
    simpa [graph,PortController.fullLabels J.u J.even] using h
  change color J i=read (PortLaunch.load J.u J.sc Y) i
  unfold color Color.read PortLaunch.load PortLaunch.launchFrame
  simp [PortLaunch.exactBid v.fresh.signed,exactBit J on,on]

#print axioms source
end Start
end Tint
end WordRAM.Native.Low32.Chrono
