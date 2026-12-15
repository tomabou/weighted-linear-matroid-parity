import WordLowWriteRaw
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

structure Metadata (J : Job F P) (h : Mem b) : Prop where
  coord : ∀ i<span J.u,get h .gram 5 (i+1) 0 = ((i/2:Nat):Int)
  buddy : ∀ i<span J.u,get h .gram 5 (i+1) 1 = gate J i
  direct : ∀ i<span J.u,get h .gram 5 (i+1) 2 = base J i
  indirect : ∀ i<span J.u,get h .gram 5 (i+1) 3 = edge J i
  swing : ∀ i<span J.u,get h .gram 5 (i+1) 4 = delta J i
  line : get h .gram 6 0 0=J.d.line
  top : get h .gram 6 0 1=up J
  mate : get h .gram 6 0 2=down J

def field (k : Nat) : Expr := .load .gram (lit 5) (.reg .old) (lit k)
def shared (k : Nat) : Expr := .load .gram (lit 6) .zero (lit k)
def point (e : Expr) : Expr :=
  .test (.add (.reg .dig) (.mul (.reg .scale) e)) (.reg .labels) .zero
def stamp : Expr :=
  .add (.add (.mul (lit 2) (point (shared 0))) (.mul (.reg .scale) (point (shared 1))))
    (.mul (.reg .scale) (point (shared 2)))
def entry : Expr :=
  .test (.reg .old) .zero
    (.add (.add (.mul (field 2) (point (field 0))) (.mul (field 3) (point (field 1))))
        (.mul (field 4) stamp))
def limbAt (J : Job F P) : Nat→Nat→Int
  | 0 => fun _=>0
  | i+1 => result J i

theorem field_read (c : Const ρ) (p : Stable old h) (ix : atReg ρ .old i) (l : k≤33)
    (eq : get old .gram 5 i k=v) :
    Eval h ρ (field k) v (14+2*k) := by
  rw [←eq,←p.plane 5 (c.space.down (by decide)) (by decide)]
  have digit := c.literal (h:=h) k (by omega)
  rw [Int.natAbs_natCast] at digit
  rw [show 14+2*k=11+1+(1+2*k)+1 by omega]
  exact .load (c.literal 5 (by decide)) (var_read ix) digit

theorem shared_read (c : Const ρ) (p : Stable old h) (l : k≤33)
    (eq : get old .gram 6 0 k=v) :
    Eval h ρ (shared k) v (16+2*k) := by
  rw [←eq,←p.plane 6 (c.space.down (by decide)) (by decide)]
  have digit := c.literal (h:=h) k (by omega)
  rw [Int.natAbs_natCast] at digit
  rw [show 16+2*k=13+1+(1+2*k)+1 by omega]
  exact .load (c.literal 6 (by decide)) zero_read digit

theorem fits_get {z : Nat} (eq : get old .gram n i k=z) : Small b z := by
  have q : Fits b (get old .gram n i k) := (old .gram (idx b n) (idx b i) (idx b k)).property
  rw [eq] at q;unfold Small Fits at *;omega

theorem point_read {e : Expr} (c : Const ρ) (ix : atReg ρ .dig k) (sm : Small b i)
    (a : Eval h ρ e i t) :
    Eval h ρ (point e) (unit i k) (t+6) := by
  have dk := ix.small
  unfold Small at sm dk
  have u := Eval.mul (var_read c.neg) a (by unfold Fits;omega)
  have q := Eval.add (var_read ix) u (by unfold Fits;omega)
  unfold unit
  rw [show t+6=1+(1+t+1)+1+1+1 by omega]
  split
  · rw [show (k:Int) + -1*i=0 by omega] at q;exact .yes (q:=1) q (var_read c.one)
  exact .no (q:=1) q (by omega) .zero

theorem stamp_read (c : Const ρ) (p : Stable old h) (ix : atReg ρ .dig k) (d : Metadata J old) :
    Eval h ρ stamp (bid J k) 84 := by
  have a := point_read c ix (fits_get d.line) (shared_read c p (by decide) d.line)
  have y := point_read c ix (fits_get d.top) (shared_read c p (by decide) d.top)
  have z := point_read c ix (fits_get d.mate) (shared_read c p (by decide) d.mate)
  unfold bid
  rw [show (2*unit J.d.line k - unit (up J) k - unit (down J) k)=
      (2*unit J.d.line k + -1*unit (up J) k + -1*unit (down J) k) by omega]
  exact .add (.add (.mul (c.literal 2 (by decide)) a (c.fits (by unfold unit;split <;>omega)))
    (.mul (var_read c.neg) y (c.fits (by unfold unit;split <;> omega)))
      (c.fits (by unfold unit;repeat' first|split|omega)))
    (.mul (var_read c.neg) z (c.fits (by unfold unit;split <;>omega)))
      (c.fits (by unfold unit;repeat' first|split|omega))

theorem Metadata.exact (d : Metadata J old) :
    Exact entry old (grand J.u) (span J.u) (limbAt J) 193 := by
  constructor
  · intro h ρ i k p c ix atK lt _
    cases i with
    | zero => exact ⟨3,.yes (var_read ix) .zero,by decide⟩
    | succ i =>
      have m : i<span J.u := lt
      have a := point_read c atK (fits_get (d.coord i m)) (field_read c p ix (by decide) (d.coord i m))
      have b := point_read c atK (fits_get (d.buddy i m)) (field_read c p ix (by decide) (d.buddy i m))
      have z := stamp_read c p atK d
      have := small J i
      have u := Eval.mul (field_read c p ix (by decide) (d.direct i m)) a (c.fits (by unfold unit;split <;>omega))
      have v := Eval.mul (field_read c p ix (by decide) (d.indirect i m)) b (c.fits (by unfold unit;split <;>omega))
      have w := Eval.add u v (c.fits (by unfold unit;split <;>split <;>omega))
      have g := Eval.mul (field_read c p ix (by decide) (d.swing i m)) z (c.fits (by
        have t : -2≤bid J k ∧ bid J k≤2 := by unfold bid unit;repeat' first|split|omega
        have ds : delta J i= -1 ∨ delta J i=0 ∨ delta J i=1 := by omega
        rcases ds with e|e|e <;>rw [e] <;>omega))
      have q := Eval.add w g (c.fits (by have := resultSmall J i k;unfold result at this;omega))
      exact ⟨_,.no (var_read ix) (by omega) q,by decide⟩
  intro i _ k _
  cases i with
  | zero => simp [limbAt]
  | succ i => simp only [limbAt];have := resultSmall J i k;omega

def tariff (n : Nat) := 5+(7+200*(n+1))*(2*n+1)

theorem install {prog : PortChart.Cmd} (v : PortWeighted.Started T prog J y)
    (index : Metadata J file.main) (header : Header file.env (grand J.u) (span J.u))
    (size : span J.u<r)
    (inst : fetch code σ=.execute false (draw entry)) :
    ∃ h fee, Run C I code ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩) fee ∧
      Stable file.main h ∧ InputAt J.sc (grand J.u) (Source.initialSheet T J.sc J.u y) h (fun i=>i+1) r 0 ∧
      fee≤tariff (grand J.u) := by
  obtain ⟨h,q,ev,p,data,le⟩ := index.exact.execute header
  refine ⟨h,q+1,.one ?_,p,⟨?_,by
    exact ⟨by omega,⟨_,data 0 (Nat.zero_le _),Reopen.Gauge.Word.Shadow.zero _ _⟩⟩⟩,?_⟩
  · unfold Tick;rw [inst];exact .execute ev
  · intro i mi
    have on := List.mem_range.mp ((PortLaunch.launchedAxes v).2.mem_iff.mpr mi)
    refine ⟨by omega,?_⟩
    change Has J.sc h _ (i+1) (PortLaunch.read J.u y i)
    rw [PortLaunch.readExact v.fresh.signed on]
    exact ⟨_,data (i+1) on,shadow on⟩
  unfold tariff
  rw [←totalColumns J.u J.even,show 193+7=200 from rfl] at le
  omega

#print axioms install
end Seed
end WordRAM.Native.Low32
