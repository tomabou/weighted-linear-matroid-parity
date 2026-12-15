import WordCPUGridProgram
import WordCPUInitialLoad
import WordClockRestartSetup
import WordGaugePulseCost
import WordTurnCover
import WordGaugePulseRise

namespace WordAudit.Clock.Agenda.Send.High.Grid
open Lean.Grind WordRAM Ordinary Native ParityCode PortChart.Exit.RoundState.Rotor
open FieldCPU (env)
open RollKernel (Recipe)
open PortController (grand)
open PortBill (physical)
open StencilStartup (directory)
open WordRelative.Source (Good boot seed)
open WordRAM.Native.PhaseProgram (water water_seed)
open WordRAM.FieldCPU.ContactSeed.Invoice (advanceConst phasePadPoly phaseBound coldBill)
open WordRAM.FieldCPU.Cold (setupCode coldLargeAt)
open WordBootComputedBudget (launchRoom seedCoef seedReady launchCap)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
attribute [local irreducible] WordBootComputed.program
set_option maxRecDepth 15500

variable {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (g:Design)
  (sweep schedule:Nat→List Code) (post:Nat→Nat→List Code)

def loadedSeed := loadAt a g (setupCode a.tab)
def compiled := prepare a (loadedSeed a g) sweep schedule post
def coldTail :=
  (binary a (compiled a g sweep schedule post)).drop (coldPC a g)

theorem coldTail_shape (h : fixedPost a (loadedSeed a g) sweep schedule post) :
    ∃tail,coldTail a g sweep schedule post =
      setupCode a.tab (coldPC a g)++(.ordinary (.jump (loopHead a (compiled a g sweep schedule post))))::tail := by
  obtain ⟨t,e⟩:=loaded a g sweep schedule post (setupCode a.tab) h
  let front₀ := WordBootComputed.program a g.ex (coldPC a g) g.halt []
  have len:front₀.length=coldPC a g:=coldPC_eq a g _
  have e₀:binary a (compiled a g sweep schedule post)=
      front₀++(setupCode a.tab (coldPC a g)++(.ordinary (.jump (loopHead a (compiled a g sweep schedule post))))::t):=by
    exact e.trans (coldSplit a g _ _)
  exact ⟨t,by unfold coldTail;rw [e₀,←len,List.drop_left]⟩

theorem cold_end (h : fixedPost a (loadedSeed a g) sweep schedule post) :
    binary a (compiled a g sweep schedule post) =
    WordBootComputed.program a g.ex (coldPC a g) g.halt (coldTail a g sweep schedule post) := by
  obtain ⟨t,e⟩:=loaded a g sweep schedule post (setupCode a.tab) h
  let front₀ := WordBootComputed.program a g.ex (coldPC a g) g.halt []
  have len:front₀.length=coldPC a g:=coldPC_eq a g _
  have e₀:binary a (compiled a g sweep schedule post)=
      front₀++(setupCode a.tab (coldPC a g)++(.ordinary (.jump (loopHead a (compiled a g sweep schedule post))))::t):=by
    exact e.trans (coldSplit a g _ _)
  have form:coldTail a g sweep schedule post =
      setupCode a.tab (coldPC a g)++(.ordinary (.jump (loopHead a (compiled a g sweep schedule post))))::t := by
    unfold coldTail
    rw [e₀,←len,List.drop_left]
  rw [form];exact e

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : ParityCode.Input F P} {sc : Scalars P}

def readyRoom (u : ParityCode.Input F P) :=
  launchRoom a g.ex (coldPC a g) g.halt (coldTail a g sweep schedule post) u

def advanceRoom (u : ParityCode.Input F P) (A : Nat) :=
  advanceConst a g.d A 2 (binary a (compiled a g sweep schedule post)).length*(u.n+2)^5

def wordPad (A : Nat) :=
  max 5001 (phasePadPoly a g.d A (binary a (compiled a g sweep schedule post)).length
    (seedCoef a g.ex (coldPC a g) g.halt (coldTail a g sweep schedule post)))

def bitWidth (A n : Nat) :=
  WordBootComputedArm.compatibleBits a g.ex (coldPC a g) g.halt
    (coldTail a g sweep schedule post) g.d n (wordPad a g sweep schedule post A)

theorem preparedPlacement (legal : u.Legal) (A : Nat) :
    Placement (sc:=sc) a (compiled a g sweep schedule post) (bitWidth a g sweep schedule post A u.n) u A
      (directory a.tab u.n+physical u.n*physical u.n) (readyRoom a g sweep schedule post u)
      (advanceRoom a g sweep schedule post u A) := by
  refine ⟨installedFront a (loadedSeed a g) sweep schedule post,hookBound _ _,Nat.le_refl _,?_,?_⟩
  · intro n
    exact FieldCPU.ContactSeed.Invoice.phaseBound a g.d A _ legal n
  intro c en
  exact WordBootComputedArm.pairedWater a g.ex (coldPC a g) g.halt
    (coldTail a g sweep schedule post) g.d A _ legal.2.1
      (WordBootComputedBudget.launchCap _ _ _ _ _ legal) (by decide) (le_max_right _ _)


theorem roomLift (A n : Nat) :
    WordGlobalWidth.bits (wordPad a g sweep schedule post A) g.d n ≤
      bitWidth a g sweep schedule post A n := by
  unfold bitWidth WordBootComputedArm.compatibleBits WordBootComputedArm.bits WordGlobalWidth.bits
  omega

theorem coldShape {k : Nat} (a:Recipe .rect (2*k) (4*k+1)) (ex:WordRAM.FieldCPU.Joined.Exits)
    (resume stop ret d m g padding : Nat) (tail prog back : List Code)
    {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (A : Nat→Nat→F) (w : Nat→Int)
    (legal : (integerInput m g A w).Legal) (even : m%2=0) (large : 4≤m)
    (bounded : ∀i<g,(w i).natAbs≤(2*g+2)^d)
    (resumeLength : (WordBootComputed.program a ex resume stop []).length=resume)
    (coldWords : Nat)
    (im : prog=WordBootComputed.program a ex resume stop back)
    (more : back=setupCode a.tab resume++(.ordinary (.jump ret))::tail) :
    let u:=integerInput m g A w
    let W:=(u.n+2)^d
    let b:=WordBootComputedArm.compatibleBits a ex resume stop back d u.n padding
    let C:=finiteCodec F
    let I:=rom b C u w
    let lim:=launchRoom a ex resume stop back u
    ret≤prog.length → Small b lim → Small coldWords 5000 → WordGlobalWidth.bits coldWords d u.n≤b →
    ∀ok:Good a.tab rational u (boot a.tab rational u),
      ∃s p j,Run C I prog (cold C I) (.step s) p ∧
        p≤coldBill a.tab u ∧ j≤46*grand u+2 ∧
        WordAudit.Clock.Agenda.Send.High.Arrival C prog a.tab rational u ret (WordRenewRoom.cap u W) (WordRelative.Source.seed ok).x s j lim
          (directory a.tab u.n+physical u.n*physical u.n) := by
  subst prog
  subst back
  exact coldLargeAt a ex resume stop ret d m g padding tail A w legal even large bounded resumeLength coldWords

/-- Connect the exact prepared image to the full native driver and its initial
large-rank loading. All RAM operations are furnished by the mounted program.
Only the actual quiet/clock program receipt remains a separate interface. -/
theorem largeProgram
    (fixed : fixedPost a (loadedSeed a g) sweep schedule post)
    (A0 m g0 : Nat) {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (M : Nat→Nat→F) (w : Nat→Int) (kpos:0<k)
    (big : 4≤m) (even : m%2=0)
    (legal : (integerInput m g0 M w).Legal)
    (bounded : ∀i<g0,(w i).natAbs≤(2*g0+2)^g.d) :
    let p:=compiled a g sweep schedule post
    let u:=integerInput m g0 M w
    let b:=bitWidth a g sweep schedule post A0 u.n
    let C:=finiteCodec F
    let I:=rom b C u w
    let W:=(u.n+2)^g.d
    let D:=directory a.tab u.n+physical u.n*physical u.n
    QuietOnly a C I.weights (binary a p) rational u (loopHead a p) (WordRenewRoom.cap u W)
      (High.premium a u.n A0) D (High.reserveAt a u) (High.serviceAt a u) (High.bankAt a u) →
    ∃ L:WholeProgram a.tab C I (binary a p) rational u (billed a p u A0),
      ∀ ok:Good a.tab rational u (boot a.tab rational u),
        ∃s j,Run C I (binary a p) (cold C I) (.step s) j ∧ L.input (WordRelative.Source.seed ok).x s ∧
          j+L.credit (WordRelative.Source.seed ok).x≤coldBill a.tab u := by
  intro p u b C I W D quiet
  let A:=readyRoom a g sweep schedule post u
  let add:=advanceRoom a g sweep schedule post u A0
  let pad:=wordPad a g sweep schedule post A0
  let back:=coldTail a g sweep schedule post
  have shape:=coldTail_shape a g sweep schedule post fixed
  let tail:=shape.choose
  have foot:=shape.choose_spec
  have place : Placement (sc:=rational) a p b u A0 D A add :=
    preparedPlacement a g sweep schedule post legal A0
  have lift : WordGlobalWidth.bits pad g.d u.n≤b:=roomLift a g sweep schedule post A0 u.n
  have pow : W≤(u.n+2)^g.d:=Nat.le_refl _
  have down (z:Nat) (l:z≤pad) : Small pad z := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) l)
  have base : Small pad 5000 := down 5000 ((Nat.le_succ 5000).trans (le_max_left _ _))
  have ints : WordSize.Axis.Integers rational u W := fun i hi=>
    ⟨w i,integerWeights m g0 M w i hi,bounded i hi⟩
  have allow : Allow b a.tab u W (WordRenewRoom.cap u W) := by
    have base4 : Small pad 5000 := base
    have old := Allow.physical (cold:=pad) legal pow base4 a.tab
    exact ⟨⟨WordGlobalWidth.small_up old.wide.digitSum lift,WordGlobalWidth.small_up old.wide.gramSum lift,WordGlobalWidth.small_up old.wide.quadSum lift⟩,
      WordGlobalWidth.small_up old.max lift,WordGlobalWidth.small_up old.size lift,
      WordGlobalWidth.small_up old.hard lift,WordGlobalWidth.room_up old.pair lift,old.primary⟩
  have signedRoom := WordBootComputedArm.allocatedRise legal pow base lift
  have wide : Small b (2*WordRAM.Native.Low32.Flat.Main.offset p.d u.n) :=
    WordGlobalWidth.small_up (WordRAM.Native.Low32.Flat.Main.capFits pad g.d u.n) lift
  have code := cold_end a g sweep schedule post fixed
  have numbers := seedReady a g.ex (coldPC a g) g.halt back u
  have capA : Small b A := by
    have h := WordBootComputedArm.pairedWater a g.ex (coldPC a g) g.halt back g.d A0
      (binary a p).length (rank:=u.m) (debt:=0) legal.2.1
      (launchCap a g.ex (coldPC a g) g.halt back legal) (by decide : 3≤12) (le_max_right 5001 _)
    exact h.down ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have size : Small b (binary a p).length := by
    apply capA.down
    unfold A readyRoom launchRoom
    rw [code]
    exact numbers.2.2.2.2.1.trans (Nat.le_add_right _ _)
  have mount : Mounted a p b (binary a p) := Grid.mount rfl size
  have fit := mount.fitted quiet ints allow signedRoom
    (turnCovered a legal A0) (fun d t=>replenish a d t)
  let L:=Grid.program place fit mount kpos pow wide
  refine ⟨L,?_⟩
  intro ok
  have branch := coldShape a g.ex (coldPC a g) g.halt (loopHead a p)
    g.d m g0 pad tail (binary a p) back M w legal even big bounded (coldPC_eq a g _) pad code foot place.hook capA base lift ok
  let v:=branch.choose
  let j:=branch.choose_spec.choose
  let m₁:=branch.choose_spec.choose_spec.choose
  have evidence:=branch.choose_spec.choose_spec.choose_spec
  have born : (WordRelative.Source.seed ok).x.debt u+2=u.m := ok.2.2.1
  have init : entry a p C rational u W D A add (WordRelative.Source.seed ok).x v :=
    ⟨m₁,A,evidence.2.2.2,evidence.2.2.1,(water_seed (initial:=A) (jump:=add) born).symm.le⟩
  exact ⟨v,j,evidence.1,init,evidence.2.1⟩

#print axioms largeProgram
#print axioms preparedPlacement
#print axioms cold_end
end WordAudit.Clock.Agenda.Send.High.Grid

