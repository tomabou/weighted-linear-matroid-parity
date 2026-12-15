import WordClockRestartCold
import WordGaugeDirectPosition
namespace WordAudit.Clock.Agenda.Send.High.Grid
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordBootWiredImage (clockStart computed_append contactStart meeting)
open WordRAM.FieldCPU.Repair.Reseat (At recovery)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
open RollKernel (Recipe)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000
variable {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (g:Design)
open WordRAM.FieldCPU.Repair.Reseat
variable (sweep schedule:Nat→List Code)

def sweepPc := coldPC a g+(g.init.length+1)
def meterPc := Large.after a.tab (sweepPc a g+(sweep (sweepPc a g)).length+5)+83+33
def trialPc := meterPc a g sweep+(schedule (meterPc a g sweep)).length
def selectedPc := Repair.Reseat.returnPc a (trialPc a g sweep schedule+9)+2
def extraPc := selectedPc a g sweep schedule+16+35+551

variable (post:Nat→Nat→List Code)

def headPc :=
  let p:=extraPc a g sweep schedule
  p+(post p 0).length

def early :=
  g.init++[Code.ordinary (.jump (headPc a g sweep schedule post))]
def prepared :=
  let ret:=headPc a g sweep schedule post
  let prior:=sweepPc a g
  let dst:=selectedPc a g sweep schedule
  { g with
    init:=early a g sweep schedule post++sweep prior
    resume:=coldPC a g
    seedPc:=prior
    middle:=schedule (meterPc a g sweep)
    through:=Origin.upgrade++(Campus.exit a dst++post (extraPc a g sweep schedule) ret) }
def prepare := relocate a (prepared a g sweep schedule post)

def clockBefore :=
  clockStart a g.ex (coldPC a g) g.halt
    (early a g sweep schedule post++sweep (sweepPc a g))

theorem seedAt :
    sweepPc a g=(clockStart a g.ex (coldPC a g) g.halt (early a g sweep schedule post)).length:=by
  rw [coldSize,early,List.length_append,List.length_singleton]
  rfl

theorem meterNow :
    meterPc a g sweep=Large.start a.tab (clockBefore a g sweep schedule post)+33:=by
  unfold Large.start clockBefore
  rw [Large.headLen,coldSize,List.length_append]
  have e : coldPC a g + (early a g sweep schedule post).length=sweepPc a g:=by
    rw [early,List.length_append,List.length_singleton]
    rfl
  rw [←Nat.add_assoc (coldPC a g),e]
  rfl

def fixedPost :=
  let p:=extraPc a g sweep schedule
  (post p (headPc a g sweep schedule post)).length=(post p 0).length

theorem installedHead (fixed:fixedPost a g sweep schedule post):
    loopHead a (prepare a g sweep schedule post)=headPc a g sweep schedule post:=by
  let p:=extraPc a g sweep schedule
  have h:=(calendarPos (g.d) 0 0 0 (sweepPc a g) g.alt
    (post p (headPc a g sweep schedule post)) []
    (middle:=schedule (meterPc a g sweep))
    (meterNow a g sweep schedule post) rfl rfl).1
  exact h.trans (congrArg (p+·) fixed)

theorem installedFront :
    ∃p t:List Code,p.length=(prepare a g sweep schedule post).dest ∧
      binary a (prepare a g sweep schedule post)=
        Restart.rearm a.tab p (loopHead a (prepare a g sweep schedule post))++t:=
  relocatedFront a (prepared a g sweep schedule post)

theorem early_eq (fixed:fixedPost a g sweep schedule post):
    early a g sweep schedule post=g.init++[.ordinary (.jump (loopHead a (prepare a g sweep schedule post)))]:=by
  rw [installedHead a g sweep schedule post fixed]
  rfl

theorem installedCold (fixed:fixedPost a g sweep schedule post):
    let h:=prepare a g sweep schedule post
    ∃t:List Code,binary a h=WordBootComputed.program a g.ex (coldPC a g) g.halt
      (g.init++(.ordinary (.jump (loopHead a h)))::t):=by
  obtain ⟨t,r⟩:=coldProgram a (prepare a g sweep schedule post)
  change binary a (prepare a g sweep schedule post)=
    WordBootComputed.program a g.ex (coldPC a g) g.halt
      ((early a g sweep schedule post++sweep (sweepPc a g))++t) at r
  rw [early_eq a g sweep schedule post fixed,List.append_assoc,List.append_assoc,
    List.cons_append,List.nil_append] at r
  exact ⟨_,r⟩

theorem installedStart (fixed:fixedPost a g sweep schedule post):
    let h:=prepare a g sweep schedule post
    ∃t:List Code,binary a h=WordBootComputed.program a g.ex (coldPC a g) g.halt []++g.init++
      (.ordinary (.jump (loopHead a h)))::t:=by
  obtain ⟨t,e⟩:=installedCold a g sweep schedule post fixed
  rw [coldSplit a g,←List.append_assoc] at e
  exact ⟨t,e⟩

private theorem includeJump {prog front body tail:List Code} {pc dest:Nat}
    (e:prog=front++body++(.ordinary (.jump dest))::tail) (p:pc=front.length):
    At pc (body++[.ordinary (.jump dest)]) prog:=by
  exact ⟨front,tail,p,by simp only [e,List.append_assoc,List.cons_append,List.nil_append]⟩

theorem installedAt (fixed:fixedPost a g sweep schedule post):
    let h:=prepare a g sweep schedule post
    At h.resume (g.init++[.ordinary (.jump (loopHead a h))]) (binary a h):=by
  obtain ⟨t,e⟩:=installedStart a g sweep schedule post fixed
  exact includeJump e (coldPC_eq a g (coldPC a g)).symm

theorem installedClock :
    let h:=prepare a g sweep schedule post
    let prior:=sweepPc a g
    let dst:=selectedPc a g sweep schedule
    ∃t:List Code,binary a h=assembledClock a g.d g.ex (coldPC a g) g.halt g.alt
      (routePC a h) h.dest (risePC a h) prior
      (early a g sweep schedule post++sweep prior) (schedule (meterPc a g sweep))
      (Origin.upgrade++(Campus.exit a dst++post (extraPc a g sweep schedule)
        (headPc a g sweep schedule post))) t:=
  (mount (a:=a) (c:=prepare a g sweep schedule post)
    (b:=(binary a (prepare a g sweep schedule post)).length) rfl Nat.lt_two_pow_self).clock

def loadAt (cold:Nat→List Code):Design:={g with init:=cold (coldPC a g)}

theorem loadPC (cold:Nat→List Code) : coldPC a (loadAt a g cold)=coldPC a g:=rfl

theorem loaded (cold:Nat→List Code) (fixed:fixedPost a (loadAt a g cold) sweep schedule post):
    let h:=prepare a (loadAt a g cold) sweep schedule post
    ∃t:List Code,binary a h=WordBootComputed.program a g.ex (coldPC a g) g.halt
      (cold (coldPC a g)++(.ordinary (.jump (loopHead a h)))::t):=
  installedCold a (loadAt a g cold) sweep schedule post fixed

#print axioms installedHead
#print axioms installedClock
#print axioms installedStart
#print axioms installedAt
#print axioms loaded
end WordAudit.Clock.Agenda.Send.High.Grid
