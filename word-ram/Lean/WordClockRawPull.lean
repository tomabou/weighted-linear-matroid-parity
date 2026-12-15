import WordClockTemplateCount
namespace WordAudit.Clock.Raw
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


variable {xs:List Nat} {mark addr value:Nat→Nat} {p q low cap key:Nat} {packed:Bool}
set_option linter.unusedSimpArgs false

def stride (packed:Bool):=if packed then 3 else 1
def enough (mark:Nat→Nat) (lane:Bool) (i:Nat):=
  if lane then decide (2<mark i) else decide (0<mark i ∧ mark i≤2)
def walk (lane:Bool) (mark:Nat→Nat) (xs:List Nat):=xs.filter (enough mark lane)
def upto (p:Nat) (packed:Bool) (ys:List Nat):=p+stride packed*ys.length
def At (s:Slots) (p:Nat) (packed:Bool) (h v a:Nat):Prop:=
    if packed then s p=h ∧ s (p+1)=v ∧ s (p+2)=a else s p=v
def Rows (s:Slots) (p:Nat) (packed:Bool) (h v:Nat→Nat) (a:Nat) (xs:List Nat):Prop:=
    ∀j i,xs[j]?=some i → At s (p+stride packed*j) packed (h i) (v i) a
def Table (s:Slots) (p low:Nat) (xs:List Nat) (h v mark:Nat→Nat):Prop:=
    ∀j i,xs[j]?=some i → 24<p+j ∧ p+j<low ∧ s (p+j)=h i ∧
      24<h i ∧ h i+2<low ∧ s (h i+1)=mark i ∧
      24<s (h i+2) ∧ s (h i+2)+1<low ∧ s (s (h i+2)+1)=v i

def pickup:=read 11 7 ⋈ₛ copy 14 11 ⋈ₛ inc 14 ⋈ₛ read 12 14 ⋈ₛ inc 14 ⋈ₛ read 14 14 ⋈ₛ
    inc 14 ⋈ₛ read 10 14
def send:=emitAt 9 10 ⋈ₛ inc 9
def save:=emitAt 9 11 ⋈ₛ inc 9 ⋈ₛ emitAt 9 10 ⋈ₛ inc 9 ⋈ₛ emitAt 9 13 ⋈ₛ inc 9
def record (packed:Bool):=if packed then save else send
def skip:=copy 9 9
def choose (lane packed:Bool):=
  if lane then Plot.test 12 15 skip (record packed)
  else Plot.test 12 15 (.test 12 2 skip (record packed)) skip
def part (lane packed:Bool):=pickup ⋈ₛ choose lane packed ⋈ₛ inc 7
def scan (lane packed:Bool):=Plot.loop 7 8 (part lane packed)
def fresh (i:Nat):=i≠7 ∧ i≠9 ∧ i≠10 ∧ i≠11 ∧ i≠12 ∧ i≠14

theorem readSlot (s:Slots) (a:24<s (s 7)) (m:24<s (s (s 7)+2)):
    ∃t,Paint pickup s t 8 ∧ t 11=s (s 7) ∧ t 12=s (s (s 7)+1) ∧ t 10=s (s (s (s 7)+2)+1) ∧
    ∀i,i≠10 → i≠11 → i≠12 → i≠14 → t i=s i:=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 11) (.ptr 7))) (Draw.join (Draw.op _ (.mov (.reg 14) (.reg 11))) (Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.mov (.reg 12) (.ptr 14))) (Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.mov (.reg 14) (.ptr 14))) (Draw.join (Draw.op _ (.inc 14)) (Draw.op _ (.mov (.reg 10) (.ptr 14))))))))),by decide⟩,?_,?_,?_,?_⟩
  all_goals simp [action,result,Foreign.Weave.target,port,write,Nat.add_assoc,
    show s (s 7)+1≠10 by omega,
    show s (s 7)+1≠11 by omega,
    show s (s 7)+1≠12 by omega,
    show s (s 7)+1≠14 by omega,
    show s (s 7)+2≠10 by omega,
    show s (s 7)+2≠11 by omega,
    show s (s 7)+2≠12 by omega,
    show s (s 7)+2≠14 by omega,
    show s (s (s 7)+2)+1≠10 by omega,
    show s (s (s 7)+2)+1≠11 by omega,
    show s (s (s 7)+2)+1≠12 by omega,
    show s (s (s 7)+2)+1≠14 by omega]
  intro i z e r g;simp [z,e,r,g]

theorem writeSlot (s:Slots) (packed:Bool) (low:24<s 9):
    ∃t,Paint (record packed) s t 6 ∧ t 9=s 9+stride packed ∧
      At t (s 9) packed (s 11) (s 10) (s 13) ∧
      ∀i,i≠9 → (i<s 9 ∨ s 9+stride packed≤i) → t i=s i:=by
  cases packed
  · refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.ptr 9) (.reg 10))) (Draw.op _ (.inc 9)),by decide⟩,?_,?_,?_⟩
    all_goals simp [action,result,Foreign.Weave.target,port,write,At,stride,show 9≠s 9 by omega, show s 9≠9 by omega]
    intro i g e;simp [g,show i≠s 9 by omega]
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.ptr 9) (.reg 11))) (Draw.join (Draw.op _ (.inc 9)) (Draw.join (Draw.op _ (.mov (.ptr 9) (.reg 10))) (Draw.join (Draw.op _ (.inc 9)) (Draw.join (Draw.op _ (.mov (.ptr 9) (.reg 13))) (Draw.op _ (.inc 9)))))),by decide⟩,?_,?_,?_⟩
  all_goals simp [action,result,Foreign.Weave.target,port,write,At,stride,Nat.add_assoc,
    show 9≠s 9 by omega,
    show 10≠s 9 by omega,
    show 11≠s 9 by omega,
    show 13≠s 9 by omega,
    show 9≠s 9+1 by omega,
    show 10≠s 9+1 by omega,
    show 11≠s 9+1 by omega,
    show 13≠s 9+1 by omega,
    show 9≠s 9+2 by omega,
    show 10≠s 9+2 by omega,
    show 11≠s 9+2 by omega,
    show 13≠s 9+2 by omega,
    show s 9≠9 by omega,show s 9+1≠9 by omega,show s 9+2≠9 by omega]
  intro i g e;simp [g,show i≠s 9 by omega,show i≠s 9+1 by omega,show i≠s 9+2 by omega]

theorem pass (s:Slots):Paint skip s s 1:=by
  have h:=Paint.act s (.mov (.reg 9) (.reg 9))
  have eq:action s (.mov (.reg 9) (.reg 9))=s:=by
    funext i;by_cases l:i=9<;>simp [action,result,Foreign.Weave.target,port,write,l]
  rw [eq] at h;exact h
#print axioms writeSlot
end WordAudit.Clock.Raw
