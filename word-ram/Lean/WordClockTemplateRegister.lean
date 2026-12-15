import WordAuditPaper
import WordAuditStroke
namespace WordAudit.Clock.Template
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


set_option linter.unusedSimpArgs false
def pull := copy 16 21 ⋈ₛ read 12 16 ⋈ₛ inc 16 ⋈ₛ read 13 16 ⋈ₛ inc 16 ⋈ₛ read 14 16 ⋈ₛ inc 16 ⋈ₛ read 15 16 ⋈ₛ inc 16 ⋈ₛ 
    copy 5 20 ⋈ₛ inc 5 ⋈ₛ inc 5 ⋈ₛ inc 5 ⋈ₛ inc 5 ⋈ₛ copy 32 5 ⋈ₛ inc 32 ⋈ₛ copy 33 16 ⋈ₛ inc 33

structure Begin (s t:Slots) : Prop where
  parent:t 12=s (s 21)
  next:t 13=s (s 21+1)
  depth:t 14=s (s 21+2)
  items:t 15=s (s 21+3)
  row:t 16=s 21+4
  cell:t 5=s 20+4
  after:t 32=s 20+5
  back:t 33=s 21+5
  keep:∀i,(i≠5 ∧ (i<12 ∨ 16<i) ∧ i≠32 ∧ i≠33)→t i=s i

theorem fetch (s:Slots) (lo:33<s 21):
    ∃t,Paint pull s t 18 ∧ Begin s t:=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 16) (.reg 21))) (Draw.join (Draw.op _ (.mov (.reg 12) (.ptr 16))) (Draw.join (Draw.op _ (.inc 16)) (Draw.join (Draw.op _ (.mov (.reg 13) (.ptr 16))) (Draw.join (Draw.op _ (.inc 16)) (Draw.join (Draw.op _ (.mov (.reg 14) (.ptr 16))) (Draw.join (Draw.op _ (.inc 16)) (Draw.join (Draw.op _ (.mov (.reg 15) (.ptr 16))) (Draw.join (Draw.op _ (.inc 16)) (Draw.join (Draw.op _ (.mov (.reg 5) (.reg 20))) (Draw.join (Draw.op _ (.inc 5)) (Draw.join (Draw.op _ (.inc 5)) (Draw.join (Draw.op _ (.inc 5)) (Draw.join (Draw.op _ (.inc 5)) (Draw.join (Draw.op _ (.mov (.reg 32) (.reg 5))) (Draw.join (Draw.op _ (.inc 32)) (Draw.join (Draw.op _ (.mov (.reg 33) (.reg 16))) (Draw.op _ (.inc 33)))))))))))))))))),by decide⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [action,Foreign.Weave.target,port,result,write,Nat.add_assoc,
    show s 21≠12 by omega,
    show s 21≠13 by omega,
    show s 21≠14 by omega,
    show s 21≠15 by omega,
    show s 21≠16 by omega,
    show s 21+1≠12 by omega,
    show s 21+1≠13 by omega,
    show s 21+1≠14 by omega,
    show s 21+1≠15 by omega,
    show s 21+1≠16 by omega,
    show s 21+2≠12 by omega,
    show s 21+2≠13 by omega,
    show s 21+2≠14 by omega,
    show s 21+2≠15 by omega,
    show s 21+2≠16 by omega,
    show s 21+3≠12 by omega,
    show s 21+3≠13 by omega,
    show s 21+3≠14 by omega,
    show s 21+3≠15 by omega,
    show s 21+3≠16 by omega]
  intro i hi z m n
  simp [hi,m,n,show i≠12 by omega,show i≠13 by omega,
    show i≠14 by omega,show i≠15 by omega,show i≠16 by omega]

def stamp (r a b c d:Nat):=
  copy 19 r ⋈ₛ emitAt 19 a ⋈ₛ inc 19 ⋈ₛ emitAt 19 b ⋈ₛ inc 19 ⋈ₛ emitAt 19 c ⋈ₛ inc 19 ⋈ₛ emitAt 19 d

def Slot (i:Nat):=i≤31 ∧ i≠19
structure Block (s:Slots) (p a b c d:Nat):Prop where
  one:s p=a
  two:s (p+1)=b
  three:s (p+2)=c
  four:s (p+3)=d

theorem emitFour (s:Slots) (r a b c d:Nat) (lo:33<s r)
    (ca:Slot a) (cb:Slot b) (cc:Slot c) (cd:Slot d):
    ∃t,Paint (stamp r a b c d) s t 8 ∧ Block t (s r) (s a) (s b) (s c) (s d) ∧
       ∀i,i≠19 → (i<s r ∨ s r+4≤i) → t i=s i:=by
  unfold Slot at ca cb cc cd
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 19) (.reg r))) (Draw.join (Draw.op _ (.mov (.ptr 19) (.reg a))) (Draw.join (Draw.op _ (.inc 19)) (Draw.join (Draw.op _ (.mov (.ptr 19) (.reg b))) (Draw.join (Draw.op _ (.inc 19)) (Draw.join (Draw.op _ (.mov (.ptr 19) (.reg c))) (Draw.join (Draw.op _ (.inc 19)) (Draw.op _ (.mov (.ptr 19) (.reg d))))))))),by decide⟩,⟨?_,?_,?_,?_⟩,?_⟩
  all_goals simp [action,Foreign.Weave.target,port,result,write,Nat.add_assoc,
    ca.2,cb.2,cc.2,cd.2,
    show 19≠s r by omega,
    show a≠s r by omega,
    show b≠s r by omega,
    show c≠s r by omega,
    show d≠s r by omega,
    show 19≠s r+1 by omega,
    show a≠s r+1 by omega,
    show b≠s r+1 by omega,
    show c≠s r+1 by omega,
    show d≠s r+1 by omega,
    show 19≠s r+2 by omega,
    show a≠s r+2 by omega,
    show b≠s r+2 by omega,
    show c≠s r+2 by omega,
    show d≠s r+2 by omega,
    show 19≠s r+3 by omega,
    show a≠s r+3 by omega,
    show b≠s r+3 by omega,
    show c≠s r+3 by omega,
    show d≠s r+3 by omega,
    show s r≠19 by omega,
    show s r≠s r+1 by omega,
    show s r≠s r+2 by omega,
    show s r≠s r+3 by omega,
    show s r+1≠19 by omega,
    show s r+1≠s r by omega,
    show s r+1≠s r+2 by omega,
    show s r+1≠s r+3 by omega,
    show s r+2≠19 by omega,
    show s r+2≠s r by omega,
    show s r+2≠s r+1 by omega,
    show s r+2≠s r+3 by omega,
    show s r+3≠19 by omega,
    show s r+3≠s r by omega,
    show s r+3≠s r+1 by omega,
    show s r+3≠s r+2 by omega]
  intro i n h
  simp [n,show i≠s r by omega,show i≠s r+1 by omega,show i≠s r+2 by omega,
    show i≠s r+3 by omega]

#print axioms fetch
#print axioms emitFour
end WordAudit.Clock.Template
