import WordClockTemplateAddresses
import WordClockTemplateRegister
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


def paintNode := stamp 20 13 5 6 12 ⋈ₛ stamp 16 20 7 14 10 ⋈ₛ stamp 17 20 20 14 11
def push:=Foreign.Weave.dec 14 ⋈ₛ derive ⋈ₛ paintNode ⋈ₛ copy 20 5 ⋈ₛ copy 21 16

def far (s:Slots) (i:Nat):Prop:=
    (i<s 20 ∨ s 20+4≤i) ∧ (i<s 16 ∨ s 16+4≤i) ∧ (i<s 17 ∨ s 17+4≤i)

structure Set (s t:Slots):Prop where
  node:Block t (s 20) (s 13) (s 5) (s 6) (s 12)
  left:Block t (s 16) (s 20) (s 7) (s 14) (s 10)
  right:Block t (s 17) (s 20) (s 20) (s 14) (s 11)
  keep:∀i,i≠19 → far s i → t i=s i

theorem stamped (s:Slots) (lo:33<s 20) (ord:s 20+4≤s 16) (lt:s 16+4≤s 17):
    ∃t,Paint paintNode s t 24 ∧ Set s t:=by
  obtain ⟨a,f,n,m⟩:=emitFour s 20 13 5 6 12 lo (by unfold Slot;decide) (by unfold Slot;decide) (by unfold Slot;decide) (by unfold Slot;decide)
  have same (i:Nat) (l:i<19 ∨ i=20):a i=s i:=m i (by omega) (by omega)
  obtain ⟨b,g,left,w⟩:=emitFour a 16 20 7 14 10 (by rw [same 16 (by decide)];omega)
    (by unfold Slot;decide) (by unfold Slot;decide) (by unfold Slot;decide) (by unfold Slot;decide)
  rw [same 16 (by decide)] at w left
  rw [same 20 (by decide),same 7 (by decide),same 14 (by decide),same 10 (by decide)] at left
  have fixed (i:Nat) (l:i<19 ∨ i=20):b i=s i:=(w i (by omega) (by omega)).trans (same _ l)
  obtain ⟨t,h,right,e⟩:=emitFour b 17 20 20 14 11 (by rw [fixed 17 (by decide)];omega)
    (by unfold Slot;decide) (by unfold Slot;decide) (by unfold Slot;decide) (by unfold Slot;decide)
  rw [fixed 17 (by decide)] at e right
  rw [fixed 20 (by decide),fixed 14 (by decide),fixed 11 (by decide)] at right
  have n' (i:Nat) (r:s 20≤i) (k:i<s 20+4):t i=a i:=
    (e i (by omega) (by omega)).trans (w i (by omega) (by omega))
  refine ⟨t,f.join (g.join h),⟨?_,?_,right,?_⟩⟩
  · obtain ⟨one,two,three,four⟩:=n
    constructor <;> rw [n' _ (by omega) (by omega)] <;>assumption
  · obtain ⟨one,two,three,four⟩:=left
    constructor <;> rw [e _ (by omega) (by omega)] <;>assumption
  intro i hk y
  rw [e i hk y.2.2,w i hk y.2.1,m i hk y.1]

def rightAt (p d:Nat):=p+9*2^d
def firstAt (p d:Nat):=link d p (rightAt p d)
def away (p q d i:Nat):Prop:=
    (i<p ∨ p+4≤i) ∧ (i<q+4 ∨ q+8≤i) ∧ (i<rightAt q d ∨ rightAt q d+4≤i)
def shielded (i:Nat):Prop:=i<4 ∨ 21<i ∧ i≠32 ∧ i≠33
structure Sent (s t:Slots) (p q parent next d items:Nat):Prop where
  node:Block t p next (p+4) (rightAt p d) parent
  left:Block t (q+4) p (firstAt p d) d (items/2)
  right:Block t (rightAt q d) p p d (items-items/2)
  cell:t 20=p+4
  row:t 21=q+4
  keep:∀i,shielded i → away p q d i → t i=s i

theorem execute (s t:Slots) (h:Begin s t)
    (lo:33<s 20) (ord:s 20≤s 21) (zero:s 2=0) (e:s (s 21+2)=d+1):
    ∃u,Paint push t u (108*2^d+22*d+8*s (s 21+3)+64) ∧
       Sent s u (s 20) (s 21) (s (s 21)) (s (s 21+1)) d (s (s 21+3)):=by
  let v:=write t 14 (t 14-1)
  have de:Paint (Foreign.Weave.dec 14) t v 1:=.act _ _
  have fix (i:Nat) (m:i<4 ∨ 19≤i ∧ i≠32 ∧ i≠33):v i=s i:=by
    simp [v,write,show i≠14 by omega,h.keep i (by omega)]
  have v14:v 14=d:=by simp [v,write,h.depth,e]
  have v15:v 15=s (s 21+3):=h.items
  obtain ⟨a,r,ad⟩:=computed v ((fix 2 (by decide)).trans zero)
  have afix (i:Nat) (m:i<4 ∨ 19≤i ∧ i≠32 ∧ i≠33):a i=s i:=
    (ad.keep i (by omega)).trans (fix i m)
  have a5:a 5=s 20+4:=(ad.keep _ (by decide)).trans h.cell
  have a12:a 12=s (s 21):=(ad.keep _ (by decide)).trans h.parent
  have a13:a 13=s (s 21+1):=(ad.keep _ (by decide)).trans h.next
  have a14:a 14=d:=(ad.keep _ (by decide)).trans v14
  have a16:a 16=s 21+4:=(ad.keep _ (by decide)).trans h.row
  have a17:a 17=rightAt (s 21) d:=by rw [ad.extra,fix _ (by decide),v14];rfl
  have a20:a 20=s 20:=afix _ (by decide)
  have g:9≤9*2^d:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  obtain ⟨b,m,a',l,z,k⟩:=stamped a (by omega) (by omega) (by unfold rightAt at a17;omega)
  have b5:b 5=s 20+4:=(k _ (by decide) (by unfold far;unfold rightAt at a17;omega)).trans a5
  have b16:b 16=s 21+4:=(k _ (by decide) (by unfold far;unfold rightAt at a17;omega)).trans a16
  let u:=write (write b 20 (b 5)) 21 (b 16)
  have cp:Paint (copy 20 5 ⋈ₛ copy 21 16) b u 2:=.join (.act _ _) (.act _ _)
  have eq (i:Nat) (hi:i≠20) (hi':i≠21):u i=b i:=by simp [u,write,hi,hi']
  have lift (p e f g h:Nat) (o:33<p) (block:Block b p e f g h):Block u p e f g h:=by
    obtain ⟨one,two,three,four⟩:=block
    constructor <;>rw [eq _ (by omega) (by omega)] <;>assumption
  rw [v14,v15] at r
  rw [a20,a13,a5,ad.right,fix _ (by decide),v14,a12] at a'
  rw [a16,a20,ad.go,v14,fix _ (by decide),a14,ad.left,v15] at l
  rw [a17,a20,a14,ad.rest,v15] at z
  refine ⟨u,(de.join (r.join (m.join cp))).le (by omega),
      ⟨lift _ _ _ _ _ lo a',lift _ _ _ _ _ (by omega) l,lift _ _ _ _ _ (by unfold rightAt;omega) z,
        b5,b16,?_⟩⟩
  intro i hi off
  unfold shielded at hi
  unfold away at off
  rw [eq _ (by omega) (by omega),k _ (by omega) (by unfold far; rw [a20,a16,a17];omega),
      afix _ (by omega)]

#print axioms execute
end WordAudit.Clock.Template
