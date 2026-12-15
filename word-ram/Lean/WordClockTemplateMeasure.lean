import WordClockTemplateBack
import WordAuditScale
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


def level (k:Nat):=(2*k).log2+1
def cells (k:Nat):=9*2^(level k)-4

def initScale:=copy 15 5 ⋈ₛ inc 5 ⋈ₛ clear 18 ⋈ₛ clear 4 ⋈ₛ inc 4 ⋈ₛ
    clear 25 ⋈ₛ clear 24 ⋈ₛ inc 24 ⋈ₛ inc 24
def measure:=clear 5 ⋈ₛ times 5 18 2 ⋈ₛ initScale ⋈ₛ stretch

theorem height (pos:0<k) : 2*k<2^level k ∧ 2^level k≤4*k ∧ level k≤4*k:=by
  have a:2*k<2^level k:=Nat.lt_log2_self
  have b:2^level k≤4*k:=by
    have:=Nat.log2_self_le (show 2*k≠0 by omega)
    rw [level,Nat.pow_succ];omega
  have h:level k<2^level k:=Nat.lt_two_pow_self
  omega

theorem initial (s:Slots):
    ∃t,Paint initScale s t 9 ∧ t 15=s 5 ∧ t 5=s 5+1 ∧ t 18=0 ∧ t 4=1 ∧
      t 25=0 ∧ t 24=2 ∧ ∀i,(i<4 ∨ i=17 ∨ i=19 ∨ 25<i) → t i=s i:=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 15) (.reg 5))) (Draw.join (Draw.op _ (.inc 5)) (Draw.join (Draw.op _ (.zero 18)) (Draw.join (Draw.op _ (.zero 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.join (Draw.op _ (.zero 25)) (Draw.join (Draw.op _ (.zero 24)) (Draw.join (Draw.op _ (.inc 24)) (Draw.op _ (.inc 24))))))))),by decide⟩,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  simp [action,Foreign.Weave.target,port,write,show i≠15 by omega,show i≠5 by omega,
    show i≠18 by omega,show i≠4 by omega,show i≠25 by omega,show i≠24 by omega]

theorem extent (s:Slots) (l:s 18=k) (pos:0<k) :
    ∃t,Paint measure s t (48*k+16) ∧ t 15=2*k ∧ t 18=level k ∧ t 4=2^level k ∧
      t 25=0 ∧ t 24=2 ∧ ∀i,(i<4 ∨ i=17 ∨ i=19 ∨ 25<i) → t i=s i:=by
  let u:=write s 5 0
  have beginP:Paint (clear 5) s u 1:=.act _ _
  obtain ⟨v,m,a,r⟩:=scalar u (i:=5) (j:=18) (by decide) (by decide) (by decide) 2
  have u18:u 18=k:=l
  have u5:u 5=0:=rfl
  rw [u18] at m a
  rw [u5,Nat.zero_add] at a
  obtain ⟨w,b,p,g,h,d,n,y,t⟩:=initial v
  obtain ⟨x,f,q,z,m'⟩:=stretched (s:=w) (m:=2*k) (d:=0) (k:=level k) (by omega)
     d h (by omega) (by unfold level;omega)
  rw [Nat.zero_add] at f q z
  have hi:=height pos
  refine ⟨x,(beginP.join (m.join (b.join f))).le (by omega),
    (m' _ (by decide) (by decide) (by decide) (by decide)).trans (p.trans a),z,q,
    (m' _ (by decide) (by decide) (by decide) (by decide)).trans n,
    (m' _ (by decide) (by decide) (by decide) (by decide)).trans y,?_⟩
  intro i hi
  rw [m' _ (by omega) (by omega) (by omega) (by omega),t _ hi,r _ (by omega) (by omega)]
  simp [u,write,show i≠5 by omega]

def plusBy (dst src amt c:Nat):=copy dst src ⋈ₛ times dst amt c
theorem addBy (s:Slots) (dst src amt c:Nat) (non:dst≠9) (gt:amt≠9) (diff:dst≠amt):
    ∃t,Paint (plusBy dst src amt c) s t (c*(4*s amt+2)+2) ∧ t dst=s src+c*s amt ∧
      ∀i,i≠dst → i≠9 → t i=s i:=by
  let a:=write s dst (s src)
  have init:Paint (copy dst src) s a 1:=.act _ _
  obtain ⟨t,n,k,h⟩:=scalar a non gt diff c
  have m:a amt=s amt:=by simp [a,write,Ne.symm diff]
  rw [m] at n k
  refine ⟨t,(init.join n).le (by omega),?_,?_⟩
  · simpa [a,write] using k
  intro i q y;rw [h i q y];simp [a,write,q]
#print axioms extent
#print axioms addBy
end WordAudit.Clock.Template
