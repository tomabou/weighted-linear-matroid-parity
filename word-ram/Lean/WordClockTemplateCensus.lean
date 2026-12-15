import WordClockTemplateLaunch
namespace WordAudit.Clock.Template.Census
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
def work:=read 24 22 ⋈ₛ .test 24 23 (copy 18 18) (inc 18)
def adv:=inc 22 ⋈ₛ inc 22 ⋈ₛ inc 22 ⋈ₛ inc 21
def scan:=Plot.loop 21 19 (work ⋈ₛ adv)
def beginAt:=clear 18 ⋈ₛ clear 21 ⋈ₛ copy 22 17 ⋈ₛ inc 22 ⋈ₛ inc 22 ⋈ₛ copy 23 19 ⋈ₛ inc 23
def script:=beginAt ⋈ₛ scan
def fixed (j:Nat):Prop:=j≠18 ∧ j≠21 ∧ j≠22 ∧ j≠24
def vacant (j:Nat):Prop:=fixed j ∧ j≠23

theorem tick (s:Slots):
    ∃t, Paint (work ⋈ₛ adv) s t 8 ∧
      t 18=(if s (s 22)≤s 23 then s 18 else s 18+1) ∧ t 22=s 22+3 ∧ t 21=s 21+1 ∧
      ∀i, fixed i → t i=s i:=by
  let u:=write s 24 (s (s 22))
  have op:Paint (read 24 22) s u 1:=.act _ _
  have h:∃v,Paint work s v 4 ∧ v 18=(if s (s 22)≤s 23 then s 18 else s 18+1) ∧
      ∀i,i≠24 → i≠18 → v i=s i:=by
    by_cases h:s (s 22)≤s 23
    · have sel:=Paint.branch_yes (i:=24) (j:=23) (d':=inc 18)
        (show u 24≤u 23 from h) (Paint.act u (.mov (.reg 18) (.reg 18)))
      rw [ite_eq_left h]
      refine ⟨_,(op.join sel).le (by decide),rfl,?_⟩
      intro i m n;simp [action,Foreign.Weave.target,write,port,u,m,n]
    have sel:=Paint.branch_no (i:=24) (j:=23) (c':=copy 18 18)
      (show u 23<u 24 from Nat.lt_of_not_ge h) (Paint.act u (.inc 18))
    rw [ite_eq_right h]
    refine ⟨_,op.join sel,rfl,?_⟩
    intro i m n;simp [action,Foreign.Weave.target,write,port,u,m,n]
  obtain ⟨v,w,e,l⟩:=h
  have a:∃t,Paint adv v t 4 ∧ t 22=v 22+3 ∧ t 21=v 21+1 ∧ ∀i,i≠22 → i≠21 → t i=v i:=by
    refine ⟨_,⟨_,Draw.join (Draw.op _ (.inc 22)) (Draw.join (Draw.op _ (.inc 22)) (Draw.join (Draw.op _ (.inc 22)) (Draw.op _ (.inc 21)))),by decide⟩,rfl,rfl,?_⟩
    intro i m n;simp [action,Foreign.Weave.target,write,m,n]
  obtain ⟨t,c,g,f,r⟩:=a
  refine ⟨t,w.join c,(r _ (by decide) (by decide)).trans e,
    by rw [g,l _ (by decide) (by decide)],by rw [f,l _ (by decide) (by decide)],?_⟩
  intro i hi;unfold fixed at hi
  rw [r _ (by omega) (by omega),l _ (by omega) (by omega)]

def tally (xs:List Nat) (k:Nat):=((List.range k).filter (fun i=>decide (i∈xs))).length
def Tags (s:Slots) (D N:Nat) (xs:List Nat):=∀i<N,
     s (D+11*N+3*i+2)≤N+1 ↔ i∉xs

theorem collect (xs:List Nat) (s:Slots) (lo:24<D+11*N) (x:Tags s D N xs)
    (u:s 18=tally xs j) (v:s 19=N) (start:s 21=j)
    (base:s 22=D+11*N+3*j+2) (z:s 23=N+1) (endAt:j+k=N):
    ∃t, Paint scan s t (10*k+1) ∧ t 18=tally xs N ∧ ∀i, fixed i → t i=s i:=by
  induction k generalizing j s with
  | zero=>exact ⟨s,⟨_,.done (by omega),by decide⟩,by rw [show N=j by omega];exact u,fun _ _=>rfl⟩
  | succ k ih=>
    obtain ⟨a,g,r,q,h,y⟩:=tick s
    have keep (i:Nat) (e:i<N):a (D+11*N+3*i+2)≤N+1 ↔ i∉xs:=by
      rw [y _ (by unfold fixed;omega)];exact x i e
    have t:a 18=tally xs (j+1):=by
      rw [r,u,base,z]
      have eq:=x j (by omega)
      unfold tally
      rw [List.range_succ,List.filter_append,List.length_append]
      by_cases m:j∈xs
      · rw [ite_eq_right (by intro g;exact eq.mp g m)];simp [m]
      rw [ite_eq_left (eq.mpr m)];simp [m]
    obtain ⟨b,f,cap,b'⟩:=ih a keep t ((y 19 (by unfold fixed;decide)).trans v)
      (by omega) (by omega) ((y 23 (by unfold fixed;decide)).trans z) (by omega)
    exact ⟨b,(Paint.more (i:=21) (j:=19) (by omega) g f).le (by omega),cap,
      fun i m=>(b' _ m).trans (y _ m)⟩

theorem full (xs:List Nat) (uniq:xs.Nodup) (bound:∀i∈xs,i<N):tally xs N=xs.length:=by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) uniq).mpr
  intro i
  simp [List.mem_filter]
  exact bound i
#print axioms collect
end WordAudit.Clock.Template.Census
