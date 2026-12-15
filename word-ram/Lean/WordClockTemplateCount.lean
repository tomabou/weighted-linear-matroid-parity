import WordClockTemplateCensus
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


theorem count (s:Slots) (xs:List Nat) (uniq:xs.Nodup) (fit:∀i∈xs,i<N) (lo:24<D+11*N)
    (x:Tags s D N xs) (reg:s 17=D+11*N) (num:s 19=N):
    ∃t,Paint script s t (10*N+8) ∧ t 18=xs.length ∧ ∀i,vacant i → t i=s i:=by
  have init:∃v,Paint beginAt s v 7 ∧ v 18=0 ∧ v 21=0 ∧ v 22=s 17+2 ∧ v 23=s 19+1 ∧
      ∀i,vacant i → v i=s i:=by
    refine ⟨_,⟨_,Draw.join (Draw.op _ (.zero 18)) (Draw.join (Draw.op _ (.zero 21)) (Draw.join (Draw.op _ (.mov (.reg 22) (.reg 17))) (Draw.join (Draw.op _ (.inc 22)) (Draw.join (Draw.op _ (.inc 22)) (Draw.join (Draw.op _ (.mov (.reg 23) (.reg 19))) (Draw.op _ (.inc 23))))))),by decide⟩,rfl,rfl,rfl,rfl,?_⟩
    intro i h;unfold vacant fixed at h
    simp [action,Foreign.Weave.target,port,write,show i≠18 by omega,show i≠21 by omega,
      show i≠22 by omega,show i≠23 by omega]
  obtain ⟨v,a,e,y,b,c,k⟩:=init
  have tags:Tags v D N xs:=by
    intro i hi;rw [k _ (by unfold vacant fixed;omega)];exact x i hi
  obtain ⟨t,m,w,r⟩:=collect xs v (k:=N) (j:=0) lo tags e
    ((k 19 (by unfold vacant fixed;decide)).trans num) y (by omega) (by omega) (by omega)
  exact ⟨t,(a.join m).le (by omega),w.trans (full _ uniq fit),
    fun i h=>(r _ h.1).trans (k _ h)⟩

def prepare (h:Nat):=copy 19 1 ⋈ₛ plusBy 17 (h+5) 19 12 ⋈ₛ script
def cost (N:Nat):=58*N+35
def free (i:Nat):Prop:=i<9 ∨ (9<i ∧ i<17) ∨ i=20 ∨ 24<i
theorem setup (s:Slots) (xs:List Nat) (uniq:xs.Nodup) (fit:∀i∈xs,i<N) (lo:24<D+11*N)
    (x:Tags s D N xs) (h:Nat) (hi:34<h) (reg:s (h+5)+N=D) (num:s 1=N):
    ∃t,Paint (prepare h) s t (cost N) ∧ t 17=D+11*N ∧ t 18=xs.length ∧ t 19=N ∧
      ∀i,free i → t i=s i:=by
  let a:=write s 19 (s 1)
  have r:Paint (copy 19 1) s a 1:=.act _ _
  obtain ⟨u,g,addr,m⟩:=addBy a 17 (h+5) 19 12 (by decide) (by decide) (by decide)
  have a19:a 19=N:=num
  rw [a19] at g addr
  have base:a (h+5)=s (h+5):=by simp [a,write,show h+5≠19 by omega]
  have q:u 17=D+11*N:=by omega
  have size:u 19=N:=(m _ (by decide) (by decide)).trans a19
  have tags:Tags u D N xs:=by
    intro i v
    rw [m _ (by omega) (by omega)]
    have f:a (D+11*N+3*i+2)=s (D+11*N+3*i+2):=by
      simp [a,write,show D+11*N+3*i+2≠19 by omega]
    rw [f];exact x i v
  obtain ⟨t,y,p,z⟩:=count u xs uniq fit lo tags q size
  refine ⟨t,(r.join (g.join y)).le (by unfold cost;omega),
    (z _ (by unfold vacant fixed;decide)).trans q,p,
    (z _ (by unfold vacant fixed;decide)).trans size,?_⟩
  intro i e;unfold free at e
  rw [z _ (by unfold vacant fixed;omega),m _ (by omega) (by omega)]
  simp [a,write,show i≠19 by omega]

theorem extent (h:Nat) (hi:34<h):peak (prepare h)≤h+5:=by
  have w:peak (times 17 19 12)≤24:=by decide
  have r:peak script≤24:=by decide
  simp only [prepare,plusBy,peak,copy,limit,bound];omega

theorem run {h:Nat} (L:Lines b pc (emit (prepare h) pc) prog) (here:σ.pc.val=pc)
    (xs:List Nat) (uniq:xs.Nodup) (fit:∀i∈xs,i<N) (lo:24<D+11*N)
    (x:Tags (index σ) D N xs) (hi:34<h) (reg:index σ (h+5)+N=D) (num:index σ 1=N)
    (bound:Capped (index σ) n) (sm:Small b (n+cost N)) (cap:Small b (h+5)):
    ∃τ j, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤cost N ∧
      τ.pc.val=pc+width (prepare h) ∧ index τ 17=D+11*N ∧ index τ 18=xs.length ∧
      index τ 19=N ∧ (∀i,Small b i → free i → index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out:=by
  obtain ⟨t,m,w,q,r,z⟩:=setup (index σ) xs uniq fit lo x h hi reg num
  obtain ⟨τ,j,ev,pay,pos,k,g,e⟩:=realize (C:=C) (I:=I) (H:=H) m L (cap.down (extent _ hi))
    here bound sm
  exact ⟨τ,j,ev,pay,pos,(k _ (cap.down (by omega))).trans w,(k _ (cap.down (by omega))).trans q,
    (k _ (cap.down (by omega))).trans r,fun i si y=>(k _ si).trans (z _ y),g,e⟩
#print axioms run
end WordAudit.Clock.Template.Census
