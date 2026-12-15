import WordCPUFork
import WordCPUUnique
import WordRAMRows
namespace WordRAM.FieldCPU.Repair.Reseat.Burst
open Ordinary Native ParityCode ParityMachine Native.Probe
set_option maxHeartbeats 500000
set_option maxRecDepth 1800
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop dst dest source:Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ:State b f} {H:File b} {src:List Adr}
theorem ptr (σ:State b f) (i:Nat) :
    socket σ (.ptr i) = idx b (index σ i) := by
  apply Fin.ext
  exact (idx_eq (σ.ix (idx b i)).isLt).symm

theorem value (σ:State b f) (i:Nat) :
    labelAt σ (.ptr i) = index σ (index σ i) := by
  unfold labelAt
  rw [ptr];rfl

theorem inside (σ:State b f) (i:Nat) : Small b (index σ i):=(σ.ix (idx b i)).isLt


theorem copyAt (σ:State b f) (a:index σ dest=p) (g:index σ source=q) :
    dispatch C I.data σ (.mov (.ptr dest) (.ptr source))=
      .step (set σ p (index σ q)):=by
  change Next.step (si σ (.ptr dest) (labelAt σ (.ptr source)))=_
  rw [value,g]
  unfold Probe.set si
  rw [ptr,a];rfl

theorem saveAt (σ:State b f) (a:index σ dest=p) (g:index σ source=q) :
    dispatch C I.data σ (.mov (.ptr dest) (.reg source))=
      .step (set σ p q):=by
  change Next.step (si σ (.ptr dest) (index σ source))=_
  rw [g]
  unfold Probe.set si
  rw [ptr,a];rfl


def code (dst stop:Nat): List Adr → List Code
  | []=>[.ordinary (.jump stop)]
  | a::xs=>.ordinary (.mov (.ptr dst) a):: .ordinary (.inc (.reg dst) (.reg dst))::code dst stop xs

def val (σ:State b f):Adr→Nat
  | .reg j=>index σ j
  | .ptr j=>index σ (index σ j)

def free (σ:State b f) (dst edge:Nat):Adr→Prop
  | .reg j=>j<dst
  | .ptr j=>j<dst ∧ edge≤index σ j ∧ Small b (index σ j)

structure Writes (σ τ:State b f) (dst p:Nat) (vals:List Nat):Prop where
  words:∀i k,vals[i]?=some k→index τ (p+i)=k
  keep:∀i,Small b i→i≠dst→(i<p ∨ p+vals.length≤i)→index τ i=index σ i
  ptr:index τ dst=p+vals.length
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem tail {c₁ c₂:Code} (L:Lines b pc (c₁::c₂::pre) prog):
    Lines b (pc+2) pre prog:=by
  refine ⟨L.cap.down (by simp only [List.length_cons];omega),?_⟩
  intro i hi
  rw [show pc+2+i=pc+(i+2) by omega,L.line _ (by simp;omega)];rfl


theorem head {a:Adr} (L:Lines b pc (code dst stop (a::src)) prog) (pos:σ.pc.val=pc)
    (ptr:index σ dst=p) (lo:dst<p) (hi:Small b (p+(src.length+1))) :
    ∃v,Run C I prog ⟨σ,H⟩ (.step ⟨v,H⟩) 2 ∧ v.pc.val=pc+2 ∧ Writes σ v dst p [val σ a]:=by
    have sp:Small b (pc+2):=L.cap.down (by rw [code,List.length_cons,List.length_cons];omega)
    let u:=Probe.set σ p (val σ a)
    let v:=Probe.set u dst (p+1)
    have p₁:u.pc.val=pc+1:=setpc pos (sp.down (by omega))
    have p₂:v.pc.val=pc+2:=setpc p₁ sp
    have p₃:index u dst=p:=(set_index (hi.down (by omega)) (hi.down (by omega)) (by omega)).trans ptr
    have p₄:index v dst=p+1:=set_ok (hi.down (by omega))
    have act:dispatch C I.data σ (.mov (.ptr dst) a)=.step u:=by
      cases a with
      | reg j=>exact saveAt (I:=I) σ ptr (show index σ j=index σ j from rfl)
      | ptr j=>exact copyAt (I:=I) σ ptr (show index σ j=index σ j from rfl)
    have inc:dispatch C I.data u (.inc (.reg dst) (.reg dst))=.step v:=by
      change Next.step (Probe.set u dst (index u dst+1))=_
      rw [p₃]
    have run:Run C I prog ⟨σ,H⟩ (.step ⟨v,H⟩) 2:=
      .more (L.issue (i:=0) (op:=.mov (.ptr dst) a) (by rw [code,List.length_cons];omega) pos rfl act)
        (.one (L.issue (i:=1) (op:=.inc (.reg dst) (.reg dst)) (by rw [code,List.length_cons,List.length_cons];omega) p₁ rfl inc))
    have keep (i:Nat) (sm:Small b i) (nd:i≠dst) (np:i≠p):index v i=index σ i:=
      (set_index sm (hi.down (by omega)) nd).trans (set_index sm (hi.down (by omega)) np)

    refine ⟨v,run,p₂,⟨?_,?_,p₄,rfl,rfl⟩⟩
    · intro i k atK
      cases i with
      | zero=>
        have h:val σ a=k:=Option.some.inj atK
        have vv:index v p=index u p:=set_index (hi.down (by omega)) (hi.down (by omega)) (by omega)
        rw [←h,Nat.add_zero,vv]
        have fit:Small b (val σ a):=by cases a <;> exact inside σ _
        exact set_ok fit
      | succ i=>simp at atK
    · intro i sm nd outside
      rw [List.length_singleton] at outside
      exact keep _ sm nd (by omega)


theorem script (L:Lines b pc (code dst stop src) prog) (pos:σ.pc.val=pc)
    (exit:Small b stop) (ptr:index σ dst=p) (lo:dst<p)
    (hi:Small b (p+src.length)) (good:∀a∈src,free σ dst (p+src.length) a) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) (2*src.length+1) ∧ τ.pc.val=stop ∧
      Writes σ τ dst p (src.map (val σ)):=by
  induction src generalizing σ pc p with
  | nil=>
    exact ⟨go σ stop,.one (L.issue (i:=0) (op:=.jump stop) (by simp [code]) pos rfl rfl),
      idx_eq exit,⟨by simp,fun _ _ _ _=>rfl,ptr,rfl,rfl⟩⟩
  | cons a src ih=>
    rw [List.length_cons] at hi good

    obtain ⟨v,run,p₂,w₀⟩:=head (C:=C) (I:=I) (H:=H) L pos ptr lo hi
    have p₄:index v dst=p+1:=w₀.ptr
    have keep (i:Nat) (sm:Small b i) (nd:i≠dst) (np:i≠p):index v i=index σ i:=
      w₀.keep _ sm nd (by rw [List.length_singleton];omega)
    have eq (j:Nat) (lt:j<dst):index v j=index σ j:=keep j (hi.down (by omega)) (by omega) (by omega)
    have ok (r:Adr) (m:r∈src):free v dst (p+1+src.length) r ∧ val v r=val σ r:=by
      have g:=good r (List.mem_cons_of_mem _ m)
      cases r with
      | reg j=>exact ⟨g,eq j g⟩
      | ptr j=>
        obtain ⟨l,h,c⟩:=g
        simp only [free,val,eq j l]
        exact ⟨⟨l,by omega,c⟩,keep _ c (by omega) (by omega)⟩
    obtain ⟨τ,res,endPc,w⟩:=ih (tail L) p₂ p₄ (by omega) (hi.down (by omega))
      (fun a m=>(ok a m).1)
    have mm:src.map (val v)=src.map (val σ) :=List.map_congr_left (fun a m=>(ok a m).2)
    rw [mm] at w
    refine ⟨τ,?_,endPc,⟨?_,?_,?_,w.data.trans w₀.data,w.out.trans w₀.out⟩⟩
    · rw [List.length_cons,show 2*(src.length+1)+1=2+(2*src.length+1) by omega]
      exact run.append res
    · intro i k atK
      cases i with
      | zero=>
        simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at atK
        rw [←atK,Nat.add_zero,w.keep p (hi.down (by omega)) (by omega) (by omega)]
        exact w₀.words 0 _ rfl
      | succ i=>
        rw [show p+(i+1)=p+1+i by omega]
        exact w.words i k atK
    · intro i sm nd outside
      simp only [List.length_map,List.length_cons] at outside
      exact (w.keep _ sm nd (by rw [List.length_map];omega)).trans (keep _ sm nd (by omega))
    · rw [w.ptr,List.length_map,List.length_map,List.length_cons];omega

#print axioms script
end WordRAM.FieldCPU.Repair.Reseat.Burst
