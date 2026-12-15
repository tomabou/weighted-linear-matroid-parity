import WordAuditShadow
import WordAuditStowed
namespace WordAudit.Foreign.Weave
open WordRAM WordRAM.Native WordRAM.Ordinary
open Merge (Loaded)
open Agenda (agenda job seed)
open Bisect (tree)
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 1900000
set_option maxRecDepth 5700
variable {b f g a c e n h d p q t k i j m r u v w z X Y Z:Nat}
variable {xs ys zs:List Nat}

variable {s t' u':Slots} {c' d':Plot} {o:Atom} {pc:Nat}

variable {y:Slots} {l:Nat}

variable {D A T P Q:Nat}

variable {N:Nat}

variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F w} {I:InputROM b w}
    {σ τ υ:State b w} {H:File b} {prog:List Code} {charge slots:Nat}

def backEight : List Atom := [.mov (.reg 10) (.reg 23),.dec 10,.dec 10,.dec 10,.dec 10,.dec 10,.dec 10,.dec 10,.dec 10]
def packUp := linear backEight ⋈ₛ bank 7

theorem storeSlots (s:Slots) (src:s 23=a+8) (lo:26<a) :
    ∃u, Paint packUp s u 25 ∧ (∀j<7,u (a+j)=s (cacheId j)) ∧
      ∀i,i≠10→(i<a ∨ a+7≤i)→u i=s i:=by
  let x:=feed s backEight
  have cp:Paint (linear backEight) s x 10:=linear_run _ _
  have endAt:x 10=a:=by simp [x,backEight,feed,action,result,target,port,write,src]
  obtain ⟨u,body,_,saved,keep⟩:=toBank x (by omega) 7
  have fixed (i:Nat) (ne:i≠10):x i=s i:=by simp [x,backEight,feed,action,target,port,write,ne]
  rw [endAt] at saved keep
  exact ⟨u,cp.join body,fun j h=>(saved j h).trans (fixed _ (Weave.range j).1),
    fun i ne off=>(keep i ne off).trans (fixed i ne)⟩

def Vault (σ:State b w) (a T P Q D N:Nat) :=
  26<a ∧ a+8≤T ∧ a+8≤P ∧ a+8≤Q ∧ ∃ρ:State b w, Template ρ (a+8) T P Q D N ∧
    (∀j<7,index σ (a+j)=index ρ (cacheId j)) ∧
    (∀i,Small b i→a+8≤i→i<P→i<Q→index σ i=index ρ i)

theorem Vault.keep (h:Vault σ a T P Q D N) (sm:Small b (a+8))
    (same:∀i,Small b i→a≤i→i<P→i<Q→index τ i=index σ i) :
    Vault τ a T P Q D N:=by
  obtain ⟨l,o,m,n,y,src,keys,disk⟩:=h
  exact ⟨l,o,m,n,y,src,
    fun j lt=>(same _ (sm.down (by omega)) (by omega) (by omega) (by omega)).trans (keys j lt),
    fun i si t u v=>(same i si (by omega) u v).trans (disk i si t u v)⟩

theorem Stowed.lock (h:Stowed σ (a+8) T P Q D N) (lo:26<a) (base:a+8≤T)
    (left:a+8≤P) (right:a+8≤Q)
    (L:Lines b pc (emit packUp pc) prog) (start:σ.pc.val=pc)
    (size:Capped (index σ) slots) (sm:Small b (slots+25)) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤25 ∧
      τ.pc.val=pc+width packUp ∧ Vault τ a T P Q D N ∧
      (∀i,Small b i→i≠10→(i<a ∨ a+7≤i)→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out := by
  obtain ⟨ρ,temp,same⟩:=h
  have lim:Small b (a+8):=temp.shape.prepare.hi.down (by omega)
  have src:index σ 23=a+8:=(same 23 (lim.down (by omega)) (by omega) (by omega) (by omega)).trans
    temp.original
  obtain ⟨u,body,out,keep⟩:=storeSlots (index σ) src lo
  have ok:Small b (peak packUp):=lim.down (by
    have peakLe:peak packUp≤23:=by decide
    omega)
  obtain ⟨τ,fee,run,paid,endAt,eq,data,result⟩:=realize (C:=C) (I:=I) (H:=H) body L ok start size sm
  have stay (i:Nat) (si:Small b i) (ne:i≠10) (off:i<a ∨ a+7≤i):index τ i=index σ i:=
    (eq i si).trans (keep i ne off)
  refine ⟨τ,fee,run,paid,endAt,⟨lo,base,left,right,ρ,temp,?_,?_⟩,stay,data,result⟩
  · intro j lt
    have range:=Weave.range j
    rw [eq _ (lim.down (by omega)),out _ lt,same _ (lim.down (by omega)) (by omega) (by omega) (by omega)]
  intro i si inf lt rt
  exact (stay i si (by omega) (by omega)).trans (same i si (by omega) lt rt)

theorem Vault.unlock (h:Vault σ a T P Q D N) (src:index σ 10=a+7)
    (L:Lines b pc (emit (unbank 7) pc) prog) (start:σ.pc.val=pc)
    (size:Capped (index σ) slots) (sm:Small b (slots+15)) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤15 ∧
      τ.pc.val=pc+width (unbank 7) ∧ Stowed τ (a+8) T P Q D N ∧
      (∀i,Small b i→(i<7 ∨ i=9 ∨ (14≤i ∧ i<21) ∨ 24≤i)→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out := by
  obtain ⟨lo,root,left,right,ρ,temp,keys,same⟩:=h
  have lim:Small b (a+8):=temp.shape.prepare.hi.down (by omega)
  obtain ⟨u,body,_,out,keep⟩:=ofBank (index σ) src lo (by decide)
  have ok:Small b (peak (unbank 7)):=lim.down (by
    have peakLe:peak (unbank 7)≤23:=by decide
    omega)
  obtain ⟨τ,fee,run,paid,endAt,eq,data,result⟩:=realize (C:=C) (I:=I) (H:=H) body L ok start size sm
  have stay (i:Nat) (si:Small b i) (off:i<7 ∨ i=9 ∨ (14≤i ∧ i<21) ∨ 24≤i):index τ i=index σ i:=
    (eq i si).trans (keep i (by omega) (fun j _=>by have:=Weave.range j;omega))
  refine ⟨τ,fee,run,paid,endAt,⟨ρ,temp,?_⟩,stay,data,result⟩
  intro i si sel l r
  by_cases high:a+8≤i
  · exact (stay i si (by omega)).trans (same i si high l r)
  obtain ⟨j,lt,rfl⟩:=position (i:=i) (by omega)
  exact (eq _ si).trans ((out _ lt).trans (keys j lt))

#print axioms Vault.unlock
#print axioms Stowed.lock
end WordAudit.Foreign.Weave
