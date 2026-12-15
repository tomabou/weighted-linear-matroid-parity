import WordBasisLaunch
/-! A charged nested-loop writer for a three-dimensional word region.
The initializer of a cell sees all intervening prior writes, not a
frozen random-access copy of the input. -/
namespace WordRAM.Native.Repack
open Ordinary WordGram
set_option maxHeartbeats 1800000
variable {b m r w j t d n a : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
abbrev Zone := Nat→Nat→Nat→Prop
abbrev Values := Nat→Nat→Nat→Int
variable {P Q : Zone} {F : Values}

def Same (h g : Mem b) (c : Bank) (P : Zone) :=
  ∀(k : Bank)(u i j : Nat), Small b u → Small b i → Small b j →
    (k≠c ∨ ¬P u i j) → get g k u i j=get h k u i j

theorem Same.id (h : Mem b) (c : Bank) (P : Zone) : Same h h c P := fun _ _ _ _ _ _ _ _ => rfl
theorem Same.trans (p : Same h g c P) (q : Same g y c Q)
    (incl : ∀u i j,Q u i j → P u i j) : Same h y c P := by
  intro k u i j su si sj e
  exact (q k u i j su si sj (e.imp_right fun a b => a (incl _ _ _ b))).trans (p _ _ _ _ su si sj e)

structure Done (h g : Mem b) (c : Bank) (P : Zone) (F : Values) : Prop where
  keep : Same h g c P
  data : ∀u i j,Small b u → Small b i → Small b j → P u i j → get g c u i j=F u i j

def upto (n : Nat) (G : Nat→Zone) : Zone := fun u i j=>∃k<n,G k u i j

theorem paint {ix bound : Reg} {body : Cmd} (G : Nat→Zone) (num : atReg ρ bound n)
    (prev : Same h g c P) (covered : ∀u i j,upto n G u i j → P u i j)
    (step : ∀k<n,∀y, Same h y c P →
      ∃z, Exec y (bind ρ ix k) body z a ∧ Done y z c (G k) F) :
    ∃z,Exec g ρ (.loop ix (.reg bound) body) z (4+n*(a+3)) ∧ Done g z c (upto n G) F := by
  refine Basis.loop (fun k z => Done g z c (upto k G) F) num
    ⟨Same.id _ _ _,fun _ _ _ _ _ _ d=>False.elim (by obtain ⟨_,lt,_⟩:=d;omega)⟩ ?_
  intro k lt z done
  have stable := prev.trans done.keep (by
    intro u i j v
    obtain ⟨m,ml,p⟩ := v
    exact covered _ _ _ ⟨m,by omega,p⟩)
  obtain ⟨w,ev,wrote⟩ := step k lt z stable
  refine ⟨_,ev,?_,?_⟩
  · intro x u i j su si sj ex
    rw [wrote.keep _ _ _ _ su si sj (ex.imp_right fun d p => d ⟨k,Nat.lt_succ_self _,p⟩)]
    apply done.keep _ _ _ _ su si sj
    exact ex.imp_right (fun d ⟨m,l,p⟩=>d ⟨m,by omega,p⟩)
  intro u i j su si sj v
  by_cases now : G k u i j
  · exact wrote.data _ _ _ su si sj now
  rw [wrote.keep _ _ _ _ su si sj (.inr now)]
  obtain ⟨l,ll,g⟩ := v
  apply done.data _ _ _ su si sj
  exact ⟨l,by have : l≠k := (by grind);omega,g⟩

def cube (a r n w : Nat) : Zone :=
  upto r fun t=>upto n fun i=>upto w fun d=>fun x y z=>x=a+t ∧ y=i ∧ z=d

theorem inside (x y z a r n w : Nat) :
    cube a r n w x y z ↔ a≤x ∧ x<a+r ∧ y<n ∧ z<w := by
  unfold cube upto
  constructor
  · rintro ⟨t,ht,i,hi,d,hd,eq,rfl,rfl⟩
    omega
  rintro ⟨lo,hi,q,e⟩
  exact ⟨x-a,by omega,y,q,z,e,by omega,rfl,rfl⟩

def swept (r w : Reg) (body : Cmd) :=
  Cmd.loop .blk (.reg r) (.loop .old (.reg .labels) (.loop .dig (.reg w) body))
def tariff (r n w a : Nat) := 4+r*((4+n*((4+w*(a+3))+3))+3)

theorem cubeOK {x z : Reg} {body : Cmd} {k : Nat}
    (rn : atReg ρ x r) (nn : atReg ρ .labels n) (wn : atReg ρ z w)
    (zok : z≠.blk ∧ z≠.old)
    (point : ∀t<r,∀i<n,∀d<w,∀g, Same h g c (cube a r n w) →
      Exec g (bind (bind (bind ρ .blk t) .old i) .dig d) body
        (put g c (a+t) i d (F (a+t) i d)) k ∧ Fits b (F (a+t) i d)) :
    ∃g,Exec h ρ (swept x z body) g (tariff r n w k) ∧ Done h g c (cube a r n w) F := by
  refine paint (h:=h) (fun t=>upto n fun i=>upto w fun d=>fun x y z=>x=a+t ∧ y=i ∧ z=d)
    rn (Same.id h _ (cube a r n w)) (fun _ _ _ h=>h) ?_
  intro t ht g prior
  refine paint (fun i=>upto w fun d=>fun x y z=>x=a+t ∧ y=i ∧ z=d) (one_saved nn (by decide))
    prior (fun _ _ _ h=>⟨t,ht,h⟩) ?_
  intro i hi g prior
  refine paint (fun d=>fun x y z=>x=a+t ∧ y=i ∧ z=d) (one_saved (one_saved wn zok.1) zok.2)
    prior (fun _ _ _ h=>⟨t,ht,i,hi,h⟩) ?_
  intro d hd g prior
  have ⟨write,fit⟩ := point t ht i hi d hd g prior
  refine ⟨_,write,?_,?_⟩
  · intro bank x y z sx sy sz neg
    rw [read_put _ _ _ sx sy sz _ _ _ fit,ite_eq_right (by grind)]
  rintro _ _ _ sx sy sz ⟨rfl,rfl,rfl⟩
  exact written sx sy sz fit

#print axioms cubeOK
end WordRAM.Native.Repack
