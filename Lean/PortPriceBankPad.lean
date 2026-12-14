import PortPriceBankLaunchLoop

/-! Zero the unused physical endpoint slots by a literal destination
pointer walk. No assumption that PRAM scratch was originally zero. -/
namespace PortChart.PriceBank
set_option linter.unusedSimpArgs false
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPrice (Lex)

def padPlan : List Word := [.copy 75 46,.add 75 37,.add 75 37]
def padStep : List Atom :=
  [.addW (.ptr 54) (.reg 4) (.reg 4),.addW (.ptr 55) (.reg 4) (.reg 4),
    .inc 54,.inc 54,.inc 55,.inc 55]
def padLoop := loop (.le 75 54) (block padStep)
def pad := plan padPlan ;;ₚ padLoop

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Ctrl F P} (D : Job F P)

structure Padding (x0 x : Ctrl F P) (a : Nat) : Prop where
  now : x.index 54=D.bank+2*a
  second : x.index 55=D.bank+2*a+1
  fin : x.index 75=D.bank+2*D.N
  z : x.value 4=0
  good : ∀ j<a, cell D x j=expected D j
  keep : ∀ i<51, x.index i=x0.index i
  field : x.field=x0.field
  result : x.result=x0.result

theorem padOne {x0 : Ctrl F P} {a : Nat} (p : Padding D x0 x a) (lo : span D.u≤a) :
    Padding D x0 (after D.sc x padStep) (a+1) := by
  have start := p.now
  have aux := p.second
  have stop := p.fin
  have zero := p.z
  have safe : 16≤D.bank := by unfold Job.bank;omega
  have ok : expected D a=0 := by unfold expected; rw [ite_eq_right (by omega)]
  refine ⟨?_,?_,?_,?_,?_,?_,p.field,p.result⟩
  · simp [padStep,after,act,setI,setV,put,Adr.atReg,start,aux,Nat.mul_add];omega
  · simp [padStep,after,act,setI,setV,put,Adr.atReg,start,aux,Nat.mul_add];omega
  · simpa [padStep,after,act,setI,setV,put,Adr.atReg,start,aux] using stop
  · simp [padStep,after,act,setI,setV,put,Adr.atReg,start,aux,zero,
      show 4≠D.bank+2*a by omega,show 4≠D.bank+2*a+1 by omega]
  · intro j h
    by_cases eq : j=a
    · subst j
      rw [ok]
      apply ParityPrice.ext <;>
        simp [cell,padStep,after,act,setI,setV,put,Adr.atReg,start,aux,zero,
          show 4≠D.bank+2*a by omega,show D.bank+2*a≠D.bank+2*a+1 by omega,
          show D.bank+2*a+1≠D.bank+2*a by omega] <;> (change (0:P)+0=0; grind)
    · have lt : j<a := by omega
      have old := p.good j lt
      have preserve (b : Nat) (l : b<D.bank+2*a) :
          (after D.sc x padStep).value b=x.value b := by
        simp [padStep,after,act,setI,setV,put,Adr.atReg,start,aux,
          show b≠D.bank+2*a by omega,show b≠D.bank+2*a+1 by omega]
      apply ParityPrice.ext
      · exact (preserve _ (by omega)).trans (congrArg Lex.main old)
      · exact (preserve _ (by omega)).trans (congrArg Lex.aux old)
  · intro i hi
    simpa [padStep,after,act,setI,setV,put,Adr.atReg,
      show i≠54 by omega,show i≠55 by omega] using p.keep i hi

theorem padPrep {x0 : Ctrl F P} (p : InLaunch D x0 x D.u.m) :
    ∃ y, Runs D.sc D.u (plan padPlan) x y (8*D.N+5) ∧ Padding D x0 y (span D.u) := by
  let y := done x padPlan
  have c := p.cursor
  have h := p.sources.regs
  have a : (2*(ParityPriceDigits.count D.u+D.u.m))=span D.u := totalColumns D.u D.even
  have target : D.bank+4*(ParityPriceDigits.count D.u+D.u.m)=D.bank+2*span D.u := by omega
  have run := planRun D.sc D.u x padPlan (by decide)
  have held := unchanged x padPlan
  have low (i : Nat) (ne : i≠75) (ne' : i≠99) : y.index i=x.index i := by
    simp [y,padPlan,done,Word.write,added,key,ne,ne']
  have exactTime : bill x padPlan ≤ 8*D.N+5 := by
    simp [bill,padPlan,done,Word.write,Word.fee,added,key,h.n]
    omega
  have row : y.index 75=D.bank+2*D.N := by
    simp [y,padPlan,done,Word.write,added,key,h.bank,h.n]
    omega
  refine ⟨y,run.mono exactTime,?_,?_,row,?_,?_,?_,held.1.trans p.field,held.2.2.trans p.result⟩
  · rw [low _ (by decide) (by decide),c.target.a0,target]
  · rw [low _ (by decide) (by decide),c.target.a1,target]
  · exact (congrFun held.2.1 4).trans p.sources.zero
  · intro j hj
    exact (ParityPrice.ext (congrFun held.2.1 _) (congrFun held.2.1 _)).trans
      (p.fills _ (by omega))
  · intro i hi
    exact (low i (by omega) (by omega)).trans (p.idx i hi)

theorem padRun {x0 : Ctrl F P} (p : InLaunch D x0 x D.u.m) :
    ∃ y, Runs D.sc D.u pad x y (16*D.N+6) ∧ Padding D x0 y D.N := by
  obtain ⟨z,a,b⟩ := padPrep D p
  let k := span D.u
  let n := D.N-k
  have final : k+n=D.N := by have d:=D.dim;unfold k n;omega
  have initial : Padding D x0 z (k+0) := by simpa [k] using b
  have next : ∀ j, j<n → ∀ t, Padding D x0 t (k+j) →
      ¬test t (.le 75 54) ∧ ∃ q, Runs D.sc D.u (block padStep) t q 6 ∧
        Padding D x0 q (k+(j+1)) := by
    intro j lt t q
    refine ⟨?_,after D.sc t padStep,straight D.sc D.u t padStep,?_⟩
    · change ¬ t.index 75≤t.index 54
      rw [q.fin,q.now]
      omega
    · simpa [Nat.add_assoc] using padOne D q (by unfold k;omega)
  have stop : ∀ t, Padding D x0 t (k+n) → test t (.le 75 54) := by
    intro t q
    change t.index 75≤t.index 54
    rw [q.fin,q.now,final]
    exact Nat.le_refl _
  obtain ⟨y,r,w⟩ := iterate (n:=n) (k:=6) (d:=.le 75 54) (body:=block padStep)
    (fun j x => Padding D x0 x (k+j)) initial next stop
  rw [final] at w
  refine ⟨y,(a.seq r).mono ?_,w⟩
  change 8*D.N+5+(n*(6+2)+1)≤_
  omega

end PortChart.PriceBank
