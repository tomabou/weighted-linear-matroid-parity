import WordHighGate
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias.Pay
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}



open Low32 (Const)
open Low32.Chrono (tracks)
open Low32.Chrono.Tint (number Reads load)
open Low32.Chrono.Relay (Live)
open Low32.Chrono.Tint.Photo (Archive shows)
open Low32.Ingest (bit dir)
open Account.Rise (see cursor seeRead prior readSame shown)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open Low32.Chrono.Tint (iteE andE notE)
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Photo (Taken)
open Raw.Affine (boss)
open Account.Rise (waiting same)
variable {final:Bool} {old now:Sheet F P}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open Low32.Chrono.Tint.Station (access)
open Low32.Chrono.Double (read)

variable {V':Store} {M':Nat→Int} {J:File b} {l:Nat} {A:Nat→Nat}

namespace Cycle
open WordBootGate (captureAt)
open WordBootAuxCPU (jumpAt)
open Probe (index)
open Centers (Intact)
variable {op:Expr} {body:List Code} {pc dest header fee:Nat}

abbrev Inv (b:Nat):= Nat→Nat→Store→(Nat→Int)→Mem b→Prop
variable {Q:Inv b} {work:Nat→Bool} {L:Nat}

def numberOf (work:Nat→Bool) (n:Nat):= ((List.range n).filter work).length

theorem numberStep (work:Nat→Bool) (n:Nat):
    numberOf work (n+1)=numberOf work n+(work n).toNat:=by
  simp only [numberOf,List.range_succ,List.filter_append,List.length_append]
  cases h:work n <;>simp [h]

theorem monotone (work:Nat→Bool) {i j:Nat} (le:i≤j): numberOf work i≤numberOf work j:=by
  induction le with
  | refl=>exact Nat.le_refl _
  | step _ ih=>rw [numberStep];omega

structure Actor (C:Codec F f) (I:InputROM b f) (σ:State b f)
    (Q:Inv b) (work:Nat→Bool) (op:Expr) (body:List Code) (N r w K L fee:Nat) : Prop where
  read:∀{H:File b} {V M i m},i<N→Q i m V M H.main→Published H i m→Reads H.main H.env op (bit (work i))
  stale:∀{h:Mem b} {V M i m},i<N→Q i m V M h→work i=false→Q (i+1) m V M h
  live:∀{H:File b} {V M i m},i<N→Q i m V M H.main→work i=true→m<L→
    Published H i m→TripleTable H V M m r w K→
    ∀front tail:List Code,Small b (front.length+body.length)→
    ∃D q V' M',Run C I (front++body++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+body.length))) q ∧ q≤fee ∧
      TripleTable D V' M' (m+1) r w K ∧ Published D i (m+1) ∧
      Q (i+1) (m+1) V' M' D.main ∧ Intact V M m V' M'


theorem turn (p:Published H i m) (tb:TripleTable H V M m r w K) (len:index σ header=N)
    (fit:Small b (N+1)) (act:Actor C I σ Q work op body N r w K L fee)
    (inv:Q i m V M H.main) (lt:i<N) (free:m+(work i).toNat≤L)
    (front tail:List Code) (room:Small b (front.length+3+body.length+1)):
    ∃D q V' M',Run C I (front++codeAt front.length header op body++tail)
      (atPC σ H front.length) (.step (atPC σ D front.length)) q ∧
      q≤24+load op+(work i).toNat*fee ∧
      TripleTable D V' M' (m+(work i).toNat) r w K ∧ Published D (i+1) (m+(work i).toNat) ∧
      Q (i+1) (m+(work i).toNat) V' M' D.main ∧ Intact V M m V' M':=by
  let gate₀:=fork front.length header body.length op
  let F₀:=front++gate₀
  let F₁:=F₀++body
  let J:=afterCap H N
  have g₀:F₀.length=front.length+3:=by rw [show F₀=front++gate₀ from rfl,List.length_append];rfl
  have g₁:F₁.length=front.length+3+body.length:=by unfold F₁;rw [List.length_append,g₀]
  have ent (j:Nat) (l:j<3):=WordBootCell.embedded front gate₀ (body++next front.length++tail) j l
  have a:=entrance (C:=C) (I:=I) p (fit.down (by omega)) len (room.down (by omega))
    (front.length+3+body.length+2) (ent 0 (by decide)) (ent 1 (by decide))
  rw [ite_eq_left lt] at a
  obtain ⟨q,g,l⟩:=gate (C:=C) (I:=I) (σ:=σ) (H:=J) (pc:=front.length+2)
    (dest:=front.length+3+body.length) (room.down (by omega)) (ent 2 (by decide))
    (act.read lt inv (capCfg p))
  have e (j:Nat) (l:j<2):=WordBootCell.embedded F₁ (next front.length) tail j l
  have finish {D:File b} {m:Nat} {V:Store} {M:Nat→Int}
      (s:Published D i m) (tt:TripleTable D V M m r w K):=
    advance (C:=C) (I:=I) (σ:=σ) (pc:=F₁.length) (dest:=front.length)
      s tt (fit.down (by omega)) (room.down (by omega)) (e 0 (by decide)) (e 1 (by decide))
  cases y:work i with
  | false=>
    rw [y] at g
    obtain ⟨B,c,tab,reg,eq⟩:=finish (D:=J) (capCfg p) (capTab tb)
    rw [g₁] at c
    simp only [codeAt,F₁,F₀,gate₀,List.append_assoc] at a g c ⊢
    refine ⟨_,_,_,_,a.append (.more g c),by simp;omega,tab,reg,?_,fun _ _=>⟨rfl,rfl⟩⟩
    rw [eq];exact act.stale lt inv y
  | true=>
    rw [y] at g free
    obtain ⟨D,z,V',M',u,cost,tt,s,vi,it⟩:=act.live (H:=J) lt inv y (by simp at free;omega)
      (capCfg p) (capTab tb) F₀ (next front.length++tail) (room.down (by omega))
    obtain ⟨B,c,tab,reg,eq⟩:=finish s tt
    rw [g₁] at c
    rw [g₀] at u
    simp only [codeAt,F₁,F₀,gate₀,List.append_assoc] at a g c u ⊢
    refine ⟨_,_,_,_,a.append (.more g (u.append c)),by simp;omega,tab,reg,?_,it⟩
    rw [eq];exact vi

def tariff (work:Nat→Bool) (op:Expr) (N fee:Nat):=
  13+N*(24+load op)+numberOf work N*fee

theorem all (p:Published H 0 m) (tb:TripleTable H V M m r w K) (len:index σ header=N)
    (fit:Small b (N+1)) (act:Actor C I σ Q work op body N r w K L fee)
    (inv:Q 0 m V M H.main) (free:m+numberOf work N≤L)
    (front tail:List Code) (room:Small b (front.length+3+body.length+1)):
    ∃D q V' M',Run C I (front++codeAt front.length header op body++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+3+body.length+2))) q ∧
      q≤tariff work op N fee ∧
      TripleTable D V' M' (m+numberOf work N) r w K ∧ Published D N (m+numberOf work N) ∧
      Q N (m+numberOf work N) V' M' D.main ∧ Intact V M m V' M':=by
  have go (n:Nat):∀(i:Nat) (H:File b) (V:Store) (M:Nat→Int),i+n=N→
      Published H i (m+numberOf work i)→TripleTable H V M (m+numberOf work i) r w K→
      Q i (m+numberOf work i) V M H.main→
      ∃D q V' M',Run C I (front++codeAt front.length header op body++tail)
        (atPC σ H front.length) (.step (atPC σ D (front.length+3+body.length+2))) q ∧
        q+i*(24+load op)+numberOf work i*fee≤tariff work op N fee ∧
        TripleTable D V' M' (m+numberOf work N) r w K ∧ Published D N (m+numberOf work N) ∧
        Q N (m+numberOf work N) V' M' D.main ∧ Intact V M (m+numberOf work i) V' M':=by
    induction n with
    | zero=>
      intro i J V₀ M₀ eq g a v
      rw [Nat.add_zero] at eq
      subst i
      have ent (j:Nat) (l:j<3):=WordBootCell.embedded front
        (fork front.length header body.length op) (body++next front.length++tail) j l
      have t:=entrance (C:=C) (I:=I) g (fit.down (by omega)) len (room.down (by omega))
        (front.length+3+body.length+2) (ent 0 (by decide)) (ent 1 (by decide))
      rw [ite_eq_right (Nat.lt_irrefl _)] at t
      simp only [codeAt,List.append_assoc] at t ⊢
      exact ⟨_,_,V₀,M₀,t,Nat.le_refl _,capTab a,capCfg g,v,fun _ _=>⟨rfl,rfl⟩⟩
    | succ n ih=>
      intro i J V₀ M₀ eq g a v
      have le:=monotone work (show i+1≤N by omega)
      rw [numberStep] at le
      obtain ⟨D,q,V₁,M₁,t,d,h,s,vi,ln⟩:=turn g a len fit act v (by omega)
        (by omega) front tail room
      rw [Nat.add_assoc,←numberStep] at h s vi
      obtain ⟨B,p,V₂,M₂,e,c,tab,cfg,z,fr⟩:=ih (i+1) D V₁ M₁ (by omega) s h vi
      refine ⟨_,_,_,_,t.append e,?_,tab,cfg,z,ln.trans (Nat.add_le_add_left (monotone work (Nat.le_succ _)) _) fr⟩
      rw [numberStep,Nat.add_mul,Nat.add_mul,Nat.one_mul] at c
      omega
  obtain ⟨D,q,V',M',t,c,s,r,v,e⟩:=go N 0 H V M (Nat.zero_add _) p tb inv
  exact ⟨D,q,V',M',t,by simpa [numberOf] using c,s,r,v,e⟩

#print axioms all
#print axioms turn
end Cycle
end Bias.Pay
end WordRAM.Native
