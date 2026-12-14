import PortStripsMount
namespace PortStrips.Recede
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open PortChart.Replay (Untouched hop hopRun jumped)
open PeelArray (Block)
open ForestLine.Executable (Desk Shelf)
open PortRefresh (Plan)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t:Table} {u:Input F P} {x y z:Ctrl F P} {sc:Scalars P}
  {r p q i j h l k n N R S T W :Nat} {xs ys zs:List Nat}
  {a b:Desk F P} {rr:PortRoster.Roster}

def shiftOne : List Atom := [.dec 16,.dec 17,.get 18 16,.save 17 18]
def slide := loop (.le 16 15) (block shiftOne)

structure Posted (x y:Ctrl F P) (s l:Nat) : Prop where
  keep:∀i,i<16∨18<i→i<s+3∨s+l+3≤i→y.index i=x.index i
  val:y.value=x.value
  field:y.field=x.field
  res:y.result=x.result
  copy:∀i,s≤i→i<s+l→y.index (i+3)=x.index i

theorem slideRun (sc:Scalars P) (u:Input F P) (l:Nat)
    (lo:48≤S) (start:x.index 15=S) (last:x.index 16=S+l) (dest:x.index 17=S+l+3):
    ∃ y,Runs sc u slide x y (6*l+1) ∧ Posted x y S l := by
  induction l generalizing x with
  | zero =>
    have stop:test x (.le 16 15):=by rw [test,last,start];omega
    exact ⟨x,Runs.stop sc u stop _,fun _ _ _=>rfl,rfl,rfl,rfl,fun _ _ _=>by omega⟩
  | succ l ih =>
    have go:¬test x (.le 16 15):=by rw [test,last,start];omega
    let v:=after sc x shiftOne
    have eq:v=setI (setI (setI (setI x 16 (S+l)) 17 (S+l+3)) 18 (x.index (S+l)))
        (S+l+3) (x.index (S+l)):=by
      simp [v,shiftOne,after,act,setI,put,last,dest,show S+(l+1)+3-1=S+l+3 by omega,
        show S+(l+1)-1=S+l by omega,show S+l≠16 by omega,show S+l≠17 by omega]
    have keep (i) (hi:i<16 ∨ 18<i) (ne:i≠S+l+3):v.index i=x.index i:=by
      rw [eq];repeat rw [set_ne _ _ (by omega)]
    have h₀ :v.index 16=S+l:=by
      rw [eq,set_ne _ _ (by omega),set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq]
    have h₁ :v.index 17=S+l+3:=by
      rw [eq,set_ne _ _ (by omega),set_ne _ _ (by decide),set_eq]
    obtain ⟨y,run,k⟩:=ih ((keep _ (by decide) (by omega)).trans start) h₀ h₁
    refine ⟨_,(Runs.again go (straight sc u x shiftOne) run).mono (by simp [shiftOne] <;> omega),
      fun i hi ne=>(k.keep _ hi (by omega)).trans (keep _ hi (by omega)),k.val,k.field,k.res,?_⟩
    intro i a b
    by_cases t:i=S+l
    · subst i
      rw [k.keep _ (by omega) (by omega),eq,set_eq]
    exact (k.copy i a (by omega)).trans (keep _ (by omega) (by omega))

theorem pushBlock (b:Block x.index S xs)
    (e:∀i,S≤i→i<S+xs.length→y.index (i+3)=x.index i) : Block y.index (S+3) xs := by
  induction xs generalizing S with
  | nil => trivial
  | cons i xs ih =>
    rw [List.length_cons] at e
    exact ⟨(e _ (by omega) (by omega)).trans b.1,
      ih b.2 (fun i l h=>e _ (by omega) (by omega))⟩

def march:List Atom := [.inc 16,.inc 16,.inc 16]
def step := block [.get 18 16] ;;ₚ fork (.le 12 18)
  (fork (.le 18 13) (block [.lit 19 1]) (block march)) (block march)
def scan := loop (.le 20 19) step

theorem scanRun (sc:Scalars P) (u:Input F P) (xs:List Nat)
    (data:Block x.index S (stream t u R xs++i::ys)) (lo:48≤S)
    (cur:x.index 16=S) (first:x.index 12=j) (last:x.index 13=j+1)
    (one:x.index 20=1) (zero:x.index 19=0)
    (pre:∀z∈xs,z≠j ∧ z≠j+1) (hit:i=j ∨ i=j+1) :
    ∃ y,Runs sc u scan x y (10*xs.length+10) ∧ Untouched x y 16 19 ∧
      y.index 16=S+3*xs.length := by
  induction xs generalizing x S with
  | nil =>
    let z:=setI x 18 (x.index (x.index 16))
    have rd:Runs sc u (block [.get 18 16]) x z 1:=straight sc u x _
    have e:z.index 18=i:=by rw [show z.index 18=x.index (x.index 16) from rfl,cur];exact data.1
    have l:test z (.le 12 18):=by rw [test,e,show z.index 12=j from first];omega
    have r:test z (.le 18 13):=by rw [test,e,show z.index 13=j+1 from last];omega
    have yes:Runs sc u step x (setI z 19 1) 4:=
      rd.seq (Runs.yes l (Runs.yes r (straight sc u z [.lit 19 1]) _) _)
    have done:test (setI z 19 1) (.le 20 19):=by change x.index 20≤1;omega
    have go:¬test x (.le 20 19):=by rw [test,one,zero];decide
    refine ⟨_,(Runs.again go yes (Runs.stop _ _ done _)).mono (by decide),
      ⟨?_,rfl,rfl,rfl⟩,cur⟩
    intro i m;unfold z;repeat rw [set_ne _ _ (by omega)]
  | cons a xs ih =>
    let z:=setI x 18 (x.index (x.index 16))
    let v:=after sc z march
    have rd:Runs sc u (block [.get 18 16]) x z 1:=straight sc u x _
    have e:z.index 18=a:=by rw [show z.index 18=x.index (x.index 16) from rfl,cur];exact data.1
    have avoid:=pre a List.mem_cons_self
    have yes:Runs sc u step x v 7:=by
      unfold step
      by_cases h:test z (.le 12 18)
      · have r:¬test z (.le 18 13):=by
          rw [test,e,show z.index 12=j from first] at h
          rw [test,e,show z.index 13=j+1 from last];omega
        exact rd.seq (Runs.yes h (Runs.no r (straight sc u z march) _) _)
      exact (rd.seq (Runs.no h (straight sc u z march) _)).mono (by decide)
    have go:¬test x (.le 20 19):=by rw [test,one,zero];decide
    have keep:Untouched x v 16 19:=by
      refine ⟨?_,rfl,rfl,rfl⟩
      intro i l;simp only [v,z,after,march,act];repeat rw [set_ne _ _ (by omega)]
    have tail:Block v.index (S+3) (stream t u R xs++i::ys):=
      data.2.2.2.copy (fun _ _ _=>keep.same _ (by omega))
    have nx:v.index 16=S+3:=by change x.index 16+3=_;rw [cur]
    obtain ⟨y,run,h,q⟩:=ih tail (by omega) nx first last one zero
      (fun _ m=>pre _ (List.mem_cons_of_mem _ m))
    refine ⟨y,(Runs.again go yes run).mono (by rw [List.length_cons];omega),
      ⟨fun _ l=>(h.same _ l).trans (keep.same _ l),h.field,h.val,h.res⟩,?_⟩
    rw [q,List.length_cons];omega

#print axioms slideRun
#print axioms pushBlock
#print axioms scanRun
end PortStrips.Recede
