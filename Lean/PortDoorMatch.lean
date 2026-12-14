import PortDoorDriver
import PortDoorPeel
namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

open StencilPivotQueue (Pairs words copy)
def expose : List Atom := [.get 29 28,.inc 28,.get 20 28,.inc 28]
def seat := block expose ;;ₚ join
def tileAssign := loop (.le 27 28) seat
variable {pairs:Pairs} {mate:Nat→Nat}

theorem exposeRun (sc:Scalars P) (u:Input F P) (a:x.index 28=K) (high:49≤K) :
    ∃y,Runs sc u (block expose) x y 4 ∧ Untouched x y 20 29 ∧
      y.index 26=x.index 26 ∧ y.index 27=x.index 27 ∧ y.index 28=K+2 ∧
      y.index 29=x.index K ∧ y.index 20=x.index (K+1):=by
  let y:=after sc x expose
  have eq:y.index 20=x.index (K+1):=by
    change ((setI (setI x 29 (x.index (x.index 28))) 28 (x.index 28+1)).index (x.index 28+1))=_
    rw [a,set_ne _ _ (by omega),set_ne _ _ (by omega)]
  exact ⟨y,straight sc u x expose,⟨by
    intro i b
    unfold y
    simp only [expose,after,act]
    repeat rw [set_ne _ _ (by omega)],rfl,rfl,rfl⟩,rfl,rfl,congrArg (·+2) a,
      congrArg x.index a,eq⟩

theorem seatRun (sc:Scalars P) (u:Input F P) (a:x.index 28=K) (d:x.index 26=U)
    (hi:49≤U) (lo:U+N≤K) (p:x.index K=i) (q:x.index (K+1)=j)
    (ni:i<N) (nj:j<N) (ne:i≠j) :
    ∃y,Runs sc u seat x y (8*N+16) ∧ Keep x y 10 29 U (U+N) ∧
      y.index 26=U ∧ y.index 27=x.index 27 ∧ y.index 28=K+2 ∧
      ∀k,y.index (U+k)=if k=i then j+1 else if k=j then i+1 else x.index (U+k) := by
  obtain ⟨v,r,e,b,g,t,l,m⟩:=exposeRun sc u a (by omega)
  obtain ⟨y,rx,f,o⟩:=joinRun sc u (b.trans d) (l.trans p) (m.trans q) hi ni nj ne
  exact ⟨_,(r.seq rx).mono (by omega),⟨fun i a h=>(f.same _ (by omega) h).trans (e.same _ (by omega)),
    f.field.trans e.field,f.val.trans e.val,f.res.trans e.res⟩,
    (f.same _ (by decide) (by omega)).trans (b.trans d),
    (f.same _ (by decide) (by omega)).trans g,
    (f.same _ (by decide) (by omega)).trans t,
    fun k=>by rw[o,e.same _ (by omega)]⟩

def includes (pairs:Pairs) (i:Nat) := ∃b∈pairs, i=b.1 ∨ i=b.2
def wired (pairs:Pairs) (N:Nat) (mate:Nat→Nat) :=
  ∀b∈pairs,b.1<N ∧ b.2<N ∧ b.1≠b.2 ∧ mate b.1=b.2 ∧ mate b.2=b.1

theorem tileAssignRun (sc:Scalars P) (u:Input F P) (a:x.index 28=K)
    (b:x.index 27=K+2*pairs.length) (d:x.index 26=U)
    (hi:49≤U) (lo:U+N≤K) (p:words (PortChart.tape x) K pairs)
    (q:wired pairs N mate) :
    ∃y,Runs sc u tileAssign x y (pairs.length*(8*N+18)+1) ∧ Keep x y 10 29 U (U+N) ∧
      ∀i,i<N→(x.index (U+i)=mate i+1 ∨ includes pairs i)→y.index (U+i)=mate i+1:=by
  induction pairs generalizing x K with
  | nil =>
    have stop:test x (.le 27 28):=by rw [test,a,b];simp
    refine ⟨x,(Runs.stop sc u stop seat).mono (by simp),⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩,?_⟩
    intro i _ h
    exact h.resolve_right (by simp[includes])
  | cons h tail ih =>
    rw [List.length_cons] at b ⊢
    have go:¬test x (.le 27 28):=by rw [test,a,b];omega
    obtain ⟨i,j⟩:=h
    obtain ⟨mi,mj,ne,fwd,bwd⟩:=q (i,j) List.mem_cons_self
    change x.index K=i ∧ x.index (K+1)=j ∧ words (PortChart.tape x) (K+2) tail at p
    obtain ⟨v,r,e,d₁,g,t,h⟩:=seatRun sc u a d hi lo p.1 p.2.1 mi mj ne
    have w:words (PortChart.tape v) (K+2) tail:=copy p.2.2 (fun l m _=>e.same l (by omega) (by omega))
    obtain ⟨y,s,f,o⟩:=ih t (g.trans (by omega)) d₁ (by omega) w
      (fun k m=>q k (List.mem_cons_of_mem _ m))
    refine ⟨_,(Runs.again go r s).mono (by rw[Nat.succ_mul tail.length];omega),e.trans f,?_⟩
    intro l ml h₁
    apply o _ ml
    rw [h]
    by_cases aa:l=i
    · exact .inl (by rw[ite_eq_left aa,aa,fwd])
    rw [ite_eq_right aa]
    by_cases bb:l=j
    · exact .inl (by rw[ite_eq_left bb,bb,bwd])
    rw [ite_eq_right bb]
    rcases h₁ with e₁|⟨b,hb,g⟩
    · exact .inl e₁
    rcases List.mem_cons.mp hb with rfl|v
    · exact False.elim (g.elim aa bb)
    exact .inr ⟨_,v,g⟩

theorem matchingRun (sc:Scalars P) (u:Input F P) (a:x.index 28=K)
    (b:x.index 27=K+2*rs.length) (d:x.index 26=U)
    (hi:49≤U) (lo:U+N≤K) (p:words (PortChart.tape x) K pairs)
    (q:pairs.Perm (rs.map (fun i=>(i,mate i))))
    (nd:(rs++cs).Nodup) (lim:∀i∈rs++cs,i<N)
    {A₀:Nat→Nat→F} (pa:ParityNonzero.Pair A₀ rs cs mate) :
    ∃y,Runs sc u tileAssign x y (rs.length*(8*N+18)+1) ∧ Keep x y 10 29 U (U+N) ∧
      ∀i∈rs++cs,y.index (U+i)=mate i+1:=by
  have g:pairs.length=rs.length:=q.length_eq.trans (List.length_map ..)
  have wire:wired pairs N mate:=by
    intro e m
    obtain ⟨i,h,rfl⟩:=List.mem_map.mp (q.mem_iff.mp m)
    obtain ⟨m₁,v,_⟩:=pa.row i h
    exact ⟨lim _ (List.mem_append_left _ h),lim _ (List.mem_append_right _ m₁),
      (List.nodup_append.mp nd).2.2 i h (mate i) m₁,rfl,v⟩
  obtain ⟨y,r,k,h⟩:=tileAssignRun sc u a (b.trans (by rw[g])) d hi lo p wire
  rw [g] at r
  refine ⟨_,r,k,?_⟩
  intro i m
  refine h i (lim i m) (.inr ?_)
  rcases List.mem_append.mp m with e|e
  · exact ⟨_,q.mem_iff.mpr (List.mem_map_of_mem e),.inl rfl⟩
  obtain ⟨mi,inv⟩:=pa.col i e
  exact ⟨_,q.mem_iff.mpr (List.mem_map_of_mem mi),.inr inv.symm⟩

#print axioms exposeRun
#print axioms seatRun
#print axioms tileAssignRun
#print axioms matchingRun
end PortDoorExec
