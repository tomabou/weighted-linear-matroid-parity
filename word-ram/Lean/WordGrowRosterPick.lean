import WordAuditStroke

/-! Two non-overlapping, linearly scanned ranges. Codes operate on words in
the ordinary memory and never jump to a table-generated address. -/
namespace WordAudit.Foreign.Weave.Roster
set_option maxHeartbeats 350000
set_option maxRecDepth 4400
variable {s t u:Slots} {d a r j n x z e m:Nat} {xs ys:List Nat}

/-- Source list represented as a contiguous string of ordinary words. -/
def Fetch (s:Slots) (a:Nat) (xs:List Nat):Prop:=
  ∀j x,xs[j]?=some x → s (a+j)=x

theorem Fetch.first (f:Fetch s a (x::xs)):s a=x:=f 0 x rfl

theorem Fetch.drop (f:Fetch s a (x::xs)):Fetch s (a+1) xs:=by
  intro j y h
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact f (j+1) y h

theorem Fetch.split (f:Fetch s a (xs++ys)):Fetch s a xs ∧ Fetch s (a+xs.length) ys:=by
  constructor
  · intro j x t
    have lt:=List.getElem?_eq_some_iff.mp t
    apply f
    rw [List.getElem?_append_left lt.choose,t]
  intro j x t
  rw [Nat.add_assoc]
  apply f
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,t]

def safe (i:Nat):Prop:=i<21 ∨ 23<i

structure Wrote (s t:Slots) (d:Nat) (xs:List Nat):Prop where
  now:Fetch t d xs
  frame:∀i,safe i→(i<d ∨ d+xs.length≤i)→t i=s i

theorem Wrote.empty (s:Slots) (d:Nat):Wrote s s d []:=
  ⟨by intro j x; simp, fun _ _ _=>rfl⟩

theorem Wrote.reg (f:Wrote s t d xs) (start:26<d) (h:safe r) (lo:r≤26):
    t r=s r:=f.frame _ h (.inl (by omega))

theorem Wrote.merge (f:Wrote s t d xs) (g:Wrote t u (d+xs.length) ys) (lo:26<d):
    Wrote s u d (xs++ys):=by
  constructor
  · intro i x h
    by_cases q:i<xs.length
    · rw [List.getElem?_append_left q] at h
      rw [g.frame _ (.inr (by omega)) (.inl (by omega))]
      exact f.now i x h
    rw [List.getElem?_append_right (by omega)] at h
    have z:=g.now _ x h
    rwa [show d+xs.length+(i-xs.length)=d+i by omega] at z
  intro i h q
  rw [List.length_append] at q
  exact (g.frame i h (by omega)).trans (f.frame i h (by omega))

theorem Wrote.transport (f:Wrote s t d xs) (src:Fetch s a ys)
    (lo:26<a) (apart:d+xs.length≤a ∨ a+ys.length≤d):Fetch t a ys:=by
  intro i x h
  have lt: i<ys.length:=(List.getElem?_eq_some_iff.mp h).choose
  rw [f.frame _ (.inr (by omega)) (by omega)]
  exact src i x h

def stash:=emitAt 22 23 ⋈ₛ inc 22

theorem stashRun (src:s 23=x) (dst:s 22=d) (lo:26<d):
    ∃t,Paint stash s t 2 ∧ Wrote s t d [x] ∧ t 21=s 21 ∧ t 22=d+1:=by
  let v:=write s d x
  let w:=write v 22 (d+1)
  have put:Paint (emitAt 22 23) s v 1:=by
    unfold v;rw [←dst,←src];exact .act _ _
  have vv:v 22=d:=by simp [v,write,show 22≠d by omega,dst]
  have step:Paint (inc 22) v w 1:=by
    unfold w;rw [←vv];exact .act _ _
  refine ⟨w,put.join step,⟨?_,?_⟩,?_,rfl⟩
  · intro j i h
    have e:j=0:=by have q: j<[x].length:=(List.getElem?_eq_some_iff.mp h).choose;simp at q;omega
    subst j
    simp only [List.getElem?_cons_zero,Option.some.injEq] at h
    simp [w,v,write,show d≠22 by omega,h]
  · intro i l q
    unfold safe at l
    simp only [List.length_singleton] at q
    simp [w,v,write,show i≠22 by omega,show i≠d by omega]
  simp [w,v,write,show 21≠d by omega]

def choose (z x:Nat):List Nat:=if x=z then [] else [x]
def accept (r:Nat):Plot := .test 23 r (.test r 23 (clear 23) stash) stash

theorem acceptRun (src:s 23=x) (dst:s 22=d) (lo:26<d) (key:s r=z):
    ∃t,Paint (accept r) s t 6 ∧ Wrote s t d (choose z x) ∧ t 21=s 21 ∧
      t 22=d+(choose z x).length:=by
  by_cases eq:x=z
  · have run:Paint (clear 23) s (write s 23 0) 1:=.act _ _
    have a:Paint (accept r) s (write s 23 0) 6:=
      (Paint.branch_yes (by omega) (Paint.branch_yes (by omega) run)).le (by decide)
    simp only [choose,eq,ite_true,List.length_nil,Nat.add_zero]
    refine ⟨_,a,⟨by intro j i;simp,?_⟩,rfl,dst⟩
    intro i h _
    unfold safe at h
    simp [write,show i≠23 by omega]
  obtain ⟨t,run,wr,same,adv⟩:=stashRun src dst lo
  simp only [choose,ite_eq_right eq,List.length_singleton]
  refine ⟨t,?_,wr,same,adv⟩
  by_cases lt:x<z
  · exact (Paint.branch_yes (by omega) (Paint.branch_no (by omega) run)).le (by decide)
  exact (Paint.branch_no (by omega) run).le (by decide)

def compose (B D N E:List Nat) (skip retR retC newR newC:Nat):List Nat:=
  B ++ choose skip newR ++ (D.filter (· != retR)) ++ N ++ choose skip newC ++ (E.filter (· != retC))

#print axioms acceptRun
end WordAudit.Foreign.Weave.Roster
