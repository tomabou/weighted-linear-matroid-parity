import WordAuditStroke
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

theorem Holds.keep (a:Holds s p xs) (flat:∀i,p≤i→i<p+xs.length→y i=s i) : Holds y p xs := by
  intro d i hit
  have h:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [flat _ (by omega) (by omega)]
  exact a _ _ hit

theorem Holds.join (a:Holds s p xs) (c:Holds s (p+xs.length) ys) : Holds s p (xs++ys):=by
  intro d i hit
  by_cases h:d<xs.length
  · rw [List.getElem?_append_left h] at hit
    exact a _ _ hit
  rw [List.getElem?_append_right (by omega)] at hit
  rw [show p+d=p+xs.length+(d-xs.length) by omega]
  exact c _ _ hit

theorem Holds.one (a:s p=i) : Holds s p [i] := by
  intro d j hit
  cases d with
  | zero=>exact a.trans (Option.some.inj hit)
  | succ=>simp at hit

theorem write_it : write s i j i=j:=by simp [write]
theorem write_not (ne:i≠j) : write s j k i=s i:=by simp [write,ne]

def duplicate (i j:Nat) :=
  copy 6 i ⋈ₛ copy 7 j ⋈ₛ copy 19 j ⋈ₛ scan ⋈ₛ copy j 7

def steady (i:Nat):Prop := i<6 ∨ 9<i ∧ i≠19

theorem twin (s:Slots) (zero:s 2=0) (large:26<s i)
    (sep:10≤j) (small:j≤18)
    (endpt:s i+xs.length=s j) (src:Holds s (s i) xs) :
    ∃t,Paint (duplicate i j) s t ((4*(s 4+s 5)+12)*xs.length+5) ∧
      t j=s j+xs.length ∧ t 6=s j ∧
      Holds t (s i) (xs++xs.map (shift (s 3) (s 5) (s 4))) ∧
      ∀v,steady v→v≠j→(v<s j∨s j+xs.length≤v)→t v=s v:=by
  let a:=write s 6 (s i)
  let b:=write a 7 (s j)
  let c:=write b 19 (s j)
  have aj:a j=s j:=write_not (by omega)
  have bj:b j=s j:=(write_not (by omega)).trans aj
  have first:Paint (copy 6 i) s a 1:=.act _ _
  have second:Paint (copy 7 j) a b 1:=by unfold b;rw [←aj];exact .act _ _
  have third:Paint (copy 19 j) b c 1:=by unfold c;rw [←bj];exact .act _ _
  have keep (v:Nat) (ok:steady v):c v=s v:=by
    unfold steady at ok
    simp [c,b,a,write,show v≠19 by omega,show v≠7 by omega,show v≠6 by omega]
  have left:c 6=s i:=by simp [c,b,a,write]
  have right:c 7=s j:=by simp [c,b,write]
  have stop:c 19=s j:=write_it
  have l:Holds c (c 6) xs:=by
    rw [left];exact src.keep (fun i lo _=>keep i (.inr (by omega)))
  obtain ⟨x,run,one,two,copyDone,fr⟩:=scan_copy c ((keep 2 (.inl (by decide))).trans zero)
    (by omega) (by omega) (by omega) l
  rw [keep 4 (.inl (by decide)),keep 5 (.inl (by decide))] at run
  rw [keep 4 (.inl (by decide)),keep 5 (.inl (by decide)),keep 3 (.inl (by decide)),right] at copyDone
  let y:=write x j (x 7)
  have last:Paint (copy j 7) x y 1:=.act _ _
  have frame (v:Nat) (ok:steady v) (ne:v≠j) (off:v<s j∨s j+xs.length≤v):y v=s v:=by
    have hk:=keep v ok
    unfold steady at ok
    rw [←hk,←fr v (by omega) (by omega)]
    exact write_not ne
  refine ⟨y,(first.join (second.join (third.join (run.join last)))).le (by omega),
    write_it.trans (by omega),(write_not (by omega)).trans (one.trans stop),?_,frame⟩
  apply (src.keep (y:=y) (fun v low high=>frame v (.inr (by omega)) (by omega) (by omega))).join
  rw [endpt]
  exact copyDone.keep (fun i lo _=>write_not (by omega))

def push (i j:Nat) := emitAt i j ⋈ₛ inc i
def front (i j:Nat) := dec i ⋈ₛ emitAt i j

theorem push_one (s:Slots) (near:i≤26) (lo:26<s i) (j:Nat) :
    ∃t,Paint (push i j) s t 2 ∧ t i=s i+1 ∧ t (s i)=s j ∧
      ∀v,v≠i→v≠s i→t v=s v:=by
  let a:=write s (s i) (s j)
  let y:=write a i (a i+1)
  have first:Paint (emitAt i j) s a 1:=.act _ _
  have next:Paint (inc i) a y 1:=.act _ _
  have ai:a i=s i:=write_not (by omega)
  exact ⟨y,first.join next,write_it.trans (by omega),
    (write_not (by omega)).trans write_it, fun _ h q=>(write_not h).trans (write_not q)⟩

theorem front_one (s:Slots) (near:i≤26) (lo:27<s i) (ne:j≠i) :
    ∃t,Paint (front i j) s t 2 ∧ t i=s i-1 ∧ t (s i-1)=s j ∧
      ∀v,v≠i→v≠s i-1→t v=s v:=by
  let a:=write s i (s i-1)
  let y:=write a (a i) (a j)
  have first:Paint (dec i) s a 1:=.act _ _
  have next:Paint (emitAt i j) a y 1:=.act _ _
  have ai:a i=s i-1:=write_it
  refine ⟨y,first.join next,(write_not (by omega)).trans ai,?_,?_⟩
  · rw [←ai];exact write_it.trans (write_not ne)
  intro v h q
  exact (write_not (by omega)).trans (write_not h)

def appendAt (i:Nat) : List Nat→Plot
  | []=>copy i i
  | a::as=>push i a ⋈ₛ appendAt i as

def insertAt (i:Nat) : List Nat→Plot
  | []=>copy i i
  | a::as=>insertAt i as ⋈ₛ front i a

theorem nop (s:Slots) (i:Nat) : Paint (copy i i) s s 1:=by
  have eq:action s (.mov (.reg i) (.reg i))=s:=by
    funext j;by_cases h:j=i <;>simp [action,write,target,result,port,h]
  have ev:=Paint.act s (.mov (.reg i) (.reg i))
  rw [eq] at ev;exact ev

theorem push_many (s:Slots) (near:i≤26) (lo:26<s i)
    (src:∀j∈xs,j≤26 ∧ j≠i) :
    ∃t,Paint (appendAt i xs) s t (2*xs.length+1) ∧
      t i=s i+xs.length ∧ Holds t (s i) (xs.map s) ∧
      ∀v,v≠i→(v<s i∨s i+xs.length≤v)→t v=s v:=by
  induction xs generalizing s with
  | nil=>exact ⟨s,nop s i,rfl,by simp [Holds],fun _ _ _=>rfl⟩
  | cons a xs ih=>
    obtain ⟨x,p,up,wrote,hold⟩:=push_one s near lo a
    obtain ⟨t,q,td,haveAll,frame⟩:=ih x (by omega)
      (fun j mj=>src j (List.mem_cons_of_mem _ mj))
    have same:xs.map x=xs.map s:=by
      apply List.map_congr_left
      intro j mj
      obtain ⟨h,n⟩:=src j (List.mem_cons_of_mem _ mj)
      exact hold _ n (by omega)
    rw [same,up] at haveAll
    rw [List.map_cons,List.length_cons]
    refine ⟨t,(p.join q).le (by omega),by omega,?_,?_⟩
    · have head:t (s i)=s a:=(frame _ (by omega) (by omega)).trans wrote
      exact (Holds.one head).join haveAll
    intro j ne off
    exact (frame _ ne (by omega)).trans (hold _ ne (by omega))

theorem front_many (s:Slots) (near:i≤26) (lo:26+xs.length<s i)
    (src:∀j∈xs,j≤26 ∧ j≠i) :
    ∃t,Paint (insertAt i xs) s t (2*xs.length+1) ∧
      t i=s i-xs.length ∧ Holds t (s i-xs.length) (xs.map s) ∧
      ∀v,v≠i→(v<s i-xs.length∨s i≤v)→t v=s v:=by
  induction xs generalizing s with
  | nil=>exact ⟨s,nop s i,rfl,by simp [Holds],fun _ _ _=>rfl⟩
  | cons a xs ih=>
    rw [List.length_cons] at lo
    obtain ⟨x,p,down,stored,hold⟩:=ih s (by omega)
      (fun j mj=>src j (List.mem_cons_of_mem _ mj))
    obtain ⟨ha,ne⟩:=src a List.mem_cons_self
    obtain ⟨t,q,td,write,frame⟩:=front_one x near (by omega) ne
    rw [List.map_cons,List.length_cons]
    refine ⟨t,(p.join q).le (by omega),by omega,?_,?_⟩
    · have head:t (s i-(xs.length+1))=s a:=by
        rw [show s i-(xs.length+1)=x i-1 by omega,write,hold _ ne (by omega)]
      apply (Holds.one head).join
      rw [List.length_singleton,show s i-(xs.length+1)+1=s i-xs.length by omega]
      exact stored.keep (fun j low _=>frame _ (by omega) (by omega))
    intro j n off
    exact (frame _ n (by omega)).trans (hold _ n (by omega))

#print axioms front_many
#print axioms push_many
#print axioms twin
end WordAudit.Foreign.Weave
