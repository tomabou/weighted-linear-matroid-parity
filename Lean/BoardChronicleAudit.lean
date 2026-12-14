import PeelMachine

/-! Exact chronological charge rail for the restricted support peel. The
unweighted command judgement has slack (Run.mono); the new refinement has
none. Each emitted field event is exactly the raw probe at registers 0,1.
Other events are typed RAM/controller effects, not probes to a larger
matrix. Encoding preserves every physical field address unchanged. -/
namespace PortEpoch.Physical.Door
open PeelCode

inductive Ticket where
  | field (row col : Nat)
  | mask (child axis : Nat)
  | write (addr value : Nat)
  | test (lhs rhs : Nat)
  | owner (unit axis : Nat)
  | jump
  deriving DecidableEq

def Ticket.valid (N:Nat) : Ticket→Prop
  | .field i j => i<N ∧ j<N
  | _ => True

def Ticket.pack (N:Nat) : Ticket → Nat×Nat
  | .field i j => (i,j)
  | .mask k i => (N+5*k,i)
  | .write i x => (N+5*i+1,x)
  | .test i j => (N+5*i+2,j)
  | .owner u i => (N+5*u+3,i)
  | .jump => (N+4,0)

def unpack (N:Nat) (p:Nat×Nat) : Ticket :=
  if p.1<N then .field p.1 p.2
  else if (p.1-N)%5=0 then .mask ((p.1-N)/5) p.2
  else if (p.1-N)%5=1 then .write ((p.1-N)/5) p.2
  else if (p.1-N)%5=2 then .test ((p.1-N)/5) p.2
  else if (p.1-N)%5=3 then .owner ((p.1-N)/5) p.2
  else .jump

def Ticket.support : Ticket → Option (Nat×Nat)
  | .field i j => some (i,j)
  | _ => none

def probes (N:Nat) (xs:List (Nat×Nat)) :=
  xs.filterMap (fun x => (unpack N x).support)

variable {N:Nat} {e:Scope} {x y:State} {m:Nat} {c:Cmd} {xs:List Ticket}

theorem Ticket.readback {z:Ticket} (h:z.valid N) : unpack N (z.pack N)=z := by
  cases z with
  | field i j =>
    have hi:i<N:=h.1
    simp [unpack,pack,hi]
  | mask k i =>
    have a:(N+5*k-N)%5=0:=by omega
    have b:(N+5*k-N)/5=k:=by omega
    have c:¬N+5*k<N:=by omega
    simp only [unpack,pack,c,a,b,ite_false,ite_true]
  | write i x =>
    have a:(N+5*i+1-N)%5=1:=by omega
    have b:(N+5*i+1-N)/5=i:=by omega
    have c:¬N+5*i+1<N:=by omega
    simp only [unpack,pack,c,a,b,ite_false,ite_true,Nat.one_ne_zero]
  | test i j =>
    have a:(N+5*i+2-N)%5=2:=by omega
    have b:(N+5*i+2-N)/5=i:=by omega
    have c:¬N+5*i+2<N:=by omega
    simp only [unpack,pack,c,a,b,ite_false,ite_true,show (2:Nat)≠0 by decide,
      show (2:Nat)≠1 by decide]
  | owner i j =>
    have a:(N+5*i+3-N)%5=3:=by omega
    have b:(N+5*i+3-N)/5=i:=by omega
    have c:¬N+5*i+3<N:=by omega
    simp only [unpack,pack,c,a,b,ite_false,ite_true,show (3:Nat)≠0 by decide,
      show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide]
  | jump =>
    have a:(N+4-N)%5=4:=by omega
    have c:¬N+4<N:=by omega
    simp only [unpack,pack,c,a,ite_false,show (4:Nat)≠0 by decide,
      show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide]

theorem decode (h:∀z∈xs, Ticket.valid N z) :
    (xs.map (Ticket.pack N)).map (unpack N)=xs := by
  rw [List.map_map]
  calc
    _ = xs.map id := List.map_congr_left (fun z hz => Ticket.readback (h z hz))
    _ = xs := List.map_id _

theorem projection (h:∀z∈xs, Ticket.valid N z) :
    probes N (xs.map (Ticket.pack N))=xs.filterMap Ticket.support := by
  have k := congrArg (List.filterMap Ticket.support) (decode h)
  simpa only [probes,List.filterMap_map,Function.comp_def] using k

def atomTicket (x:State) : Op → Ticket
  | .set d v => .write (22+d) v
  | .mov d a => .write (22+d) (x.r a)
  | .inc d => .write (22+d) (x.r d+1)
  | .dec d => .write (22+d) (x.r d-1)
  | .get d a => .write (22+d) (x.a (x.r a))
  | .save d a => .write (x.r d) (x.r a)

inductive Audit (e:Scope) : Cmd → State → State → List Ticket → Prop where
  | atom (x:State) (a:Op) (h:a.safe e x) : Audit e (.atom a) x (exec x a) [atomTicket x a]
  | probe (x:State) (up:Bool) (d:Nat) (l:x.r 0<e.N) (r:x.r 1<e.N) :
      Audit e (.probe up d) x (tested e x up d) [.field (x.r 0) (x.r 1)]
  | seq {x y z:State} {l r:Cmd} {xs ys:List Ticket} :
      Audit e l x y xs → Audit e r y z ys → Audit e (l ;;ₘ r) x z (xs++ys)
  | stop {x:State} {i j:Nat} {c:Cmd} (h:x.r j≤x.r i) :
      Audit e (.loop i j c) x x [.test (x.r i) (x.r j)]
  | again {x y z:State} {i j:Nat} {c:Cmd} {xs ys:List Ticket}
      (h:x.r i<x.r j) (body:Audit e c x y xs) (tail:Audit e (.loop i j c) y z ys) :
      Audit e (.loop i j c) x z (.test (x.r i) (x.r j)::(xs++(.jump::ys)))

theorem extract (h:Run e c x y m) : ∃xs,Audit e c x y xs ∧ xs.length≤m := by
  induction h with
  | atom x a h => exact ⟨_,.atom x a h,Nat.le_refl _⟩
  | probe x up d l r => exact ⟨_,.probe x up d l r,Nat.le_refl _⟩
  | stop h => exact ⟨_,.stop h,Nat.le_refl _⟩
  | seq _ _ ih jh =>
    obtain ⟨_,l,ml⟩:=ih
    obtain ⟨_,r,mr⟩:=jh
    exact ⟨_,.seq l r,by rw [List.length_append];omega⟩
  | again h _ _ ih jh =>
    obtain ⟨_,l,ml⟩:=ih
    obtain ⟨_,r,mr⟩:=jh
    exact ⟨_,.again h l r,by simp only [List.length_cons,List.length_append];omega⟩
  | mono _ p ih =>
    obtain ⟨_,r,a⟩:=ih
    exact ⟨_,r,Nat.le_trans a p⟩

theorem Audit.exact (p:Audit e c x y xs) : Run e c x y xs.length := by
  induction p with
  | atom x a h => exact .atom x a h
  | probe x up d l r => exact .probe x up d l r
  | stop h => exact .stop h
  | seq _ _ ih jh => rw [List.length_append];exact .seq ih jh
  | again h _ _ ih jh =>
    simp only [List.length_cons,List.length_append]
    exact (Run.again h ih jh).mono (by omega)

theorem Audit.valid (p:Audit e c x y xs) : ∀z∈xs,Ticket.valid e.N z := by
  induction p with
  | atom x a h => cases a <;> simp [atomTicket,Ticket.valid]
  | probe x up d l r => simp [Ticket.valid,l,r]
  | stop h => simp [Ticket.valid]
  | seq _ _ ih jh =>
    intro z hz
    exact (List.mem_append.mp hz).elim (ih z) (jh z)
  | again h _ _ ih jh =>
    intro z hz
    simp only [List.mem_cons,List.mem_append] at hz
    rcases hz with rfl|m|rfl|m
    · trivial
    · exact ih z m
    · trivial
    exact jh z m

theorem Audit.unique {z:State} {ys:List Ticket} (p:Audit e c x y xs) (r:Audit e c x z ys) :
    y=z ∧ xs=ys := by
  induction p generalizing z ys with
  | atom => cases r; exact ⟨rfl,rfl⟩
  | probe => cases r; exact ⟨rfl,rfl⟩
  | seq _ _ ih jh =>
    cases r with
    | seq u v =>
      obtain ⟨rfl,rfl⟩ := ih u
      obtain ⟨rfl,rfl⟩ := jh v
      exact ⟨rfl,rfl⟩
  | stop h =>
    cases r with
    | stop => exact ⟨rfl,rfl⟩
    | again g _ _ => omega
  | again h _ _ ih jh =>
    cases r with
    | stop g => omega
    | again _ u v =>
      obtain ⟨rfl,rfl⟩ := ih u
      obtain ⟨rfl,rfl⟩ := jh v
      exact ⟨rfl,rfl⟩

#print axioms Audit.unique
#print axioms extract
#print axioms Audit.exact
#print axioms Audit.valid
#print axioms projection
end PortEpoch.Physical.Door
