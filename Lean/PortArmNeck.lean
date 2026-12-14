import PortArmPick
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Inherit the *actual* neck edge. Encode a null predecessor as zero
and recover a genuine predecessor label by following its raw slot. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open ForestLine.Executable (Book Desk Cutout trim)
namespace Stack
variable {s : Book P} {z₀ z₁ xs ys : List Nat} {E H V J a c d e h r : Nat}

open PortRoster.Stem (encode)
variable {w : Cutout}

structure Inlet (T N : Nat) (x : Ctrl F P) (s : Book P) (w : Cutout) : Prop where
  root : s.tipKey w<N
  leader : x.index 26=owner T N (s.tipKey w)
  previous : x.index 28=pointer T (s.before w)
  parent : x.index 24=encode (s.before w)
  gate : x.index 25=s.mouth w

structure Sound (N : Nat) (s : Book P) (w : Cutout) : Prop where
  nonempty : 0<w.xs.length+w.ys.length
  prev : s.prev (s.g.block w.neck)=s.before w
  fit : ∀ i,s.before w=some i → i<N

def inheritEdge : List Atom :=
  [.get 26 26,.get 27 27,.inc 27,.get 28 27,.inc 27,.get 25 27]
def decode := fork (.le 28 11) (block [.lit 24 0]) (block [.mov 24 28,.inc 24,.get 24 24])
def recover := pick ;;ₚ block inheritEdge ;;ₚ decode


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem edgeRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (d : Directory T N x s) (ok : Sound N s w) (choice : Choice T N x s w) :
    ∃ y, Runs sc u (block inheritEdge) x y 6 ∧ Untouched x y 24 28 ∧ s.tipKey w<N ∧
      y.index 26=owner T N (s.tipKey w) ∧ y.index 28=pointer T (s.before w) ∧
      y.index 25=s.mouth w := by
  obtain ⟨⟨k,small,tip,here⟩,hn,neck⟩ := choice
  let p := owner T N (s.g.block w.neck)
  have lk : x.index (slot T w.neck)=p := d.slots.addr _ hn
  have l1 : x.index (p+1)=pointer T (s.before w) := by
    unfold p;rw [d.links.prev _ (d.slots.bounded _ hn),ok.prev]
  have l2 : x.index (p+1+1)=s.mouth w := d.links.gate _ (d.slots.bounded _ hn)
  have z : 36<p := by unfold p owner;omega
  have big : 36<slot T w.neck := by unfold slot;omega
  let y := after sc x inheritEdge
  refine ⟨y,straight sc u _ _,⟨?_,rfl,rfl,rfl⟩,by rw [tip];exact d.slots.bounded _ small,
    ?_,?_,?_⟩
  · intro j h;simp only [y,inheritEdge,after,act];repeat rw [set_ne _ _ (by omega)]
  all_goals simp [y,inheritEdge,after,act,setI,put,tip,here,neck,lk,l1,l2,d.slots.addr _ small,
    show slot T w.neck≠26 by omega,show p+1≠26 by omega,show p+1≠27 by omega,
    show p+1+1≠26 by omega,show p+1+1≠27 by omega,show p+1+1≠28 by omega]

theorem decodeRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (d : Directory T N x s) (ok : Sound N s w)
    (link : x.index 28=pointer T (s.before w)) (zero : x.index 11=0) :
    ∃ y, Runs sc u decode x y 5 ∧ Untouched x y 24 24 ∧ y.index 24=encode (s.before w) := by
  cases p : s.before w with
  | none =>
    have h : test x (.le 28 11) := by rw [test,link,p,pointer,zero];omega
    exact ⟨_,(Runs.yes h (straight sc u _ [.lit 24 0]) _).mono (by decide),
      ⟨fun j l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,set_eq _ _ _⟩
  | some k =>
    have big : 36<slot T k := by unfold slot;omega
    have h : ¬test x (.le 28 11) := by rw [test,link,p,pointer,zero];omega
    let y := after sc x [.mov 24 28,.inc 24,.get 24 24]
    refine ⟨y,Runs.no h (straight sc u _ _) _,⟨?_,rfl,rfl,rfl⟩,?_⟩
    · intro j l;simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
    simp [y,after,act,setI,put,link,p,pointer,show slot T k+1≠24 by omega,
      d.slots.name _ (ok.fit _ p),encode]

theorem recoverRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (d : Directory T N x s) (ok : Sound N s w) (c : Cursor T N x w) :
    ∃ y, Runs sc u recover x y 18 ∧ Untouched x y 24 28 ∧ Inlet T N y s w := by
  obtain ⟨z,e,m,choice⟩ := pickRun sc u s low c ok.nonempty
  have d' := d.copy (y:=z) (fun _ l _=>m.same _ (by omega))
  obtain ⟨v,f,n,h,leader,prev,gate⟩ := edgeRun sc u low d' ok choice
  have d'' := d'.copy (y:=v) (fun _ l _=>n.same _ (by omega))
  have zero := (n.same 11 (by decide)).trans ((m.same _ (by decide)).trans c.zero)
  obtain ⟨y,g,p,parent⟩ := decodeRun sc u low d'' ok prev zero
  exact ⟨y,e.seq (f.seq g),⟨fun j a=>(p.same _ (by omega)).trans
    ((n.same _ a).trans (m.same _ (by omega))),p.field.trans (n.field.trans m.field),
    p.val.trans (n.val.trans m.val),p.res.trans (n.res.trans m.res)⟩,
    h,(p.same _ (by decide)).trans leader,(p.same _ (by decide)).trans prev,
    parent,(p.same _ (by decide)).trans gate⟩

#print axioms recoverRun
end Stack
end PortArm
