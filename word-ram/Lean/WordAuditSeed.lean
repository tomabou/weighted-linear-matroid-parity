import WordAuditLadder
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

def linear : List Atom→Plot
  | []=>copy 9 9
  | h::t=>Plot.op h ⋈ₛ linear t

def feed (s:Slots) : List Atom→Slots
  | []=>s
  | h::t=>feed (action s h) t

theorem linear_run (s:Slots) (atoms:List Atom) :
    Paint (linear atoms) s (feed s atoms) (atoms.length+1) := by
  induction atoms generalizing s with
  | nil=>exact nop s 9
  | cons a as ih=>
    rw [List.length_cons,show as.length+1+1=1+(as.length+1) by omega]
    exact (Paint.act _ _).join (ih _)

def opening : List Atom :=
  [.zero 2,.zero 4,.inc 4,.mov (.reg 5) (.reg 4),.inc 5,.inc 5,
   .mov (.reg 11) (.reg 10),.mov (.reg 13) (.reg 12),.mov (.reg 16) (.reg 15),.zero 17]

def prelude := linear opening ⋈ₛ countDown ⋈ₛ clear 17 ⋈ₛ appendAt 13 [16,2,2]

structure Begin (s:Slots) (f a t P Q D:Nat) : Prop where
  cut:s 3=f
  jobs:s 10=a
  top:s 12=t+3*D
  left:s 14=P
  right:s 15=Q
  stop:s 18=D

theorem begin_run (h:Begin s f a T P Q D) (lo:26<a)
    (mid:a≤T) (upper:T+3*D+3≤f) :
    ∃u,Paint prelude s u (6*D+20) ∧
      Display u 0 1 f a (T+3*D) (seed D Q P) (seed D P Q) Q D ∧ KeepSlab a f s u:=by
  let x:=feed s opening
  have fill:Paint (linear opening) s x 11:=linear_run _ _
  have fin:x 18=D:=h.stop
  have level:x 17=0:=rfl
  obtain ⟨y,e,l,r,_,k⟩:=alternate x D (by omega)
  let z:=write y 17 0
  have reset:Paint (clear 17) y z 1:=.act _ _
  have keep (i:Nat) (h1:i≠14) (h2:i≠15) (h3:i≠17) (h4:i≠20):z i=x i:=
    (write_not h3).trans (k _ h1 h2 h3 h4)
  have zLeft:z 14=seed D Q P:=by
    rw [←h.right,←h.left]
    exact (write_not (by decide)).trans l
  have zRight:z 15=seed D P Q:=by
    rw [←h.right,←h.left]
    exact (write_not (by decide)).trans r
  have stable (i:Nat) (hi:26<i):z i=s i:=by
    rw [keep _ (by omega) (by omega) (by omega) (by omega)]
    simp only [x,opening,feed,action,target,port]
    repeat rw [write_not (by omega)]
  have ptr:z 13=T+3*D:=(keep 13 (by decide) (by decide) (by decide) (by decide)).trans h.top
  have ref:z 16=Q:=(keep 16 (by decide) (by decide) (by decide) (by decide)).trans h.right
  have ez:z 2=0:=(keep 2 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨u,run,last,tree0,fr⟩:=push_many (i:=13) (xs:=[16,2,2]) z (by decide) (by omega) (by simp)
  simp only [List.length_cons,List.length_nil,ptr] at run last fr
  simp only [List.map_cons,List.map_nil,ptr,ez,ref] at tree0
  have hold (i:Nat) (ne:i≠13) (sm:i≤26):u i=z i:=fr i ne (by omega)
  have keep' (i:Nat) (sm:i≤26) (ne:i≠13) (h1:i≠14) (h2:i≠15) (h3:i≠17) (h4:i≠20):u i=x i:=
    (hold _ ne sm).trans (keep _ h1 h2 h3 h4)
  refine ⟨u,(fill.join (e.join (reset.join run))).le (by omega),
    ⟨(hold _ (by decide) (by decide)).trans ez,?_,?_,?_,?_,?_,?_,last,
      (hold _ (by decide) (by decide)).trans zLeft,(hold _ (by decide) (by decide)).trans zRight,
      (hold _ (by decide) (by decide)).trans ref,(hold _ (by decide) (by decide)).trans write_it,
      ?_,by simp [agenda,Holds],tree0,rfl⟩,?_⟩
  · exact (keep' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.cut
  · exact keep' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact keep' 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact (keep' 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.jobs
  · exact (keep' 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.jobs
  · exact (keep' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.top
  · exact (keep' 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans fin
  intro i low off
  exact (fr _ (by omega) (by omega)).trans (stable _ low)

#print axioms begin_run
end WordAudit.Foreign.Weave
