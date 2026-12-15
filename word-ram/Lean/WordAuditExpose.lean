import WordAuditSeed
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

def clearing : List Atom :=
  [.mov (.reg 8) (.reg 15),.mov (.reg 21) (.reg 15),.mov (.reg 22) (.reg 15),
   .mov (.reg 13) (.reg 12),.mov (.reg 12) (.reg 11),.mov (.reg 11) (.reg 10),
   .mov (.reg 23) (.reg 10)]

def expose := clear 17 ⋈ₛ countDown ⋈ₛ linear clearing ⋈ₛ add 22 4

structure Laid (s:Slots) (a t P Q D N:Nat) : Prop where
  zero:s 2=0
  head:s 11=a
  limit:s 12=a+(5*N-5)
  record:s 13=t
  active:s 8=seed D P Q
  copy:s 21=s 8
  upper:s 22=s 8+N
  frozen:s 23=a
  slots:Holds s a (agenda D P Q N)
  links:Holds s t (tree D Q N t)

theorem end_run (h:Display s D N f a T P Q Q D) (lo:26<a)
    (mid:a≤T) :
    ∃u,Paint expose s u (6*D+4*N+12) ∧ Laid u a T P Q D N ∧ ∀i,26<i→u i=s i:=by
  let x:=write s 17 0
  have clear':Paint (clear 17) s x 1:=.act _ _
  have eq:x 17+D=x 18:=by change 0+D=s 18;rw [h.stop,Nat.zero_add]
  obtain ⟨y,e,_,r,_,k⟩:=alternate x D eq
  have pos:y 15=seed D P Q:=by rw [←h.left,←h.right];exact r
  have same (i:Nat) (h1:i≠14) (h2:i≠15) (h3:i≠17) (h4:i≠20):y i=s i:=
    (k i h1 h2 h3 h4).trans (write_not h3)
  let z:=feed y clearing
  have move:Paint (linear clearing) y z 8:=linear_run _ _
  have old (i:Nat) (hi:26<i):z i=s i:=by
    simp only [z,clearing,feed,action,target,port]
    repeat rw [write_not (by omega)]
    exact same _ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u,run,finish,_,kept⟩:=addition (i:=22) (j:=4) z (by decide) (by decide) (by decide)
  have qty:z 4=N:=(same 4 (by decide) (by decide) (by decide) (by decide)).trans h.qty
  have cursor:z 11=a:=(same 10 (by decide) (by decide) (by decide) (by decide)).trans h.jobs
  have cap:z 12=a+(5*N-5):=(same 11 (by decide) (by decide) (by decide) (by decide)).trans h.finish
  have tree:z 13=T:=(same 12 (by decide) (by decide) (by decide) (by decide)).trans h.entry
  have zero:z 2=0:=(same 2 (by decide) (by decide) (by decide) (by decide)).trans h.zero
  have raw (i:Nat) (hi:26<i):u i=s i:=(kept i (by omega) (by omega)).trans (old _ hi)
  rw [qty] at run finish
  refine ⟨u,(clear'.join (e.join (move.join run))).le (by omega),
    ⟨(kept _ (by decide) (by decide)).trans zero,(kept _ (by decide) (by decide)).trans cursor,
      (kept _ (by decide) (by decide)).trans cap,(kept _ (by decide) (by decide)).trans tree,
      (kept _ (by decide) (by decide)).trans pos,?_,?_,
      (kept _ (by decide) (by decide)).trans cursor,
      h.work.keep (fun i v _=>raw i (by omega)),h.links.keep (fun i v _=>raw i (by omega))⟩,raw⟩
  · rw [kept 21 (by decide) (by decide),kept 8 (by decide) (by decide)];rfl
  rw [finish,kept 8 (by decide) (by decide)];rfl

def program := prelude ⋈ₛ ladder ⋈ₛ expose
def cost (N D:Nat) := 300*(N*N)+4*N+12*D+33

theorem first (h:Begin s f a T P Q D) (lo:26<a) (lp:f<P) (lq:f<Q)
    (room:a+(5*N-5)≤T) (space:T+3*D+6*N≤f) (full:N=2^D) :
    ∃u,Paint program s u (cost N D) ∧ Laid u a T P Q D N ∧ KeepSlab a f s u:=by
  have pos:0<N:=full.symm ▸ Nat.two_pow_pos D
  obtain ⟨x,start,showing,keep⟩:=begin_run h lo (by omega) (by omega)
  obtain ⟨y,bill,run,ready,safe,fee⟩:=ladder_run lo lp lq room space full D (Nat.zero_add D) showing
  obtain ⟨u,done,out,final⟩:=end_run ready lo (by omega)
  exact ⟨u,(start.join (run.join done)).le (by unfold cost;omega),out,
    fun i hi side=>(final i hi).trans ((keep.trans safe) i hi side)⟩

theorem narrow : peak program ≤ 23 := by decide

#print axioms first
#print axioms narrow
end WordAudit.Foreign.Weave
