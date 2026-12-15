import WordAuditExpand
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

def ladder := Plot.loop 17 18 enlarge

/-- End roles are selected before the first entry. Each one-level
expansion consumes exactly one swap, leaving final output in Q. -/
theorem ladder_run {N:Nat} (lo:26<a) (lp:f<P) (lq:f<Q)
    (room:a+(5*N-5)≤T) (space:T+3*D+6*N≤f) (full:N=2^D)
    (rem:Nat) (eq:d+rem=D)
    (shown:Display s d n f a (T+3*rem) (seed rem Q P) (seed rem P Q) Q D) :
    ∃y bill,Paint ladder s y bill ∧ Display y D N f a T P Q Q D ∧
      KeepSlab a f s y ∧ bill+300*(n*n)≤300*(N*N)+1 := by
  induction rem generalizing s n d with
  | zero=>
    have de:d=D:=by omega
    subst d
    have ne:n=N:=shown.dyadic.trans full.symm
    subst n
    have finish:s 18≤s 17:=by rw [shown.stop,shown.level];omega
    exact ⟨s,1,⟨_,.done finish,by decide⟩,by simpa [seed] using shown,
      fun _ _ _=>rfl,by omega⟩
  | succ rem ih=>
    have pos:0<n:=shown.dyadic.symm ▸ Nat.two_pow_pos d
    have cap:2*n≤N:=by
      have hp:=Nat.pow_le_pow_right (show 0<2 by decide) (show d+1≤D by omega)
      rw [Nat.pow_succ,←shown.dyadic,←full] at hp
      omega
    have x:f<seed (rem+1) Q P:=by rcases Select.either (rem+1) Q P with h|h <;>omega
    have y:f<seed (rem+1) P Q:=by rcases Select.either (rem+1) P Q with h|h <;>omega
    obtain ⟨u,go,next,hold⟩:=expand shown lo x y lq (by omega) (by omega)
    rw [seed,seed,show T+3*(rem+1)-3=T+3*rem by omega] at next
    obtain ⟨z,cost,run,ready,kept,fee⟩:=ih (d:=d+1) (by omega) next
    have live:s 17<s 18:=by rw [shown.stop,shown.level];omega
    refine ⟨z,_,Paint.more live go run,ready,hold.trans kept,?_⟩
    have p:0<n*n:=Nat.mul_pos pos pos
    rw [Nat.mul_assoc 2 n,Nat.mul_left_comm n 2] at fee
    omega

def countDown := Plot.loop 17 18 flip

theorem alternate (s:Slots) (n:Nat) (eq:s 17+n=s 18) :
    ∃t,Paint countDown s t (6*n+1) ∧ t 14=seed n (s 15) (s 14) ∧
      t 15=seed n (s 14) (s 15) ∧ t 17=s 18 ∧
      ∀v,v≠14→v≠15→v≠17→v≠20→t v=s v:=by
  induction n generalizing s with
  | zero=>exact ⟨s,⟨_,.done (by omega),by omega⟩,rfl,rfl,by omega,fun _ _ _ _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨x,go,l,r,k,kept⟩:=flip_go s
    have stay:=kept 18 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨y,tail,a,b,c,e⟩:=ih x (by omega)
    rw [l,r] at a b
    exact ⟨y,(Paint.more (i:=17) (j:=18) (by omega) go tail).le (by omega),
      a,b,c.trans stay,fun _ m p q v=>(e _ m p q v).trans (kept _ m p q v)⟩

#print axioms ladder_run
#print axioms alternate
end WordAudit.Foreign.Weave
