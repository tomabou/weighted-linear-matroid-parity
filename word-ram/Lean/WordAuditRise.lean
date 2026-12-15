import WordAuditClimb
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

def rise := duplicate 10 11 ⋈ₛ copy 20 15 ⋈ₛ add 20 4 ⋈ₛ copy 21 20 ⋈ₛ add 21 4 ⋈ₛ
  appendAt 11 [15,20,14,20,21]

theorem rise_once (s:Slots) (zero:s 2=0) (fence:s 3=f) (size:s 4=n)
    (qty:s 5=6*n-3) (left:s 14=p) (right:s 15=q) (low:s 10=t) (endpt:s 11=t+(5*n-5))
    (src:Holds s t (agenda d p q n)) (base:26<t) (lp:f<p) (lq:f<q)
    (exactN:n=2^d) :
    ∃y,Paint rise s y (twinBill n (6*n-3) (5*n-5)+8*n+17) ∧
      y 11=t+(5*(2*n)-5) ∧ Holds y t (agenda (d+1) q p (2*n)) ∧
      ∀i,stable i→i≠11→(i<t∨t+(5*(2*n)-5)≤i)→y i=s i:=by
  have large:0<n:=exactN.symm ▸ Nat.two_pow_pos d
  have span:=Agenda.agenda_size d p q n
  have len:(agenda d p q n).length=5*n-5:=by omega
  obtain ⟨a,run,tail,_,moved,keep⟩:=twin (i:=10) (j:=11) (xs:=agenda d p q n)
    s zero (by omega) (by decide) (by decide) (by omega) (by rw [low];exact src)
  rw [len,size,qty] at run
  rw [low,fence,size,qty] at moved
  rw [len] at tail keep
  have hold (j:Nat) (hj:stable j) (ne:j≠11) (lt:j≤26):a j=s j:=
    keep _ (fixed hj) ne (by omega)
  have width:a 4=n:=(hold 4 (by unfold stable;decide) (by decide) (by decide)).trans size
  have l:a 14=p:=(hold 14 (by unfold stable;decide) (by decide) (by decide)).trans left
  have r:a 15=q:=(hold 15 (by unfold stable;decide) (by decide) (by decide)).trans right
  let b:=write a 20 q
  have save:Paint (copy 20 15) a b 1:=by unfold b;rw [←r];exact .act _ _
  obtain ⟨c,e1,u,_,k1⟩:=addition (i:=20) (j:=4) b (by decide) (by decide) (by decide)
  have cw:c 4=n:=(k1 _ (by decide) (by decide)).trans width
  have mid:c 20=q+n:=by rw [u,show b 4=n from width,show b 20=q from write_it]
  let d':=write c 21 (q+n)
  have save₂:Paint (copy 21 20) c d' 1:=by unfold d';rw [←mid];exact .act _ _
  obtain ⟨w,e2,v,_,k2⟩:=addition (i:=21) (j:=4) d' (by decide) (by decide) (by decide)
  rw [show b 4=n from width] at e1
  rw [show d' 4=n from cw] at e2 v
  have top:w 21=q+2*n:=by rw [v,show d' 21=q+n from write_it];omega
  have center:w 20=q+n:=(k2 _ (by decide) (by decide)).trans mid
  have old (i:Nat) (ok:stable i):w i=a i:=by
    unfold stable at ok
    rw [k2 _ (by omega) (by omega)]
    unfold d';rw [write_not (by omega),k1 _ (by omega) (by omega)]
    exact write_not (by omega)
  have eq:w 11=t+(5*n-5)+(5*n-5):=by rw [old _ (by unfold stable;decide)];omega
  obtain ⟨y,ins,head,triple,rest⟩:=push_many (i:=11) (xs:=[15,20,14,20,21]) w (by decide)
    (by omega) (by simp)
  simp only [List.length_cons,List.length_nil,eq] at head rest
  simp only [List.length_cons,List.length_nil] at ins
  simp only [List.map_cons,List.map_nil,top,center,eq,show w 15=q from
    (old 15 (by unfold stable;decide)).trans r,show w 14=p from
    (old 14 (by unfold stable;decide)).trans l] at triple
  have still (i:Nat) (ok:stable i) (ne:i≠11)
      (off:i<t+(5*n-5)+(5*n-5)∨t+(5*(2*n)-5)≤i):y i=a i:=
    (rest _ ne (by omega)).trans (old _ ok)
  refine ⟨y,(run.join (save.join (e1.join (save₂.join (e2.join ins))))).le
    (by unfold twinBill;omega),by omega,?_,?_⟩
  · rw [double_agenda lp lq d (6*n-3) n]
    have len₂:(agenda d p q n++(agenda d p q n).map (shift f (6*n-3) n)).length=
        (5*n-5)+(5*n-5):=by rw [List.length_append,List.length_map,len]
    apply (moved.keep (y:=y) (fun i lo hi=>still _ (by unfold stable;omega)
      (by omega) (by omega))).join
    rw [len₂,←Nat.add_assoc]
    exact triple
  intro i ok ne off
  exact (still _ ok ne (by omega)).trans (keep _ (fixed ok) ne (by omega))

#print axioms rise_once
end WordAudit.Foreign.Weave
