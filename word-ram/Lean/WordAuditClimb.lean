import WordAuditDuplicate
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

def stable (i:Nat) := i<6 ∨ 9<i ∧ i≤18 ∨ 22<i
theorem fixed (c:stable i) : steady i := by unfold steady;unfold stable at c;omega

def climb := duplicate 12 13 ⋈ₛ copy 20 12 ⋈ₛ copy 21 16 ⋈ₛ add 21 4 ⋈ₛ insertAt 12 [21,6,20]

def twinBill (n h l:Nat) := (4*(n+h)+12)*l+5

theorem climb_once (s:Slots) (zero:s 2=0) (fence:s 3=f) (size:s 4=n)
    (qty:s 5=6*n-3) (high:s 16=q) (low:s 12=t) (endpt:s 13=t+(6*n-3))
    (src:Holds s t (tree d q n t)) (base:29<t) (lq:f<q)
    (hi:t+6*n≤f+3) (exactN:n=2^d) :
    ∃y,Paint climb s y (twinBill n (6*n-3) (6*n-3)+4*n+11) ∧
      y 12=t-3 ∧ y 13=(t-3)+(6*(2*n)-3) ∧
      Holds y (t-3) (tree (d+1) q (2*n) (t-3)) ∧
      ∀i,stable i→i≠12→i≠13→(i<t-3∨t-3+(6*(2*n)-3)≤i)→y i=s i:=by
  have large:0<n:=exactN.symm ▸ Nat.two_pow_pos d
  have span:=(Bisect.count d q n t large (Nat.le_of_eq exactN))
  have len:(tree d q n t).length=6*n-3:=by omega
  obtain ⟨a,run,tail,right,moved,keep⟩:=twin (i:=12) (j:=13) (xs:=tree d q n t)
    s zero (by omega) (by decide) (by decide) (by omega) (by rw [low];exact src)
  rw [len,size,qty] at run
  rw [low,fence,size,qty] at moved
  rw [len] at tail keep
  have hold (j:Nat) (hj:stable j) (ne:j≠13) (lt:j≤26):a j=s j:=
    keep _ (fixed hj) ne (by omega)
  have left:a 12=t:=(hold 12 (by unfold stable;decide) (by decide) (by decide)).trans low
  have width:a 4=n:=(hold 4 (by unfold stable;decide) (by decide) (by decide)).trans size
  have origin:a 16=q:=(hold 16 (by unfold stable;decide) (by decide) (by decide)).trans high
  let b:=write a 20 t
  let c:=write b 21 q
  have save:Paint (copy 20 12) a b 1:=by unfold b;rw [←left];exact .act _ _
  have load:Paint (copy 21 16) b c 1:=by
    have eq:b 16=q:=(write_not (by decide)).trans origin
    unfold c;rw [←eq];exact .act _ _
  obtain ⟨w,addRun,mid,_,fixedAdd⟩:=addition (i:=21) (j:=4) c (by decide) (by decide) (by decide)
  have old (i:Nat) (u:i≠20) (v:i≠21) (z:i≠9):w i=a i:=
    (fixedAdd i v z).trans ((write_not v).trans (write_not u))
  have eq:w 12=t:=(old _ (by decide) (by decide) (by decide)).trans left
  have cap:c 4=n:=width
  rw [cap] at addRun mid
  have key:w 21=q+n:=mid.trans (by rw [show c 21=q from write_it])
  have top:w 20=t:=(fixedAdd _ (by decide) (by decide)).trans (by simp [c,b,write])
  have r:w 6=t+6*n-3:=(old _ (by decide) (by decide) (by decide)).trans (by omega)
  obtain ⟨y,ins,head,triple,rest⟩:=front_many (i:=12) (xs:=[21,6,20]) w (by decide)
    (by simp;omega) (by simp)
  simp only [List.length_cons,List.length_nil,eq] at head rest
  simp only [List.length_cons,List.length_nil] at ins
  simp only [List.map_cons,List.map_nil,key,top,r,eq] at triple
  have still (i:Nat) (ok:stable i) (ne:i≠12) (off:i<t-3∨t≤i):y i=a i:=by
    unfold stable at ok
    exact (rest _ ne off).trans (old _ (by omega) (by omega) (by omega))
  refine ⟨y,(run.join (save.join (load.join (addRun.join ins)))).le (by unfold twinBill;omega),
    head,?_,?_,?_⟩
  · rw [still 13 (by unfold stable;decide) (by decide) (by omega)];omega
  · rw [double_tree lq (by omega) hi exactN,List.append_assoc]
    apply triple.join
    change Holds y (t-3+3) _
    rw [show t-3+3=t by omega]
    exact moved.keep (fun i lo _=>still _ (by unfold stable;omega) (by omega) (.inr lo))
  intro i ok ne nx off
  exact (still i ok ne (by omega)).trans (keep i (fixed ok) nx (by omega))

#print axioms climb_once
end WordAudit.Foreign.Weave
