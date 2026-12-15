import WordClockRawPrepare
namespace WordAudit.Clock.Raw
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


variable {xs:List Nat} {mark addr value:Nat→Nat} {p q low cap key:Nat} {packed:Bool}
set_option linter.unusedSimpArgs false


def step (lane packed:Bool) (m:Nat):=init m ⋈ₛ runPass lane packed

structure Loaded (s:Slots) (q:Nat) (packed:Bool) (addr value:Nat→Nat) (o:Nat) (ys:List Nat):Prop where
  rows:Rows s q packed addr value o ys
  stop:s (upto q packed ys)=0

theorem Loaded.move {ys:List Nat} (e:Loaded s q packed addr value p ys)
    (off:∀j,q≤j → j≤upto q packed ys → t j=s j):
    Loaded t q packed addr value p ys:=by
  refine ⟨?_,(off _ (by unfold upto;omega) (by omega)).trans e.stop⟩
  intro j i m
  have l:=(List.getElem?_eq_some_iff.mp m).choose
  have hi:=Nat.mul_le_mul_left (stride packed) (Nat.succ_le_of_lt l)
  rw [Nat.mul_succ] at hi
  exact (e.rows _ _ m).move (fun k a b=>off _ (by omega) (by unfold upto;omega))

def cost (N:Nat):=121*N+22
theorem one (h:Ready s D N p xs addr value mark) (lane packed:Bool)
    (m:Nat) (mi:69≤m) (mx:m≤75) (start:D+11*N+m*N=q):
    ∃t,Paint (step lane packed m) s t (cost N) ∧
      Ready t D N p xs addr value mark ∧
      Loaded t q packed addr value (p+2*N) (walk lane mark xs) ∧
      t 9=upto q packed (walk lane mark xs) ∧ t 16=q ∧
      ∀i,leave i → (i<q ∨ upto q packed (walk lane mark xs)<i) → t i=s i:=by
  obtain ⟨u,a,b,c,d,e,f,g,r⟩:=prepare h m mx
  rw [start] at d
  have:=Nat.mul_le_mul_right N mi
  have lo:=h.low
  have sz:=h.size
  have k:=h.next (fun i v _=>r i v)
  have table:Table u (u 7) (D+80*N) xs addr value mark:=by rw [b];exact k.map
  obtain ⟨t,l,w,y,z,j⟩:=collect lane packed u (by omega) table (by omega) k.zero f (by omega)
  rw [d] at w z j
  rw [e] at z
  have off (i:Nat) (x:leave i) (d0:i<q ∨ upto q packed (walk lane mark xs)<i):t i=s i :=
    (j i (by unfold leave at x;unfold fresh;omega) (by omega)).trans (r _ x)
  exact ⟨t,(a.join l).le (by unfold cost;omega),
    h.next (fun i b e=>off i b (by omega)),⟨z,by rw [←w];exact y⟩,
    w,(j _ (by unfold fresh;decide) (by omega)).trans (g.trans d),off⟩

#print axioms one
end WordAudit.Clock.Raw
