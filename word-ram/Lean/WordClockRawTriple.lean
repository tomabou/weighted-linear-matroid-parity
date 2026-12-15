import WordClockRawRound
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


def three:=step true true 71 ⋈ₛ step false true 75 ⋈ₛ step true false 69 ⋈ₛ copy 8 16
def time (N:Nat):=cost N+(cost N+(cost N+1))

structure Done (s:Slots) (D N p:Nat) (xs:List Nat) (addr value mark:Nat→Nat):Prop where
  start:s 8=D+80*N
  finish:s 9=D+80*N+(walk true mark xs).length
  raw:Loaded s (D+80*N) false addr value (p+2*N) (walk true mark xs)
  send:Loaded s (D+82*N) true addr value (p+2*N) (walk true mark xs)
  idle:Loaded s (D+86*N) true addr value (p+2*N) (walk false mark xs)
  reg:s 17=D+11*N
  count:s 18=xs.length
  num:s 19=N

theorem triple (h:Ready s D N p xs addr value mark) (pos:0<N):
    ∃t,Paint three s t (time N) ∧ Done t D N p xs addr value mark ∧
    ∀i,leave i → (i<D+80*N ∨ D+90*N≤i) → t i=s i:=by
  have lo:=h.low
  obtain ⟨a,u,h1,e,_,_,ra⟩:=one h true true 71 (by decide) (by decide) 
      (q:=D+82*N) (by omega)
  obtain ⟨b,v,h2,f,_,_,rb⟩:=one h1 false true 75 (by decide) (by decide)
      (q:=D+86*N) (by omega)
  obtain ⟨c,w,h3,g,c9,c16,rc⟩:=one h2 true false 69 (by decide) (by decide)
      (q:=D+80*N) (by omega)
  have size (l:Bool):(walk l mark xs).length≤N:=Nat.le_trans (List.length_filter_le _ _) h.size
  have:=size true;have:=size false
  let t:=write c 8 (c 16)
  have last:Paint (copy 8 16) c t 1:=.act _ _
  have left:upto (D+80*N) false (walk true mark xs)<D+82*N:=by simp [upto,stride];omega
  have mid:upto (D+82*N) true (walk true mark xs)<D+86*N:=by simp [upto,stride];omega
  have right:upto (D+86*N) true (walk false mark xs)<D+90*N:=by simp [upto,stride];omega
  have keep (j:Nat) (n:j≠8):t j=c j:=by simp [t,write,n]
  refine ⟨t,u.join (v.join (w.join last)),⟨by simpa [t,write] using c16,
    (keep _ (by decide)).trans (by simpa [upto,stride] using c9),
    g.move ?_,e.move ?_,f.move ?_,(keep _ (by decide)).trans h3.base,
    (keep _ (by decide)).trans h3.last,(keep _ (by decide)).trans h3.sizeAt⟩,?_⟩
  · intro i l _;exact keep i (by omega)
  · intro i l q
    rw [keep _ (by omega),rc _ (by unfold leave;omega) (by omega),
      rb _ (by unfold leave;omega) (by omega)]
  · intro i l q;rw [keep _ (by omega),rc _ (by unfold leave;omega) (by omega)]
  intro i y q
  rw [keep _ (by unfold leave at y;omega),rc i y (by omega),rb i y (by omega),ra i y (by omega)]

def script (h:Nat):=Template.Census.prepare h ⋈ₛ three
def price (N:Nat):=Template.Census.cost N+time N
def kept (i:Nat):Prop:=i<7 ∨ i=20 ∨ 24<i
theorem batch (h:Ready s D N p xs addr value mark) (pos:0<N):
    ∃t,Paint three s t (time N) ∧ Done t D N p xs addr value mark ∧
    ∀i,kept i → (i<D+80*N ∨ D+90*N≤i) → t i=s i:=by
  obtain ⟨t,a,d,f⟩:=triple h pos
  exact ⟨t,a,d,fun i b e=>f i (by unfold kept at b;unfold leave;omega) e⟩

theorem extent (h:Nat) (a:34<h):peak (script h)≤h+5:=by
  have e:=Template.Census.extent h a
  have t:peak three≤24:=by decide
  unfold script peak;omega
#print axioms batch
end WordAudit.Clock.Raw
