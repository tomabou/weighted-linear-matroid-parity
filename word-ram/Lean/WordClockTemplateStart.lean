import WordClockTemplateAssign
namespace WordAudit.Clock.Template
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


def adjust:=dec 21 ⋈ₛ dec 21 ⋈ₛ dec 21 ⋈ₛ dec 21 ⋈ₛ
    dec 34 ⋈ₛ dec 34 ⋈ₛ dec 34 ⋈ₛ dec 34 ⋈ₛ copy 26 21 ⋈ₛ copy 27 20
def blank:=measure ⋈ₛ assign ⋈ₛ adjust ⋈ₛ stamp 21 2 2 18 15
def firstKey (p k:Nat):=p+4*(2*k).log2
def preserved (j:Nat):=j<4 ∨ 28≤j ∧ j≠34
def price (N:Nat):=744*N+314
structure Assigned (s:Slots) (D N k:Nat):Prop where
  cell:s 20=D+39*N
  row:s 21=D+39*N+cells k
  latch:s 27=D+39*N
  done:s 26=D+39*N+cells k
  start:s 34=firstKey (D+39*N) k
  ptr:Pointers s (D+15*N) (D+101*N) 0
  two:s 24=2
  packet:Block s (D+39*N+cells k) 0 0 (level k) (2*k)

theorem adjusted (s:Slots):
    ∃t,Paint adjust s t 10 ∧ t 21=s 21-4 ∧ t 34=s 34-4 ∧ t 26=s 21-4 ∧ t 27=s 20 ∧
       ∀i,i≠21 → i≠34 → i≠26 → i≠27 → t i=s i:=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.dec 21)) (Draw.join (Draw.op _ (.dec 21)) (Draw.join (Draw.op _ (.dec 21)) (Draw.join (Draw.op _ (.dec 21)) (Draw.join (Draw.op _ (.dec 34)) (Draw.join (Draw.op _ (.dec 34)) (Draw.join (Draw.op _ (.dec 34)) (Draw.join (Draw.op _ (.dec 34)) (Draw.join (Draw.op _ (.mov (.reg 26) (.reg 21))) (Draw.op _ (.mov (.reg 27) (.reg 20))))))))))),by decide⟩,rfl,rfl,rfl,rfl,?_⟩
  intro i a c d e
  simp [action,Foreign.Weave.target,port,write,a,c,d,e]

theorem draw (s:Slots) (addr:s 17=D+11*N) (count:s 18=k) (size:s 19=N)
    (zero₀:s 2=0) (pos:0<k) (up:k≤N) (lo:34<D+11*N):
    ∃t, Paint blank s t (price N) ∧ Assigned t D N k ∧
    ∀i,preserved i → (i<D+39*N+cells k ∨ D+39*N+cells k+4≤i) → t i=s i:=by
  obtain ⟨u,g,w15,w18,w4,w25,w24,m⟩:=extent s count pos
  obtain ⟨v,r,v20,v22,v23,v21,v34,n⟩:=assignAt u ((m _ (by decide)).trans addr)
    ((m _ (by decide)).trans size) w4 w18
  obtain ⟨y,h,y21,y34,y26,y27,b⟩:=adjusted v
  have height₀:=height pos
  have ptr:y 21=D+39*N+cells k:=by unfold cells;omega
  have endAt:y 26=D+39*N+cells k:=by omega
  have stk:y 34=firstKey (D+39*N) k:=by unfold firstKey;unfold level at v34;omega
  have small (i:Nat) (v:i=2 ∨ i=15 ∨ i=18 ∨ i=24 ∨ i=25):y i=u i:=
    (b i (by omega) (by omega) (by omega) (by omega)).trans (n i (by unfold saved;omega))
  obtain ⟨t,z,o,a⟩:=emitFour y 21 2 2 18 15 (by omega)
    (by unfold Slot;decide) (by unfold Slot;decide) (by unfold Slot;decide) (by unfold Slot;decide)
  rw [ptr,small 2 (by decide),m 2 (by decide),zero₀,small 18 (by decide),w18,
      small 15 (by decide),w15] at o
  rw [ptr] at a
  have q (i:Nat) (c:i≤34) (e:i≠19):t i=y i:=a _ e (by omega)
  refine ⟨t,(g.join (r.join (h.join z))).le (by unfold price;omega),⟨?_,?_,?_,?_,?_,⟨?_,?_,?_⟩,?_,o⟩,?_⟩
  · exact (q _ (by decide) (by decide)).trans ((b _ (by decide) (by decide)
      (by decide) (by decide)).trans v20)
  · exact (q _ (by decide) (by decide)).trans ptr
  · exact (q _ (by decide) (by decide)).trans (y27.trans v20)
  · exact (q _ (by decide) (by decide)).trans endAt
  · exact (q _ (by decide) (by decide)).trans stk
  · exact (q _ (by decide) (by decide)).trans ((b _ (by decide) (by decide)
      (by decide) (by decide)).trans v22)
  · exact (q _ (by decide) (by decide)).trans ((b _ (by decide) (by decide)
      (by decide) (by decide)).trans v23)
  · exact (q _ (by decide) (by decide)).trans ((small _ (by decide)).trans w25)
  · exact (q _ (by decide) (by decide)).trans ((small _ (by decide)).trans w24)
  intro i keep e
  unfold preserved at keep
  rw [a _ (by omega) e,b _ (by omega) (by omega) (by omega) (by omega),
    n _ (by unfold saved;omega),m _ (by omega)]
#print axioms draw
end WordAudit.Clock.Template
