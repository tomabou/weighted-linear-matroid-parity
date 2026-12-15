import WordClockTemplatePush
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


variable {stop leaf p q next parent:Nat}
def jump (dst:Nat):List Code:=[.ordinary (.jump dst)]
def br (i j dst:Nat):List Code:=[.ordinary (.le (.reg i) (.reg j) dst)]
def core (pc stop leaf:Nat):List Code:=
  br 26 20 stop ++ (emit pull (pc+1) ++ (br 14 2 leaf ++
    (emit push (pc+20) ++ jump pc)))

structure Core (b pc stop leaf:Nat) (prog:List Code):Prop where
  halt:Lines b pc (br 26 20 stop) prog
  grab:Lines b (pc+1) (emit pull (pc+1)) prog
  fork:Lines b (pc+19) (br 14 2 leaf) prog
  write:Lines b (pc+20) (emit push (pc+20)) prog
  back:Lines b (pc+20+width push) (jump pc) prog

theorem splitCore (l:Lines b pc (core pc stop leaf) prog):Core b pc stop leaf prog:=by
  unfold core at l
  obtain ⟨a,l⟩:=Foreign.Notify.segments l
  obtain ⟨c,l⟩:=Foreign.Notify.segments l
  rw [span] at l
  obtain ⟨d,l⟩:=Foreign.Notify.segments l
  obtain ⟨e,r⟩:=Foreign.Notify.segments l
  rw [span] at r
  exact ⟨a,c,d,e,r⟩

structure Stage (s:Slots) (p q parent next d k:Nat):Prop where
  zero:s 2=0
  go:p<s 26
  start:s 20=p
  body:s 21=q
  lo:33<p
  ord:p≤q
  args:Block s q parent next d k

theorem enter (L:Core b pc stop leaf prog)
    (a:Stage s p q parent next d k)
    (sm:Small b 33) (bound:Capped s n) (space:Small b (n+18)):
    ∃t m,Printed C I H prog σ s t pc (if d=0 then leaf else pc+20) m ∧ m≤20 ∧
      Capped t (n+18) ∧ Begin s t:=by
  have lt:s 20<s 26:=a.start.symm ▸ a.go
  have openPC:=select (C:=C) (I:=I) (H:=H) (σ:=σ) L.halt (sm.down (by decide)) bound (space.down (by omega))
  rw [ite_eq_right (by omega)] at openPC
  obtain ⟨t,⟨j,ev,len⟩,start⟩:=fetch s (by rw [a.body];exact Nat.lt_of_lt_of_le a.lo a.ord)
  have part:=ev.compile (C:=C) (I:=I) (H:=H) (σ:=σ) L.grab (sm.down (by decide)) bound (space.down (by omega))
  have safe:Capped t (n+18):=fun i=>Nat.le_trans (ev.boundary bound i) (by omega)
  have split:=select (C:=C) (I:=I) (H:=H) (σ:=σ) L.fork (sm.down (by decide)) safe space
  rw [start.depth,start.keep _ (by decide),a.body,a.args.three,a.zero] at split
  simp only [Nat.le_zero] at split
  exact ⟨t,_,(openPC.append part).append split,by omega,safe,start⟩

structure Written (σ τ:State b f) (p q parent next d items:Nat):Prop where
  node:Block (index τ) p next (p+4) (rightAt p d) parent
  left:Block (index τ) (q+4) p (firstAt p d) d (items/2)
  right:Block (index τ) (rightAt q d) p p d (items-items/2)
  cell:index τ 20=p+4
  row:index τ 21=q+4
  keep:∀i,Small b i → shielded i → away p q d i → index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Block.lift (g:Block s p a d i j) (size:Small b (p+3))
    (eq:∀i,Small b i → index τ i=s i):
    Block (index τ) p a d i j:=by
  obtain ⟨u,v,w,z⟩:=g
  constructor <;>rw [eq _ (size.down (by omega))] <;>assumption

def debit (d k:Nat):=108*2^d+22*d+8*k+85
theorem send (L:Core b pc stop leaf prog) (here:σ.pc.val=pc)
    (a:Stage (index σ) p q parent next (d+1) k)
    (sm:Small b (rightAt q d+3)) (bound:Capped (index σ) n)
    (space:Small b (n+debit d k)):
    ∃τ z, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) z ∧ z≤debit d k ∧ τ.pc.val=pc ∧
       Written σ τ p q parent next d k:=by
  have ord:=a.ord;have lo:=a.lo
  have sz:=sm;unfold rightAt at sz
  have low:Small b 33:=sz.down (by omega)
  unfold debit at space ⊢
  obtain ⟨t,j,u,g,safe,h⟩:=enter (C:=C) (I:=I) (σ:=σ) (H:=H) L a low bound (space.down (by omega))
  rw [ite_eq_right (by omega)] at u
  obtain ⟨v,⟨i,l,fe⟩,z⟩:=execute (index σ) t h (d:=d) (by rw [a.start];exact a.lo)
    (by rw [a.start,a.body];exact a.ord) a.zero (by rw [a.body];exact a.args.three)
  rw [a.body,a.args.four] at fe
  rw [a.start,a.body,a.args.one,a.args.two,a.args.four] at z
  have r:=l.compile (C:=C) (I:=I) (σ:=σ) (H:=H) L.write (low.down (by decide)) safe
    (space.down (by omega))
  unfold Printed at u
  rw [reset here] at u
  have eq (j:Nat) (small:Small b j):index (view σ v pc) j=v j:=
    index_at small (space.down (Nat.le_trans (l.boundary safe j) (by omega)))
  exact ⟨_,_,(u.append r).append (move L.back),by omega,pc_val (by rw [←here];exact σ.pc.isLt),
    z.node.lift (sz.down (by omega)) eq,z.left.lift (sz.down (by have:=Nat.two_pow_pos d;omega)) eq,
    z.right.lift sm eq,(eq _ (low.down (by decide))).trans z.cell,
    (eq _ (low.down (by decide))).trans z.row,fun i si x y=>(eq i si).trans (z.keep i x y),rfl,rfl⟩

#print axioms send
end WordAudit.Clock.Template
