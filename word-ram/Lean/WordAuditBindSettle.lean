import WordAuditBindPaint
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} {shift:Nat}


variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open Pane (address)
structure Mirror (σ τ:State b f) (D N:Nat):Prop where
  row:∀i,D+11*N≤i→i<D+14*N→index τ i=index σ i
  copy:∀i<N,index τ (D+59*N+i)=index σ (D+59*N+i)

structure Closed (σ τ δ α:State b f) (D N:Nat):Prop where
  lowOK:∀i,low i→index τ i=index δ i
  keep:∀i,Small b i→Deck.away i→¬low i→(i<D+11*N ∨ D+14*N≤i)→index τ i=index σ i
  row:∀i,D+11*N≤i→i<D+14*N→index τ i=index α i
  data:τ.data=σ.data
  out:τ.out=σ.out

def closeBill (N:Nat):=price N+(3+10*N)

theorem endAt (L:Lines b pc (emit (finish h) pc) prog)
    (L₂:Lines b (pc+width (finish h)) (Deck.Back.code (pc+width (finish h))) prog)
    (pos:σ.pc.val=pc) (bound:Capped (index σ) n) (sm:Small b (n+price N)) (reg:Small b (h+5))
    (a:Saved (index δ) (index σ)) (wide:40<h) (base:index σ (h+5)+N=D) (num:index σ 1=N)
    (g:Deck.Given α U D N r name) (original:Deck.Result α β D N shift r name)
    (mid:Mirror β σ D N):
    ∃τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q ∧ q≤closeBill N ∧
      τ.pc.val=pc+width (finish h)+12 ∧ Closed σ τ δ α D N:=by
  obtain ⟨y,j,path,amt,here,p⟩:=tweak (C:=C) (I:=I) (H:=H) L pos bound sm reg a wide base num
  have lo:=g.low
  have sameRow (i:Nat) (l:D+11*N≤i) (r:i<D+14*N):index y i=index β i:=
    (p.frame _ (g.extent.down (by omega)) (by unfold free away low;omega)).trans (mid.row i l r)
  have ok:=Deck.Back.launch g original p.first p.size p.last
    (fun i m=>sameRow _ (by unfold address;omega) (by unfold address;omega))
    (fun i m=>sameRow _ (by unfold address;omega) (by unfold address;omega))
    (fun i m=>(p.frame _ (g.extent.down (by omega)) (by unfold free away low;omega)).trans (mid.copy _ m))
  obtain ⟨z,k,go₂,bill,post,atEnd⟩:=Deck.Back.restore (C:=C) (I:=I) (H:=H) L₂ ok
  have at₀:atPC y H (pc+width (finish h))=⟨y,H⟩:=by
    have p₀:idx b (pc+width (finish h))=y.pc:=Fin.ext (by rw [←here];exact idx_eq y.pc.isLt)
    simp [atPC,go,p₀]
  rw [at₀] at go₂
  refine ⟨go z _,_,path.append go₂,Nat.add_le_add amt bill,idx_eq L₂.cap,?_,?_,?_,
     post.data.trans p.data,post.output.trans p.out⟩
  · intro i m
    exact (post.same _ (g.extent.down (by unfold low at m;omega))
      (by unfold low at m;unfold Deck.away;omega) (by unfold low at m;omega)).trans (p.recover _ m)
  · intro i si d t outside
    exact (post.same i si d (by omega)).trans (p.frame _ si
      ⟨by unfold away;unfold Deck.away at d;omega,t⟩)
  intro i le lt
  let j:=(i-(D+11*N))/3
  have hj:j<N:=by unfold j;omega
  have one:i=address D N j ∨ i=address D N j+1 ∨ i=address D N j+2:=by
    unfold address j;omega
  rcases one with e|e|e
  · rw [e];exact (post.heads _ hj).trans ((sameRow _ (by unfold address;omega)
      (by unfold address;omega)).trans (original.heads j hj))
  · rw [e];exact post.side _ hj
  rw [e];exact post.id _ hj

#print axioms endAt
end WordAudit.Clock.Bind
