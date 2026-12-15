import WordFieldDeckCopy
namespace WordRAM.Native.Low32.Deck
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Ingest (bit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6900
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b m n d t q i k r j N a z l e y x : Nat} {ρ : Env b} {h old out : Mem b}
open Ordinary
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (captureAt save ownEnv)
open Probe (index Lines)
open Pane (Directory key address)
variable {f D pc : Nat} {C : Codec F f} {I : InputROM b f}
  {σ τ υ : State b f} {H U Y : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P}
  {op:Code} {src dst:Adr}

structure Given (σ:State b f) (H:File b) (D N:Nat) (s:Frontline F P) (name:Nat→Nat):Prop where
  low:27≤D+11*N
  extent:Small b (D+60*N)
  bound:∀i∈s.desk.shelf.axes,name i<N
  ready:∀i∈s.desk.shelf.axes,Colors H.main s i (name i) ∧
    (index σ (address D N (name i)+1)=0↔i∈s.desk.shelf.rows) ∧
    index σ (address D N (name i)+2)=name i
  absent:∀i<N,¬Pane.live s name i→index σ (address D N i+2)=N+1

def Clear (D N j:Nat):Prop:= away j ∧
  (j<D+11*N ∨ D+14*N≤j) ∧ (j<D+57*N ∨ D+60*N≤j)

structure Result (σ τ:State b f) (D N p:Nat) (s:Frontline F P) (name:Nat→Nat):Prop where
  data:τ.data=σ.data
  output:τ.out=σ.out
  same:∀j,Small b j→Clear D N j→index τ j=index σ j
  heads:∀i<N,index τ (address D N i)=index σ (address D N i)
  live:∀i∈s.desk.shelf.axes,index τ (address D N (name i)+1)=flag s i ∧
    index τ (address D N (name i)+2)=D+57*N+2*name i ∧
    index τ (D+59*N+name i)=index σ (address D N (name i)+1)
  slots:∀i<N,index τ (D+57*N+2*i)=address D N i ∧ index τ (D+57*N+2*i+1)=p+i
  absent:∀i<N,¬Pane.live s name i→index τ (address D N i+1)=index σ (address D N i+1) ∧
    index τ (address D N i+2)=index σ (address D N i+2)
  final:Cursor τ (D+14*N) (D+59*N) (p+N) (D+60*N) N N

structure Base (σ:State b f) (H:File b) (D N p:Nat) (s:Frontline F P) (name:Nat→Nat)
     : Prop extends Given σ H D N s name where
  space:Small b (p+N)
  cfg:Const H.env
  first:index σ 17=D+11*N
  second:index σ 18=D+57*N
  count:index σ 19=N
  shift:index σ 20=p
  backup:index σ 21=D+59*N

structure Typed (σ:State b f) (H:File b) (a z N:Nat) (s:Frontline F P) (name:Nat→Nat):Prop where
  on:∀i∈s.desk.shelf.axes,name i=z→Colors H.main s i z ∧
    (index σ (a+1)=0↔i∈s.desk.shelf.rows) ∧ index σ (a+2)=z
  off:¬Pane.live s name z→index σ (a+2)=N+1

structure Painted (σ τ:State b f) (a d y z:Nat) (s:Frontline F P) (name:Nat→Nat):Prop where
  data:τ.data=σ.data
  output:τ.out=σ.out
  same:∀j,Small b j→away j→j≠a+1→j≠a+2→j≠y→index τ j=index σ j
  on:∀i∈s.desk.shelf.axes,name i=z→index τ (a+1)=flag s i ∧
    index τ (a+2)=d ∧ index τ y=index σ (a+1)
  off:¬Pane.live s name z→index τ (a+1)=index σ (a+1) ∧ index τ (a+2)=index σ (a+2)

theorem finishPaint (L:Lines b pc (code pc) prog) (w:Width b a d x y z N) (p:Cursor σ a d x y z N)
    (cfg:Const H.env) (atZ:Typed σ H a z N s name):
    ∃τ U q,Go C I prog pc 2 19 σ τ H U q ∧ q≤215 ∧ Still H U ∧
      Painted σ τ a d y z s name ∧ Cursor τ a d x y z N ∧ index τ 24=a+2:=by
  obtain ⟨τ,g,f,c⟩:=enter (C:=C) (I:=I) (H:=H) L w p
  have low:=w.low;have hi:=w.high;have gap:=w.gap;have cap:=w.hfit
  have x1:=f.same (a+1) (cap.down (by omega)) (by omega) (by omega)
  have x2:=f.same (a+2) (cap.down (by omega)) (by omega) (by omega)
  by_cases live:Pane.live s name z
  · obtain ⟨i,mi,eq⟩:=live
    obtain ⟨v,r,t⟩:=atZ.on i mi eq
    obtain ⟨υ,U,q,j,price,still,k,h,l⟩:=paint (C:=C) (I:=I) L w c f.here f.tail cfg v
      (x2.trans t) ((iff_of_eq (congrArg (·=0) x1)).trans r)
    refine ⟨υ,U,_,g.cat j,by omega,still,⟨k.data.trans f.data,k.output.trans f.output,?_,?_,?_⟩,h,l⟩
    · intro j sj old m n y'
      unfold away at old
      exact (k.same j sj (by omega) m n y').trans (f.same j sj (by omega) (by omega))
    · intro i' mi' eq'
      have same:=v.inv.symm.trans (atZ.on i' mi' eq').1.inv
      have ii:i=i':=by omega
      subst i'
      exact ⟨k.moved,k.next,k.backup.trans x1⟩
    exact fun no=>False.elim (no ⟨i,mi,eq⟩)
  have t:=test (C:=C) (I:=I) (σ:=τ) (H:=H) (a:=5) (t:=19) (dst:=.reg 19) (src:=.ptr 24)
    L ⟨by decide,rfl⟩ c.count ((deref f.tail).trans (x2.trans (atZ.off live)))
  rw [ite_eq_left (by omega)] at t
  refine ⟨_,_,_,g.cat t,by decide,.refl _,⟨f.data,f.output,?_,?_,fun _=>⟨x1,x2⟩⟩,c,f.tail⟩
  · intro j sj old _ _ _
    unfold away at old
    exact f.same _ sj (by omega) (by omega)
  exact fun i mi eq=>False.elim (live ⟨i,mi,eq⟩)

#print axioms finishPaint
end WordRAM.Native.Low32.Deck
