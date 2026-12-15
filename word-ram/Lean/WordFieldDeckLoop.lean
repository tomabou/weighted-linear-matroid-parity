import WordFieldDeckShape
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

variable {p:Nat} {δ:State b f}
structure Partial (σ τ:State b f) (D N p z:Nat) (s:Frontline F P) (name:Nat→Nat):Prop where
  data:τ.data=σ.data
  output:τ.out=σ.out
  same:∀j,Small b j→Clear D N j→index τ j=index σ j
  heads:∀i<N,index τ (address D N i)=index σ (address D N i)
  live:∀i∈s.desk.shelf.axes,name i<z→index τ (address D N (name i)+1)=flag s i ∧
    index τ (address D N (name i)+2)=D+57*N+2*name i ∧
    index τ (D+59*N+name i)=index σ (address D N (name i)+1)
  slots:∀i<z,index τ (D+57*N+2*i)=address D N i ∧ index τ (D+57*N+2*i+1)=p+i
  rest:∀i<N,z≤i ∨ ¬Pane.live s name i→index τ (address D N i+1)=index σ (address D N i+1) ∧
    index τ (address D N i+2)=index σ (address D N i+2)

theorem Partial.advance (base:Base σ H D N p s name) (lt:z<N)
    (g:Partial σ τ D N p z s name)
    (f:Painted τ υ (address D N z) (D+57*N+2*z) (D+59*N+z) z s name)
    (c:Copy υ δ (address D N z) (D+57*N+2*z) (p+z)):
    Partial σ δ D N p (z+1) s name:=by
  have low:=base.low;have cap:=base.extent
  unfold address at f c
  have keep (j:Nat) (sj:Small b j) (away':away j) (h:j≠D+11*N+3*z+1)
      (t:j≠D+11*N+3*z+2) (l:j≠D+57*N+2*z) (r:j≠D+57*N+2*z+1) (b':j≠D+59*N+z):
      index δ j=index τ j:=(c.same _ sj away' l r).trans (f.same _ sj away' h t b')
  have near (j:Nat) (hi:27≤j) (small:j≤D+60*N) (l:j≠D+57*N+2*z) (r:j≠D+57*N+2*z+1):
      index δ j=index υ j:=c.same _ (cap.down small) (.inr hi) l r
  have side (j:Nat) (hi:D+11*N≤j) (small:j≤D+60*N) (h:j≠D+11*N+3*z+1)
      (t:j≠D+11*N+3*z+2) (l:j≠D+57*N+2*z) (r:j≠D+57*N+2*z+1) (b':j≠D+59*N+z):
      index δ j=index τ j:=keep _ (cap.down small) (.inr (by omega)) h t l r b'
  have x:=g.rest _ lt (.inl (Nat.le_refl _))
  refine ⟨c.data.trans (f.data.trans g.data),c.output.trans (f.output.trans g.output),?_,?_,?_,?_,?_⟩
  · intro j sj ok
    have l:=ok.2.1;have r:=ok.2.2
    exact (keep j sj ok.1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans (g.same _ sj ok)
  · intro i m
    apply Eq.trans _ (g.heads i m)
    unfold address;apply side <;>omega
  · intro i m l
    by_cases e:name i=z
    · obtain ⟨u,v,w⟩:=f.on i m e
      rw [e];unfold address at x ⊢
      exact ⟨(near _ (by omega) (by omega) (by omega) (by omega)).trans u,
        (near _ (by omega) (by omega) (by omega) (by omega)).trans v,
        (near _ (by omega) (by omega) (by omega) (by omega)).trans (w.trans x.1)⟩
    obtain ⟨u,v,w⟩:=g.live i m (by omega)
    refine ⟨Eq.trans ?_ u,Eq.trans ?_ v,Eq.trans ?_ w⟩ <;>(try unfold address) <;>apply side <;>omega
  · intro i l
    by_cases h:i=z
    · subst i;exact ⟨c.back,c.alias⟩
    obtain ⟨u,v⟩:=g.slots i (by omega)
    refine ⟨Eq.trans ?_ u,Eq.trans ?_ v⟩ <;>apply side <;>omega
  intro i m l
  by_cases h:i=z
  · subst i
    obtain ⟨u,v⟩:=f.off (l.resolve_left (by omega))
    unfold address at x ⊢
    exact ⟨(near _ (by omega) (by omega) (by omega) (by omega)).trans (u.trans x.1),
      (near _ (by omega) (by omega) (by omega) (by omega)).trans (v.trans x.2)⟩
  obtain ⟨u,v⟩:=g.rest i m (l.imp_left (fun _=>by omega))
  refine ⟨Eq.trans ?_ u,Eq.trans ?_ v⟩ <;> unfold address <;>apply side <;>omega

def At (σ:State b f) (D N p z:Nat):Prop :=
  Cursor σ (address D N z) (D+57*N+2*z) (p+z) (D+59*N+z) z N

theorem loop (L:Lines b pc (code pc) prog) (base:Base σ H D N p s name) (hz:z≤N) :
    ∃τ U q,Go C I prog pc 0 2 σ τ H U q ∧ q≤2+224*z ∧
    Partial σ τ D N p z s name ∧ Still H U ∧ At τ D N p z:=by
  have cap:=base.cfg.space
  induction z with
  | zero=>
    let v:=wr σ 22 0
    let τ:=wr v 26 0
    have u:Go C I prog pc 0 1 σ v H H 1:=konst (dst:=.reg 22) (j:=22) L ⟨by decide,rfl⟩ rfl
    have t:Go C I prog pc 1 2 v τ H H 1:=konst (dst:=.reg 26) (j:=26) L ⟨by decide,rfl⟩ rfl
    have keep (j:Nat) (sj:Small b j) (hj:j≠22) (m:j≠26):index τ j=index σ j:=by
      unfold τ v
      rw [read (cap.down (by decide)) small_zero sj,ite_eq_right m,read (cap.down (by decide)) small_zero sj,ite_eq_right hj]
    have lo:=base.low;have hi:=base.extent
    refine ⟨τ,H,2,u.cat t,by decide,⟨rfl,rfl,?_,?_,?_,?_,?_⟩,.refl _,?_⟩
    · intro j sj h;obtain ⟨a,_,_⟩:=h;unfold away at a
      exact keep _ sj (by omega) (by omega)
    · intro i m;unfold address;exact keep _ (hi.down (by omega)) (by omega) (by omega)
    · intro i _ e;omega
    · intro i e;omega
    · intro i m _;unfold address;constructor <;>apply keep <;>first | apply hi.down;omega | omega
    constructor
    · exact (keep _ (cap.down (by decide)) (by decide) (by decide)).trans base.first
    · exact (keep _ (cap.down (by decide)) (by decide) (by decide)).trans base.second
    · exact (keep _ (cap.down (by decide)) (by decide) (by decide)).trans base.count
    · exact (keep _ (cap.down (by decide)) (by decide) (by decide)).trans base.shift
    · exact (keep _ (cap.down (by decide)) (by decide) (by decide)).trans base.backup
    · unfold τ v;rw [read (cap.down (by decide)) small_zero (cap.down (by decide)),ite_eq_right (by decide),
        read (cap.down (by decide)) small_zero (cap.down (by decide)),ite_eq_left rfl]
    · unfold τ;rw [read (cap.down (by decide)) small_zero (cap.down (by decide)),ite_eq_left rfl]
  | succ z ih=>
    obtain ⟨τ,U,q,run,cost,f,st,here⟩:=ih (by omega)
    have lo:=base.low
    have w:Width b (address D N z) (D+57*N+2*z) (p+z) (D+59*N+z) z N:=by
      unfold address
      exact ⟨by omega,by omega,by omega,base.extent.down (by omega),base.space.down (by omega),base.extent.down (by omega),hz⟩
    have typed:Typed τ U (address D N z) z N s name:=by
      have e:=f.rest z hz (.inl (Nat.le_refl _))
      constructor
      · intro i mi eq
        obtain ⟨v,r,t⟩:=base.ready _ mi
        rw [eq] at r t v
        rw [st.main,e.1,e.2];exact ⟨v,r,t⟩
      exact fun ne=>e.2.trans (base.absent z hz ne)
    obtain ⟨υ,Y,t,a,b,g,k,h,l⟩:=finishPaint (C:=C) (I:=I) L w here (st.const base.cfg) typed
    obtain ⟨δ,e,d,c⟩:=copy (C:=C) (I:=I) (H:=Y) L w h l
    refine ⟨δ,Y,_,(run.cat a).cat e,by omega,f.advance base hz k d,st.cat g,?_⟩
    unfold At address
    unfold address at c
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
    exact c

#print axioms loop
end WordRAM.Native.Low32.Deck
