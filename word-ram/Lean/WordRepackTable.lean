import WordRepackMove
namespace WordRAM.Native.Repack
open Ordinary WordGram ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv captureAt captured ownEnv)
open WordBootWeightInit (litAt)
set_option maxHeartbeats 1900000
variable {b m r w j t d n a k f : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
  {S : Nat→Nat} {H D : File b} {V : Store} {M : Nat→Int} {K : Nat}
  {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}

def gatherMain := move false .digit .seen .seen
def gatherAux := Cmd.both (move false .digit .blocks .width) (move true .gram .blocks .labels)
def totalCharge (r n w : Nat) := charge false 1 n 1+charge false r n w+charge true r n n

structure Scope (H D : File b) : Prop where
  keep : D.main .gram=H.main .gram
  main : D.main .label=H.main .label
  aux : D.aux .label=H.aux .label

theorem materialize (p : TripleTable H V M m r w K)
    (main : Readout S H.main n m) (aux : Readout S H.aux n m)
    (sm : Small b m) (sn : atReg H.env .labels n) (sr : Small b (2*r))
    (one : atReg H.env .seen 1) (two : Small b 2) :
    ∃a d,Exec H.main H.env gatherMain a (charge false 1 n 1) ∧
      Exec H.aux H.env gatherAux d (charge false r n w+charge true r n n) ∧
      TripleTable ⟨a,d,H.env⟩ (V ∘ S) (M ∘ S) n r w K ∧ Scope H ⟨a,d,H.env⟩ := by
  have r1 : Rect H.env 1 n 1 .seen .seen := ⟨one,sn,one,two,by decide,by decide⟩
  have r2 : Rect H.env r n w .blocks .width := ⟨p.br,sn,p.bw,sr,by decide,by decide⟩
  have r3 : Rect H.env r n n .blocks .labels := ⟨p.br,sn,sn,sr,by decide,by decide⟩
  obtain ⟨a,l1,f1⟩ := transfer (both:=false) (c:=.digit) r1 main sm (by simp) (by decide)
  obtain ⟨z,l2,f2⟩ := transfer (both:=false) (c:=.digit) r2 aux sm (by simp) (by decide)
  have sel : Readout S z n m := by
    refine ⟨?_,aux.bounds⟩
    intro i hi;unfold get;rw [f2.keep .label (by decide)];exact aux.atSlot _ hi
  obtain ⟨d,l3,f3⟩ := transfer (both:=true) (c:=.gram) r3 sel sm (fun _=>rfl) (by decide)
  refine ⟨a,d,l1,.both l2 l3,⟨p.br,p.bw,⟨?_,?_⟩,?_,fun _ _=>p.norm _ _,fun _=>p.size _⟩,
    ⟨f1.keep _ (by decide),f1.keep _ (by decide),
      (f3.keep .label (by decide)).trans (f2.keep .label (by decide))⟩⟩
  · intro t ht i hi j hj
    change get d .digit t i j=_
    have eq : get d .digit t i j=get z .digit t i j := by unfold get;rw [f3.keep .digit (by decide)]
    exact eq.trans ((f2.data _ ht _ hi _ hj).trans (p.aux.digits _ ht _ (aux.bounds _ hi) _ hj))
  · intro t ht i hi j hj
    have e : get z .gram t (S i) (S j)=get H.aux .gram t (S i) (S j) := by
      unfold get;rw [f2.keep .gram (by decide)]
    exact (f3.data _ ht _ hi _ hj).trans (e.trans (p.aux.matrix _ ht _ (aux.bounds _ hi) _ (aux.bounds _ hj)))
  intro i hi
  exact (f1.data 0 (by decide) _ hi 0 (by decide)).trans (p.main _ (main.bounds _ hi))

def body (len : Adr) : List Code :=
  [.capture .labels len,.lit .seen 1,.execute false gatherMain,.execute true gatherAux]

def bill (r n w : Nat) := 6+totalCharge r n w

theorem native (front tail : List Code) (len : Adr) (pc : Small b (front.length+3))
    (p : TripleTable H V M m r w K)
    (main : Readout S H.main n m) (aux : Readout S H.aux n m)
    (sm : Small b m) (sn : labelAt σ len=n) (sr : Small b (2*r)) (two : Small b 2) :
    ∃D,Run C I (front++body len++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+4))) (bill r n w) ∧
      TripleTable D (V ∘ S) (M ∘ S) n r w K ∧ Scope H D ∧ atReg D.env .labels n := by
  let A := save H .labels n
  let B := save A .seen 1
  have ent (j : Nat) (hj : j<4) := WordBootCell.embedded front (body len) tail j hj
  have ok (j : Nat) (hj : j<4) := pc.down (show front.length+j≤front.length+3 by omega)
  have t0 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels) (a:=len)
    (ok 0 (by decide)) (ent 0 (by decide))
  rw [sn] at t0
  have one : Fits b 1 := two.down (by decide)
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.seen)
    (ok 1 (by decide)) (ent 1 (by decide)) one
  have tab : TripleTable B V M m r w K := ⟨p.br,p.bw,p.aux,p.main,p.norm,p.size⟩
  have q : atReg B.env .labels n := by
    have fit := captured σ len
    rw [sn] at fit
    exact decode fit
  obtain ⟨a,d,e,u,z,v⟩ := materialize tab main aux sm q sr (ownEnv A .seen one) two
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=false) (c:=gatherMain)
    (ok 2 (by decide)) (ent 2 (by decide)) e
  have t3 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B.save false a) (l:=true) (c:=gatherAux)
    pc (ent 3 (by decide)) u
  rw [show bill r n w=3+(1+(charge false 1 n 1+1+
    (charge false r n w+charge true r n n+1))) by unfold bill totalCharge;omega]
  exact ⟨_,.more t0 (.more t1 (.more t2 (.one t3))),z,⟨v.keep,v.main,v.aux⟩,q⟩

theorem price (r n w : Nat) :
    bill r n w=44+43*n+r*(28+n*(28+29*w+32*n)) := by
  have d : gatherFee false=13 := by decide
  have q : gatherFee true=16 := by decide
  unfold bill totalCharge charge
  rw [d,q]
  unfold tariff
  ring

#print axioms native
end WordRAM.Native.Repack
