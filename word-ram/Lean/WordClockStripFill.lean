import WordClockStripPartial
namespace WordRAM.FieldCPU.Repair.Reseat.Strip
open Ordinary Native ParityCode ParityMachine Native.Probe WordAudit.Clock
open WordAudit.Clock.Merge (value inside)
open Cycle (loc)
set_option maxHeartbeats 800000
set_option maxRecDepth 2500
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b} 
    {xs:List Nat} {names labels color J:Nat→Nat}

variable {heads:Nat→Nat}

def out (b line len i:Nat):Prop:=23<i ∧ Small b i ∧ (i<line ∨ loc line len≤i)

structure Data (σ:State b f) (line start:Nat) (xs:List Nat) (names labels heads color:Nat→Nat):Prop where
  slot:∀z i,xs[z]?=some i→out b line xs.length (start+z) ∧ index σ (start+z)=labels i
  label:∀i∈xs,out b line xs.length (labels i) ∧ index σ (labels i)=names i
  name:∀i∈xs,out b line xs.length (names i) ∧ index σ (names i)=heads i
  head:∀i∈xs,out b line xs.length (heads i) ∧ index σ (heads i)=color i

theorem Data.shift (a:Data σ line start xs names labels heads color)
    (e:Safe σ τ line (loc line xs.length)):
    Data τ line start xs names labels heads color:=by
  have stay {i v:Nat} (h:out b line xs.length i ∧ index σ i=v):out b line xs.length i ∧ index τ i=v:=by
    have l:=h.1.1
    exact ⟨h.1,(e.1 _ h.1.2.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) h.1.2.2).trans h.2⟩
  exact ⟨fun _ _ m=>stay (a.slot _ _ m),fun _ m=>stay (a.label _ m),
    fun _ m=>stay (a.name _ m),fun _ m=>stay (a.head _ m)⟩

theorem fill (L:Lines b pc (code pc stop) prog) (exit:Small b stop)
    (pos:σ.pc.val=pc) (a:Data σ line start xs names labels heads color)
    (g:Portion σ line p xs names color J)
    (r20:index σ 20=start+p) (r21:index σ 21=start)
    (r22:index σ 22=loc line p) (r23:index σ 23=loc line xs.length):
    ∃τ j J',Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧
      τ.pc.val=stop ∧ j≤24*p+1 ∧ Safe σ τ line (loc line xs.length) ∧
      Cycle.Array τ line xs color J' names ∧ WordClockJump.Good xs color J':=by
  induction p generalizing σ J with
  | zero=>
    obtain ⟨run,fin⟩:=finish (C:=C) (I:=I) (H:=H) L pos exit (by omega)
    exact ⟨_,_,J,run,fin,by omega,⟨fun _ _ _ _ _ _ _ _ _ _=>rfl,rfl,rfl⟩,
      ⟨Nat.lt_trans (by decide) g.lo,g.hi,fun z i m=>by
        obtain ⟨f,l,c,_⟩:=g.cells z i (Nat.zero_le _) m;exact ⟨f,l,c⟩⟩,
      fun z i m=>(g.cells z i (Nat.zero_le _) m).2.2.2⟩
  | succ p ih=>
    have bound:=g.size
    let i:=xs[p]
    have e:xs[p]?=some i:=List.getElem?_eq_getElem bound
    have m:=List.mem_of_getElem? e
    obtain ⟨t,t'⟩:=a.slot p i e
    obtain ⟨u,u'⟩:=a.label i m
    obtain ⟨v,v'⟩:=a.name i m
    obtain ⟨w,w'⟩:=a.head i m
    have low:=g.lo
    have edge:loc line (p+1)=loc line p+3:=by unfold loc;omega
    obtain ⟨s,j,run,cost,pc',hit⟩:=step (C:=C) (I:=I) (H:=H)
      L pos t.1 u.1 v.1 w.1 (by unfold loc;omega:23<loc line p)
      (by omega) (by omega) (r22.trans edge) t' u' v' w'
    rw [r23] at hit
    obtain ⟨⟨y,z⟩,fr⟩:=g.update e hit
    have stay (k:Nat) (lower:k=21 ∨ k=23):index s k=index σ k:=by
      have h:=g.hi;unfold loc at h
      exact fr.1 k (h.down (by omega)) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (.inl (by omega))
    obtain ⟨τ,k,w,rest,done,fee,keep,table,links⟩:=ih pc' (a.shift fr) z hit.src
      ((stay 21 (.inl rfl)).trans r21) hit.dst ((stay 23 (.inr rfl)).trans r23)
    exact ⟨τ,_,w,run.append rest,done,by omega,fr.trans keep,table,links⟩

theorem build (L:Lines b pc (code pc stop) prog) (exit:Small b stop)
    (pos:σ.pc.val=pc) (a:Data σ line start xs names labels heads color)
    (lo:23<line) (r20:index σ 20=start+xs.length) (r21:index σ 21=start)
    (r22:index σ 22=loc line xs.length) (r23:index σ 23=loc line xs.length):
    ∃τ j J',Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧
      τ.pc.val=stop ∧ j≤24*xs.length+1 ∧ Safe σ τ line (loc line xs.length) ∧
      Cycle.Array τ line xs color J' names ∧ WordClockJump.Good xs color J':=by
  have g:Portion σ line xs.length xs names color (fun _=>0):=by
    refine ⟨lo,r23 ▸ inside σ 23,Nat.le_refl _,?_⟩
    intro z i hz atI
    rw [List.getElem?_eq_none_iff.mpr hz] at atI
    contradiction
  exact fill L exit pos a g r20 r21 r22 r23

#print axioms build
end WordRAM.FieldCPU.Repair.Reseat.Strip
