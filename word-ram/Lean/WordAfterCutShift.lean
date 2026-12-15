import WordAfterCutBand
import WordAfterCutDerived
namespace WordRAM.Native.Pane.AfterCut.Roll
open WordRAM WordRAM.Native Ordinary Low32
open WordRAM.Native.Probe (index Lines)
open WordBootAuxCPU (atPC inst)
open WordBootCursor (write write_other write_read)
open WordBootGate (save ownEnv)
open WordWide (lit)
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc h i z N P fee K:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ:State b f} {H J:File b} {prog:List Code}

theorem paintAt {E:Expr} (site:Lines b pc (paint pc E) prog)
    (ev:Eval H.main H.env E z fee) (key:z<N) (dst:index σ 23=h) (_low:25<h)
    (ready:atReg H.env .terms N) (wide:Small b (4*N))
    (c:Const H.env) (base:index σ 25=P) (tree:WordRAM.Native.Low32.Flat.Trie.Band.Tree P N K σ) :
    ∃τ J q,Run C I prog (atPC σ H pc) (.step (atPC τ J (pc+19))) q ∧
      q≤fee+WordRAM.Native.Low32.Flat.Trie.costAt N+3 ∧ Placed σ τ H J h (K+z):=by
  have cap:Small b (pc+19):=site.cap
  have hz:Small b z:=wide.down (by omega)
  have hh:Small b h:=dst ▸ (σ.ix (idx b 23)).isLt
  let A:=save H .old z
  have pre:=WordRAM.GaugeRelocated.computeAt (C:=C) (I:=I) (σ:=σ) (J:=H)
    (cap.down (show pc≤pc+19 by omega)) (site.line 0 (by rw [paints]; decide)) ev (nat_fits hz)
  unfold paint at site
  rw [List.append_assoc] at site
  obtain ⟨_,tail⟩:=Consult.Track.Sweep.split site
  change Lines b (pc+1) (WordRAM.Native.Low32.Flat.Trie.route (pc+1)++[storeBlock]) prog at tail
  obtain ⟨middle,last⟩:=Consult.Track.Sweep.split tail
  let S:=Ordinary.go σ (pc+1)
  have conn:Small b (pc+1):=cap.down (by omega)
  have here:S.pc.val=pc+1:=idx_eq conn
  have ct:Const A.env:=⟨by simpa [A,atReg,save,WordRAM.bind] using c.one,
    by simpa [A,atReg,save,WordRAM.bind] using c.neg,c.space⟩
  have rt:atReg A.env .terms N:=by simpa [A,atReg,save,WordRAM.bind] using ready
  have pt:WordRAM.Native.Low32.Flat.Trie.Band.Tree P N K S:=⟨tree.low,tree.room,tree.node,tree.leaf⟩
  obtain ⟨T,J,k,path,cost,now,tied,frame,_⟩:=WordRAM.Native.Low32.Flat.Trie.Band.convert
    (C:=C) (I:=I) (S:=A) (σ:=S) middle here pt ct wide (ownEnv H .old (nat_fits hz)) rt key base
  have addr:index T 23=h:=(frame.keep _ (c.space.down (by decide)) (by decide)).trans dst
  have e:=stamp (C:=C) (I:=I) (H:=J) (σ:=T) (pc:=pc+18) (cap.down (by omega))
    (last.line 0 (by decide)) tied addr
  have line:Ordinary.go T (pc+18)=T:=WordRAM.Native.Pane.Restart.asPC now
  rw [show atPC T J (pc+18)=⟨T,J⟩ from congrArg (fun q=> (⟨q,J⟩:Machine b f)) line] at e
  let out:=WordBootCursor.write T h (K+z)
  have got:Small b (K+z):=tied ▸ (T.ix (idx b 24)).isLt
  refine ⟨out,J,_,Run.more pre (path.append (.one e)),by omega,⟨hh,write_read _ _ got,(write_other _ _ hh (c.space.down (by decide)) (by omega)).trans tied,?_,frame.main,frame.aux,
    ?_,frame.data,frame.out⟩⟩
  · intro p sp lo hi
    exact (write_other _ _ hh sp hi).trans (frame.keep _ sp lo)
  · intro r nr no ni
    exact (frame.signed _ no ni).trans (by simp [A,save,WordRAM.bind,nr])


open _root_.WordRAM.Native.Low32.Flat.Freeze (gap)
theorem branch {yes:Nat} (room:Small b pc)
    (entry:prog.getD pc (.ordinary .abort)=.branch (gap .old .inner) (.reg .labels) yes)
    (c:Const H.env) (x:atReg H.env .old z) (y:atReg H.env .inner K):
    Tick C I prog (atPC σ H pc) (.step (atPC σ H (if z<K then yes else pc+1))) 10:=by
  let v:=(z:Int)+ -1*K
  have t:Tick C I prog (atPC σ H pc) (chosen (go σ pc) H v 1 yes) 10:=by
    unfold Tick Native.fetch atPC
    change Do C I (go σ pc) H (prog.getD (idx b pc).val _) _ _
    rw [idx_eq room,entry]
    exact .branch (Flat.Freeze.test c x y) (var_read c.one)
  have eq:chosen (go σ pc) H v 1 yes=.step (atPC σ H (if z<K then yes else pc+1)):=by
    unfold chosen atPC next go v
    rw [idx_eq room]
    by_cases h:z<K <;> split_ifs <;> first | rfl | omega
  rw [eq] at t
  exact t

def paintIf (pc:Nat) (E:Expr):List Code:=
  [.compute false .old E,.capture .inner (.reg 17),.branch (gap .old .inner) (.reg .labels) (pc+22)]++
    paint (pc+3) (gap .old .inner)

structure Updated (σ τ:State b f) (H J:File b) (h z:Nat):Prop where
  ptr : Small b h
  value : index τ h=z
  copied : index τ 24=z ∨ index τ 24=index σ 24
  keep : ∀p,Small b p→p≠24→p≠h→index τ p=index σ p
  main : J.main=H.main
  aux : J.aux=H.aux
  env : ∀ r : Reg, r ≠ .old → r ≠ .outer → r ≠ .inner → J.env r = H.env r
  data : τ.data=σ.data
  out : τ.out=σ.out

theorem paintIfAt {E:Expr} (site:Lines b pc (paintIf pc E) prog)
    (ev:Eval H.main H.env E z fee) (key:z<K+N) (old:z<K→index σ h=z)
    (elig:index σ 17=K) (dst:index σ 23=h) (low:25<h)
    (ready:atReg H.env .terms N) (wide:Small b (4*N))
    (c:Const H.env) (base:index σ 25=P) (tree:Flat.Trie.Band.Tree P N K σ):
    ∃τ J q,Run C I prog (atPC σ H pc) (.step (atPC τ J (pc+22))) q ∧
      q≤fee+Flat.Trie.costAt N+23 ∧ Updated σ τ H J h z:=by
  have cap:Small b (pc+22):=site.cap
  have hh:Small b h:=dst ▸ (σ.ix (idx b 23)).isLt
  let A:=save H .old z
  let B:=save A .inner K
  have pre:=WordRAM.GaugeRelocated.computeAt (C:=C) (I:=I) (σ:=σ) (J:=H)
    (cap.down (show pc≤pc+22 by omega)) (site.line 0 (by change 0<22;decide)) ev ev.fits
  have plus:=WordBootGate.captureAt (C:=C) (I:=I) (pc:=pc+1) (σ:=σ) (H:=A) (dst:=.inner) (a:=.reg 17)
    (cap.down (by omega)) (site.line 1 (by change 1<22;decide))
  rw [show labelAt σ (.reg 17)=K from elig] at plus
  have cfg:Const B.env:=⟨c.one,c.neg,c.space⟩
  have x:atReg B.env .old z:=ownEnv H .old ev.fits
  have y:atReg B.env .inner K:=ownEnv A .inner (nat_fits (elig ▸ (σ.ix (idx b 17)).isLt))
  have step:=branch (C:=C) (I:=I) (σ:=σ) (H:=B) (pc:=pc+2) (yes:=pc+22)
    (cap.down (by omega)) (site.line 2 (by change 2<22;decide)) cfg x y
  have keep (r:Reg) (m:r≠.old) (_:r≠.outer) (l:r≠.inner):B.env r=H.env r:=by
    simp [B,A,save,WordRAM.bind,m,l]
  by_cases v:z<K
  · rw [ite_eq_left v] at step
    exact ⟨σ,B,_,.more pre (.more plus (.one step)),by omega,hh,old v,.inr rfl,
      fun _ _ _ _=>rfl,rfl,rfl,keep,rfl,rfl⟩
  rw [ite_eq_right v] at step
  have input:=Flat.Trie.gapNat (h:=B.main) cfg x y (by omega)
  unfold paintIf at site
  obtain ⟨_,tail⟩:=Consult.Track.Sweep.split site
  obtain ⟨τ,J,q,path,cost,w⟩:=paintAt (C:=C) (I:=I) (H:=B) tail input (by omega)
      dst low ready wide cfg base tree
  rw [Nat.add_sub_of_le (Nat.le_of_not_gt v)] at w
  refine ⟨τ,J,_,.more pre (.more plus (.more step path)),by omega,hh,w.value,.inl w.copied,
    w.keep,w.main,w.aux,?_,w.data,w.out⟩
  intro r i j k
  exact (w.env r i j k).trans (keep r i j k)

#print axioms paintIfAt
end WordRAM.Native.Pane.AfterCut.Roll
