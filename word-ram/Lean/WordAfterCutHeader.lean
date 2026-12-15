import WordFieldTrieRun
import WordGaugeClassArmed
import WordGiftSelect
import WordClockRestartFilm

namespace WordRAM.Native.Pane.AfterCut
open WordRAM WordRAM.Native Ordinary Low32
open WordRAM.Native.Probe (index Lines)
open WordBootAuxCPU (atPC inst)
open WordBootCursor (write write_other write_read)
open WordBootGate (save ownEnv)
open WordWide (lit)
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc h i z N P fee:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ:State b f} {H J:File b} {prog:List Code}

def storeBlock:Code:=.ordinary (.mov (.ptr 23) (.reg 24))
def paint (pc:Nat) (E:Expr):List Code :=
  [.compute false .old E]++WordRAM.Native.Low32.Flat.Trie.route (pc+1)++[storeBlock]

theorem paints (pc:Nat) (E:Expr):(paint pc E).length=19:=rfl

theorem stamp (room:Small b pc)
    (op:prog.getD pc (.ordinary .abort)=storeBlock)
    (src:index σ 24=z) (dst:index σ 23=h):
    Tick C I prog (atPC σ H pc) (.step (atPC (WordBootCursor.write σ h z) H (pc+1))) 1:=by
  have e:σ.ix (idx b 23)=idx b h:=by
    have small:Small b h:=dst ▸ (σ.ix (idx b 23)).isLt
    exact Fin.ext (dst.trans (idx_eq small).symm)
  apply inst room op (R:=.step _)
  unfold dispatch si socket next go WordBootCursor.write
  simp only [idx_eq room,e]
  change index σ 24=z at src
  subst z
  rfl

structure Placed (σ τ:State b f) (H J:File b) (h z:Nat):Prop where
  ptr : Small b h
  value : index τ h=z
  copied : index τ 24=z
  keep : ∀p,Small b p→p≠24→p≠h→index τ p=index σ p
  main : J.main=H.main
  aux : J.aux=H.aux
  env : ∀ r : Reg, r ≠ .old → r ≠ .outer → r ≠ .inner → J.env r = H.env r
  data : τ.data=σ.data
  out : τ.out=σ.out

theorem paintAt {E:Expr} (site:Lines b pc (paint pc E) prog)
    (ev:Eval H.main H.env E z fee) (key:z<N) (dst:index σ 23=h) (_low:25<h)
    (ready:atReg H.env .terms N) (wide:Small b (4*N))
    (c:Const H.env) (base:index σ 25=P) (tree:WordRAM.Native.Low32.Flat.Trie.Tree P N σ) :
    ∃τ J q,Run C I prog (atPC σ H pc) (.step (atPC τ J (pc+19))) q ∧
      q≤fee+WordRAM.Native.Low32.Flat.Trie.costAt N+3 ∧ Placed σ τ H J h z:=by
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
  have pt:WordRAM.Native.Low32.Flat.Trie.Tree P N S:=⟨tree.low,tree.room,tree.node,tree.leaf⟩
  obtain ⟨T,J,k,path,cost,now,tied,frame,_⟩:=WordRAM.Native.Low32.Flat.Trie.convert
    (C:=C) (I:=I) (S:=A) (σ:=S) middle here pt ct wide (ownEnv H .old (nat_fits hz)) rt key base
  have addr:index T 23=h:=(frame.keep _ (c.space.down (by decide)) (by decide)).trans dst
  have e:=stamp (C:=C) (I:=I) (H:=J) (σ:=T) (pc:=pc+18) (cap.down (by omega))
    (last.line 0 (by decide)) tied addr
  have line:Ordinary.go T (pc+18)=T:=WordRAM.Native.Pane.Restart.asPC now
  rw [show atPC T J (pc+18)=⟨T,J⟩ from congrArg (fun q=> (⟨q,J⟩:Machine b f)) line] at e
  let out:=WordBootCursor.write T h z
  refine ⟨out,J,_,Run.more pre (path.append (.one e)),by omega,⟨hh,write_read _ _ hz,(write_other _ _ hh (c.space.down (by decide)) (by omega)).trans tied,?_,frame.main,frame.aux,
    ?_,frame.data,frame.out⟩⟩
  · intro p sp lo hi
    exact (write_other _ _ hh sp hi).trans (frame.keep _ sp lo)
  · intro r nr no ni
    exact (frame.signed _ no ni).trans (by simp [A,save,WordRAM.bind,nr])

def lookup (row:Nat) (e:Expr):Expr:=.load .gram (lit 8) (lit row) e
def addressBlock (logical:Expr):Expr:=.add (lookup 0 logical) (.reg .scale)
def fromSlot : Expr:=addressBlock (.load .gram (lit 27) (lit 12) (.reg .old))

theorem readBlock {E:Expr} (a:Const H.env) (d:Eval H.main H.env E i fee)
    (data:get H.main .gram 8 0 i=(z+1:Nat)) (fit:Small b z) :
    Eval H.main H.env (addressBlock E) z (fee+21):=by
  have e:=Eval.load (a:=.gram)
    (show Eval H.main H.env (lit 8) (8:Nat) 17 from a.literal 8 (by decide))
    zero_read d
  have s:=Eval.add e (var_read a.neg)
    (by rw [data];simpa [Int.natCast_add] using nat_fits fit)
  rw [show get H.main .gram 8 0 i +(-1)=z by rw [data];omega] at s
  unfold addressBlock lookup
  rw [show fee+21=17+1+fee+1+1+1 by omega]
  exact s

theorem readFromSlot {x:Nat} (c:Const H.env) (src:atReg H.env .old x)
    (inv:get H.main .gram 27 12 x=i) (data:get H.main .gram 8 0 i=(z+1:Nat))
    (fit:Small b z) : Eval H.main H.env fromSlot z 103:=by
  have w:=Eval.load (a:=.gram)
    (show Eval H.main H.env (lit 27) (27:Nat) 55 from c.literal 27 (by decide))
    (show Eval H.main H.env (lit 12) (12:Nat) 25 from c.literal 12 (by decide))
    (var_read src)
  rw [inv] at w
  exact readBlock c w data fit

def atSlot (pc:Nat):List Code:= [.capture .old (.reg 22)]++paint (pc+1) fromSlot

theorem slot (site:Lines b pc (atSlot pc) prog)
    (inv:get H.main .gram 27 12 (index σ 22)=i)
    (data:get H.main .gram 8 0 i=(z+1:Nat)) (key:z<N) (dst:index σ 23=h) (low:25<h)
    (ready:atReg H.env .terms N) (wide:Small b (4*N)) (c:Const H.env)
    (base:index σ 25=P) (tree:WordRAM.Native.Low32.Flat.Trie.Tree P N σ) :
    ∃τ J q,Run C I prog (atPC σ H pc) (.step (atPC τ J (pc+20))) q ∧
      q≤WordRAM.Native.Low32.Flat.Trie.costAt N+109 ∧ Placed σ τ H J h z:=by
  have cap:Small b (pc+20):=site.cap
  unfold atSlot at site
  obtain ⟨before,last⟩:=Consult.Track.Sweep.split site
  let A:=save H .old (index σ 22)
  have e:=WordBootGate.captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.old) (a:=.reg 22)
    (cap.down (show pc≤pc+20 by omega)) (before.line 0 (by decide))
  have cfg:Const A.env:=⟨by simpa [A,atReg,save,WordRAM.bind] using c.one,
    by simpa [A,atReg,save,WordRAM.bind] using c.neg,c.space⟩
  have terms:atReg A.env .terms N:=by simpa [A,atReg,save,WordRAM.bind] using ready
  have address:atReg A.env .old (index σ 22):=ownEnv H .old (WordBootGate.captured σ (.reg 22))
  have go:=readFromSlot cfg address inv data (wide.down (by omega))
  obtain ⟨τ,J,k,run,fee,hold⟩:=paintAt (C:=C) (I:=I) (σ:=σ) (H:=A) last go key dst low terms wide cfg base tree
  refine ⟨τ,J,_,Run.more e run,by omega,⟨hold.ptr,hold.value,hold.copied,hold.keep,hold.main,hold.aux,?_,hold.data,hold.out⟩⟩
  intro r l m n
  exact (hold.env _ l m n).trans (by simp [A,save,WordRAM.bind,l])

#print axioms paintAt
#print axioms slot
end WordRAM.Native.Pane.AfterCut
