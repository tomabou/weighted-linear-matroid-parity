import WordSpotMerge
import WordClockWashed
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)



theorem combined (L:Program b start stop pc prog)
    (ready:Tape σ start base (job p q xs.length n++ns))
    (region:Area b (base+(job p q xs.length n++ns).length) p q n)
    (eq:Broadcast x H name mapping m r w (grand u) K V M sc)
    (bids:ReadyClock sc u x)
    (len:xs.length+ys.length=n)
    (ax:Loaded σ p name xs) (ay:Loaded σ (p+xs.length) name ys)
    (hx:xs⊆united x) (hy:ys⊆united x) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ Tape τ start (base+5) ns ∧
      Loaded τ q name (xs.merge ys (compareBy (bankKey x true))) ∧
      Broadcast x Y name mapping m r w (grand u) K V M sc ∧
      Frame σ τ p q n ∧ cost≤12+mergeFee r w n := by
  have low:=ready.lo
  have lim:=ready.limit
  have atL:=region.left
  have atR:=region.right
  have cap:=region.lo
  have out:=region.hi
  have gap:=region.split
  simp only [List.length_append,show (job p q xs.length n).length=5 by rfl] at lim atL atR
  have more:index σ 11<index σ 12:=by rw [ready.head];omega
  have pcOK:Small b pc:=L.loop.cap.down (Nat.le_add_right _ _)
  obtain ⟨s,e,a,fresh⟩:=read_run (C:=C) (I:=I) (H:=H) L.read ready.pc pcOK more
    (show Raw σ base (p::(p+xs.length)::q::(p+xs.length)::(p+n)::ns) from ready.toRaw)
  have left:Deck s 6 name xs n:=by
    refine ⟨by rw [a.left];omega,by rw [a.left,show 6+3=9 by decide,a.half],
      by rw [a.left,a.target];omega,?_⟩
    rw [a.left]
    intro d i hit
    have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [a.keep _ (cap.down (by omega)) (by omega)]
    exact ax d i hit
  have right:Deck s 7 name ys n:=by
    refine ⟨by rw [a.right];omega,by rw [a.right,show 7+3=10 by decide,a.finish];omega,
      by rw [a.right,a.target];omega,?_⟩
    rw [a.right]
    intro d i hit
    have lt:d<ys.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [a.keep _ (cap.down (by omega)) (by omega)]
    exact ay d i hit
  obtain ⟨τ,Y,t,run,result,after,bill⟩:=combine (C:=C) (I:=I) L.loop
    (L.read.cap.down (Nat.le_add_right _ _)) bids a.atPc
    (by rw [a.target];omega) (by rw [a.target];exact out) eq len left right hx hy
  have endDst:=a.target
  have small:Small b (base+5+ns.length):=fresh.hi
  refine ⟨τ,Y,_,e.append run,⟨⟨fresh.lo,fresh.hi,?_,?_⟩,result.endPC,?_⟩,
    by rw [←a.target];exact result.output,after,⟨?_,result.matrix.trans a.data,
      result.result.trans a.out⟩,Nat.add_le_add_left bill 12⟩
  · rw [result.keep 11 (small.down (by omega)) (by decide) (by decide) (by decide) (by omega)]
    exact fresh.head
  · intro d i hit
    have step:d<ns.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [result.keep _ (small.down (by omega)) (by omega) (by omega) (by omega) (by omega)]
    exact fresh.cells _ _ hit
  · rw [result.keep 12 (small.down (by omega)) (by decide) (by decide) (by decide) (by omega),
      a.keep 12 (small.down (by omega)) (by decide)]
    omega
  intro i si scratch _ disj
  rw [result.keep _ si (by omega) (by omega) (by omega) (by omega)]
  exact a.keep i si scratch


theorem bilayer (L:Program b start stop pc prog) (bids:ReadyClock sc u x)
    (d:Nat) (ready:Tape σ start base (agenda d p q xs.length++ns))
    (region:Area b (base+(agenda d p q xs.length++ns).length) p q xs.length)
    (eq:Broadcast x H name mapping m r w (grand u) K V M sc)
    (source:Loaded σ (seed d p q) name xs)
    (limit:xs.length≤2^d) (subset:xs⊆united x) :
    ∃τ Y cost,Steps C I prog σ H τ Y cost ∧
      Tape τ start (base+(agenda d p q xs.length).length) ns ∧
      Loaded τ q name (sort (compareBy (bankKey x true)) d xs).1 ∧
      Broadcast x Y name mapping m r w (grand u) K V M sc ∧
      Frame σ τ p q xs.length ∧ cost+14≤sortCharge r w d xs.length := by
  let le:=compareBy (bankKey x true)
  induction d generalizing σ H p q xs ns base with
  | zero => exact ⟨σ,H,0,.inl ⟨rfl,rfl,rfl⟩,ready,source,eq,⟨fun _ _ _ _ _=>rfl,rfl,rfl⟩,
    by simp [sortCharge]⟩
  | succ d ih =>
    let n:=xs.length
    let a:=n/2
    let X:=xs.take a
    let Y:=xs.drop a
    let A:=(sort le d X).1
    let B:=(sort le d Y).1
    let first:=agenda d q p a
    let second:=agenda d (q+a) (p+a) (n-a)
    let tail:=job p q a n
    have la:X.length=a:=by simp [X,a,n];omega
    have lb:Y.length=n-a:=by simp [Y,n]
    have ht:tail.length=5:=rfl
    have fit:X.length≤2^d:=by rw [Nat.pow_succ] at limit;unfold a n at *;omega
    have fit':Y.length≤2^d:=by rw [Nat.pow_succ] at limit;unfold a n at *;omega
    have pa:A.Perm X:=(orderBy (bankKey x true) d X fit).1
    have pb:B.Perm Y:=(orderBy (bankKey x true) d Y fit').1
    have au:A.length=a:=pa.length_eq.trans la
    have bv:B.length=n-a:=pb.length_eq.trans lb
    have an:a≤n:=by unfold a;omega
    have sp:agenda (d+1) p q xs.length=first++second++tail:=rfl
    have cap:=region.lo
    have hi:=region.hi
    have left:=region.left
    have right:=region.right
    have gap:=region.split
    have lo:=ready.lo
    change Small b (p+n) at cap
    change Small b (q+n) at hi
    change p+n≤q ∨ q+n≤p at gap
    rw [sp] at ready left right ⊢
    simp only [List.length_append] at left right
    have sx:Loaded σ (seed d q p) name X:=by
      intro z i e
      apply source z i
      have lt:z<X.length:=(List.getElem?_eq_some_iff.mp e).choose
      rw [show xs=X++Y from (List.take_append_drop _ _).symm,List.getElem?_append_left lt]
      exact e
    have hx:X⊆united x:=fun _ h=>subset (List.mem_of_mem_take h)
    have hy:Y⊆united x:=fun _ h=>subset (List.mem_of_mem_drop h)
    obtain ⟨τ,U,u₁,ex,tape,loaded,kept,clean,pay⟩:=
      ih (σ:=σ) (H:=H) (xs:=X) (p:=q) (q:=p) (ns:=second++tail++ns) (base:=base)
        (by rw [la];simp only [List.append_assoc] at ready ⊢;exact ready)
        (by rw [la];change Area b (base+(first++(second++tail++ns)).length) q p a
            simp only [List.length_append]
            exact ⟨by omega,by omega,hi.down (by omega),cap.down (by omega),by omega⟩)
        eq sx fit hx
    rw [la] at tape clean pay
    change Tape τ start (base+first.length) (second++tail++ns) at tape
    change Loaded τ p name A at loaded
    have sy:Loaded τ (seed d (q+a) (p+a)) name Y:=by
      rw [seed_shift]
      intro z i hit
      have lt:z<Y.length:=(List.getElem?_eq_some_iff.mp hit).choose
      have orig:xs[a+z]?=some i:=by
        rw [show xs=X++Y from (List.take_append_drop _ _).symm,List.getElem?_append_right (by omega),la,
          Nat.add_sub_cancel_left]
        exact hit
      have place:seed d q p=q ∨ seed d q p=p:=by
        suffices hf:∀l v w, seed l v w=v ∨ seed l v w=w from hf _ _ _
        intro l v w;induction l generalizing v w with
        | zero=>exact .inr rfl
        | succ l hl=>exact (hl w v).symm
      have bound:Small b (seed d q p+a+z):=by
        rcases place with w|w <;> rw [w]
        · exact hi.down (by omega)
        exact cap.down (by omega)
      rw [clean.keep _ bound (by omega) (by omega) (by omega),Nat.add_assoc]
      exact source _ _ orig
    obtain ⟨υ,Z,u₂,ey,tape',loaded',kept',clean',pay'⟩:=
      ih (xs:=Y) (p:=q+a) (q:=p+a) (ns:=tail++ns) (base:=base+first.length)
        (by rw [lb];rw [List.append_assoc] at tape;exact tape)
        (by rw [lb];change Area b (base+first.length+(second++(tail++ns)).length) (q+a) (p+a) (n-a)
            simp only [List.length_append]
            exact ⟨by omega,by omega,hi.down (by omega),cap.down (by omega),by omega⟩)
        kept sy fit' hy
    rw [lb] at tape' clean' pay'
    change Tape υ start (base+first.length+second.length) (tail++ns) at tape'
    change Loaded υ (p+a) name B at loaded'
    have keepA:Loaded υ p name A:=by
      intro z i hit
      have lt:z<A.length:=(List.getElem?_eq_some_iff.mp hit).choose
      rw [clean'.keep _ (cap.down (by omega)) (by omega) (by omega) (by omega)]
      exact loaded z i hit
    have len:A.length+B.length=n:=by omega
    obtain ⟨s,T,cost,run,tape'',out,state,post,fee⟩:=
      combined (C:=C) (I:=I) L (n:=n) (xs:=A) (ys:=B)
        (by rw [au];exact tape')
        (by rw [au];change Area b (base+first.length+second.length+(tail++ns).length) p q n
            rw [List.length_append]
            exact ⟨by omega,by omega,cap,hi,gap⟩)
        kept' bids len keepA (by rw [au];exact loaded')
        (fun _ h=>hx (pa.subset h)) (fun _ h=>hy (pb.subset h))
    refine ⟨s,T,_,(ex.append ey).append (.inr run),?_,?_,state,?_,?_⟩
    · rw [List.length_append,List.length_append,ht,
        show base+(first.length+second.length+5)=base+first.length+second.length+5 by omega]
      exact tape''
    · rw [sort]
      change Loaded s q name (merge le n A B).1
      rw [(merged le n A B (Nat.le_of_eq len)).1]
      exact out
    · refine ⟨?_,post.data.trans (clean'.data.trans clean.data),post.out.trans (clean'.out.trans clean.out)⟩
      intro t ht scratch fp fq
      change t<p ∨ p+n≤t at fp
      change t<q ∨ q+n≤t at fq
      rw [post.keep _ ht scratch fp fq,clean'.keep _ ht scratch (by omega) (by omega)]
      exact clean.keep _ ht scratch (by omega) (by omega)
    · have charges:=Nat.add_le_add pay pay'
      unfold sortCharge at charges ⊢
      rw [Nat.add_add_add_comm (14*2^d),←Nat.add_mul (a*d),←Nat.add_mul a, Nat.add_sub_of_le an] at charges
      rw [←Nat.mul_two (14*2^d), Nat.mul_assoc 14] at charges
      unfold mergeFee at fee
      rw [Nat.pow_succ,show xs.length=n by rfl,Nat.mul_succ n d,Nat.add_mul (n*d) n]
      omega


theorem orderedBoth (L:Program b start stop pc prog) (bids:ReadyClock sc u x)
    (d:Nat) (ready:Tape σ start base (agenda d p q xs.length))
    (region:Area b (base+(agenda d p q xs.length).length) p q xs.length)
    (eq:Broadcast x H name mapping m r w (grand u) K V M sc)
    (source:Loaded σ (seed d p q) name xs)
    (limit:xs.length≤2^d) (subset:xs⊆united x) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      Loaded τ q name (sort (compareBy (bankKey x true)) d xs).1 ∧
      Broadcast x Y name mapping m r w (grand u) K V M sc ∧
      Frame σ τ p q xs.length ∧ cost≤sortCharge r w d xs.length := by
  obtain ⟨s,Y,cost,moves,tp,out,state,frame,pay⟩:=
    bilayer (C:=C) (I:=I) (ns:=[]) L bids d (by simpa using ready)
      (by simpa using region) eq source limit subset
  have h:index s 12≤index s 11:=by rw [tp.limit,tp.head];exact Nat.le_refl _
  have fin:WordRAM.Native.Tick C I prog ⟨s,Y⟩ (.step ⟨go s stop,Y⟩) 1:=by
    refine L.read.issue (i:=0) (op:=.le (.reg 12) (.reg 11) stop) (show 0<12 by decide) tp.pc rfl ?_
    change Next.step (if index s 12≤index s 11 then _ else _)=_
    rw [ite_eq_left h]
  refine ⟨go s stop,Y,cost+1,?_,idx_eq L.finish,out,state,⟨frame.keep,frame.data,frame.out⟩,by omega⟩
  rcases moves with ⟨rfl,rfl,rfl⟩|e
  · exact .one fin
  exact e.append (.one fin)


def population (x:Sheet F P):=(united x).mergeSort (compareBy (bankKey x true))

theorem allWashed (L:Program b start stop pc prog) (bids:ReadyClock sc u x)
    (z:Lines b stop (emit Squeeze.machine stop) prog)
    (hxs:xs++[i]=united x)
    (ready:Tape σ start base (agenda d p q (2^d)))
    (region:Area b (base+(agenda d p q (2^d)).length) p q (2^d))
    (eq:Broadcast x H name mapping m r w (grand u) K V M sc)
    (source:Loaded σ (seed d p q) name (pad (xs++[i]) i k))
    (len:(xs++[i]).length+k=2^d)
    (inj:∀ a∈xs++[i],∀b∈xs++[i],name a=name b→a=b)
    (nz:∀a∈xs++[i],name a≠0)
    (r13:index σ 13=q) (r14:index σ 14=q+2^d) (lo:14<base)
    (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n) (cap:Small b (n+trimmedFee r w d)):
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop+width Squeeze.machine ∧
      Loaded τ q name (population x) ∧
      index τ 8=q+(population x).length ∧
      Broadcast x Y name mapping m r w (grand u) K V M sc ∧
      Frame σ τ p q (2^d) ∧ Scratch.Washed H Y ∧ cost≤trimmedFee r w d:=by
  let le:=compareBy (bankKey x true)
  have tr:∀i j k,le i j→le j k→le i k:=
    fun _ _ _ a b=>decide_eq_true (Std.le_trans (of_decide_eq_true a) (of_decide_eq_true b))
  have total:∀i j,le i j || le j i:=by intro i j;simp [le,compareBy];exact Std.le_total
  let us:=pad (xs++[i]) i k
  have lu:us.length=2^d:=by simp only [us,pad,List.length_append,List.length_replicate];simpa using len
  have sub:us⊆united x:=by
    intro j h;rw [←hxs];exact (pad_mem i (by simp) k j).mp h
  have nd:(xs++[i]).Nodup:=by rw [hxs];exact bids.1.state.mounted.st.armed.ready.live.sparse.1.filter _
  let vs:=(sort le d us).1
  have lv:vs.length=2^d:=((sorted le tr total d us (Nat.le_of_eq lu)).1.length_eq).trans lu
  have g:trim name 0 vs=population x:=by
    rw [population,←hxs]
    exact pad_sorted le tr total d i 0 k xs (Nat.le_of_eq lu) nd inj nz
  have safe:Program b start stop pc (Scratch.curtain prog):=
    ⟨Scratch.cover L.read rfl,Scratch.cover L.loop rfl,L.finish⟩
  obtain ⟨s,Y,cost,run',pos,output,eq',frame,pay⟩:=
    orderedBoth (C:=C) (I:=I) safe bids d (xs:=us) (by rw [lu];exact ready)
      (by rw [lu];exact region) eq source (Nat.le_of_eq lu) sub
  obtain ⟨run,pr⟩:=Scratch.expose run'
  rw [lu] at frame pay
  have a:=region.left;have b:=region.right
  have fix (i:Nat) (m:12≤i) (m':i≤14):index s i=index σ i:=
    frame.keep _ (region.hi.down (by omega)) (.inr m) (.inl (by omega)) (.inl (by omega))
  have low':Arena.Low s (n+cost):=Arena.bound low lit run
  obtain ⟨τ,h,go,bill,exit,next,done,stable,data,out⟩:=
    Squeeze.run (C:=C) (H:=Y) (I:=I) (xs:=vs) z pos (by omega)
      ((fix _ (by decide) (by decide)).trans r13) (by rw [lv,fix 14 (by decide) (by decide),r14])
      output (n:=n+cost) (fun i=>low' (idx _ i)) (cap.down (by unfold trimmedFee;omega))
  rw [g] at next done
  refine ⟨τ,Y,_,run.append go,exit,done,next,eq',⟨?_,data.trans frame.data,out.trans frame.out⟩,pr,
    by unfold trimmedFee;omega⟩
  intro i sm ok l r
  exact (stable _ sm (by unfold Squeeze.safe;omega) (by omega)).trans (frame.keep _ sm ok l r)


#print axioms allWashed
end Clock.Agenda
end WordAudit
