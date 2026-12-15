import WordGaugeDecoder
import WordGaugeClassArmed
import WordBasisLaunch
import WordAllocator

/-! One pass emits child masks in physical and logical coordinates,
route membership in physical coordinates and the row lookup.
An out-of-domain sentinel absorbs aliases of inactive records. -/
namespace WordRAM.Native.Low32.Chrono.Spray
open Lean.Grind Ordinary Probe ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordWide (lit)
open WordRAM.GaugeRelocated (computeAt)
set_option maxRecDepth 8000
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f i j N pc n l a q : Nat} {C:Codec F f} {I:InputROM b f}
  {σ:State b f} {H Y Z:File b} {h m t:Mem b} {prog:List Code} {ρ:Env b}
  {xs:List Nat} {name:Nat→Nat}

def seek:Expr:=.test Scan.fetch (.reg .terms) (.load .gram (lit 8) (lit 13) (.reg .outer))
def mark (p:Nat):Expr:=.load .gram (lit p) (.reg .dig) (Ingest.inc .outer)
def doubled:Expr:=.load .gram (lit 7) (.reg .dig)
  (.add (.add (.reg .outer) (.reg .outer)) (.reg .labels))
def address:Expr:=.add (.load .gram (lit 13) .zero (lit 3)) (.reg .outer)
def deposit:Cmd:=
  .both (.store .label (.reg .ti) (lit 5) (.reg .dig) (.reg .tj))
  (.both (.store .coeff (.reg .ti) (lit 5) (.reg .dig) (.reg .old))
  (.both (.store .label (.reg .ti) (lit 1) (.reg .dig) (.reg .seen))
  (.both (.store .label (.reg .outer) (lit 4) (.reg .dig) (.reg .tj))
    (.store .coeff (.reg .outer) (lit 2) (.reg .dig) (.reg .inner)))))

def code (pc:Nat) : List Code :=
  [.compute false .outer (.reg .terms),
    .branch (.reg .outer) .zero (pc+10),
    .compute false .outer (.add (.reg .outer) (.reg .scale)),
    .compute false .ti seek,
    .compute false .tj (mark 7),
    .compute false .old (mark 15),
    .compute false .seen address,
    .compute false .inner doubled,
    .execute true deposit,.ordinary (.jump (pc+1))]

def mask (h:Mem b) (j i:Nat) := get h .gram 7 j (i+1)
def route (h:Mem b) (j i:Nat) := get h .gram 15 j (i+1)
def slot (xs:List Nat) (name:Nat→Nat) (N i:Nat):=if i∈xs then name i else N

structure InputAt (h:Mem b) (xs:List Nat) (name:Nat→Nat) (N a:Nat): Prop where
  present : Present h N xs
  forward : ∀i∈xs,get h .gram 8 13 i=name i
  inside : ∀i∈xs,i<N
  live : ∀i∈xs,name i<N
  injective : ∀i∈xs,∀k∈xs,name i=name k→i=k
  anchor : get h .gram 13 0 3=a
  capacity : Small b (a+N)
  wide : Small b (2*N)

structure Ready (ρ:Env b) (N j:Nat) extends Const ρ where
  count : atReg ρ .terms N
  child : atReg ρ .dig j

def paint (h m : Mem b) (j i w a:Nat) :=
  put (put (put (put (put m .label w 5 j (mask h j i))
    .coeff w 5 j (route h j i)) .label w 1 j (a+i))
    .label i 4 j (mask h j i)) .coeff i 2 j (mask h j (2*i))

theorem locate (s:InputAt h xs name N a) (r:Ready ρ N j) (p:atReg ρ .outer i) (lt:i<N):
    ∃k,Eval h ρ seek (slot xs name N i) k ∧ k≤80:=by
  have e:=Eval.load (a:=.gram) (r.literal (h:=h) (8:Nat) (by decide)) (r.literal (3:Nat) (by decide))
    (var_read p)
  rw [s.present i lt] at e
  unfold slot
  split
  next m=>
    rw [ite_eq_left m] at e
    have z:=Eval.load (a:=.gram) (r.literal (h:=h) (8:Nat) (by decide)) (r.literal (13:Nat) (by decide))
      (var_read p)
    rw [s.forward i m] at z
    exact ⟨_,.no e (by decide) z,by decide⟩
  next m=>
    rw [ite_eq_right m] at e
    exact ⟨_,.yes e (var_read r.count),by decide⟩

theorem marked (r:Ready ρ N j) (p:atReg ρ .outer i) (lt:i<N) (lim:l≤15):
    Eval h ρ (mark l) (get h .gram l j (i+1)) (1+2*l+1+3+1):=by
  have run := Eval.load (a:=.gram) (h:=h) (i:=l) (j:=j) (k:=i+1) (r.literal (l:Nat) (by omega)) (var_read r.child)
    (Ingest.Const.incAt r.toConst .outer p (r.count.small.down lt))
  exact run

theorem pair (s:InputAt h xs name N a) (r:Ready ρ N j) (p:atReg ρ .outer i) (lt:i<N):
    Eval h ρ doubled (mask h j (2*i)) 22:=by
  have f:Small b (i+i):=s.wide.down (by omega)
  have e:=Eval.add (h:=h) (var_read p) (var_read p) (by rw [←Int.natCast_add];exact nat_fits f)
  rw [←Int.natCast_add] at e
  have t:=Eval.add e (var_read r.one) (by
    rw [show ((i+i:Nat):Int)+1=(↑(2*i+1:Nat):Int) by omega]
    exact nat_fits (s.wide.down (by omega)))
  rw [show ((i+i:Nat):Int)+1=(↑(2*i+1:Nat):Int) by omega] at t
  exact .load (r.literal _ (by decide)) (var_read r.child) t

theorem tag (s:InputAt h xs name N a) (r:Ready ρ N j) (p:atReg ρ .outer i) (lt:i<N):
    Eval h ρ address (a+i:Nat) 38:=by
  have e:=Eval.load (a:=.gram) (r.literal (h:=h) (13:Nat) (by decide)) zero_read
    (r.literal (3:Nat) (by decide))
  rw [s.anchor] at e
  rw [Int.natCast_add]
  exact .add e (var_read p) (by rw [←Int.natCast_add];exact nat_fits (s.capacity.down (by omega)))

theorem push {w:Nat} (r:Ready ρ N j) (p:atReg ρ .outer i) (ptr:atReg ρ .ti w)
    (left:atReg ρ .tj (mask h j i)) (right:atReg ρ .old (route h j i))
    (addr:atReg ρ .seen (a+i:Nat)) (twin:atReg ρ .inner (mask h j (2*i))):
    Exec m ρ deposit (paint h m j i w a) 59:=by
  exact .both (.store (var_read ptr) (r.literal _ (by decide)) (var_read r.child) (var_read left))
    (.both (.store (var_read ptr) (r.literal _ (by decide)) (var_read r.child) (var_read right))
    (.both (.store (var_read ptr) (r.literal _ (by decide)) (var_read r.child) (var_read addr))
    (.both (.store (var_read p) (r.literal _ (by decide)) (var_read r.child) (var_read left))
      (.store (var_read p) (r.literal _ (by decide)) (var_read r.child) (var_read twin)))))

def Spare (reg:Reg) : Prop :=
  reg≠.outer ∧ reg≠.ti ∧ reg≠.tj ∧ reg≠.old ∧ reg≠.seen ∧ reg≠.inner

structure Frame (H Y:File b) (j:Nat): Prop where
  main:Y.main=H.main
  regs:∀z,Spare z→Y.env z=H.env z
  other:∀v,v≠.label→v≠.coeff→Y.aux v=H.aux v
  read:∀v x y z,Small b y→Small b z→
    (z≠j ∨ (v=.label→y≠1∧y≠4∧y≠5)∧(v=.coeff→y≠2∧y≠5))→
    get Y.aux v x y z=get H.aux v x y z

theorem point (loc:Lines b pc (code pc) prog) (pos:atReg H.env .outer i):
    Tick C I prog (atPC σ H (pc+1)) (.step (atPC σ H (if i=0 then pc+10 else pc+2))) 6:=by
  have small:Small b (pc+1):=loc.cap.down (by change pc+1≤pc+10;omega)
  have branch:prog.getD (pc+1) (.ordinary .abort)=.branch (.reg .outer) .zero (pc+10):=loc.line 1 (by change 1<10;decide)
  have t:Tick C I prog (atPC σ H (pc+1)) (chosen (go σ (pc+1)) H i 0 (pc+10)) 6:=by
    unfold Tick Native.fetch atPC
    change Do C I (go σ (pc+1)) H (prog.getD (idx b (pc+1)).val _) _ _
    rw [idx_eq small,branch]
    exact .branch (var_read pos) zero_read
  unfold chosen at t
  by_cases e:i=0
  · rw [ite_eq_left (by omega)] at t
    rw [ite_eq_left e];exact t
  rw [ite_eq_right (by omega),show next (go σ (pc+1))=go σ (pc+2) by simp only [next,go,idx_eq small]] at t
  rw [ite_eq_right e];exact t

theorem single (loc:Lines b pc (code pc) prog) (s:InputAt H.main xs name N a) (r:Ready H.env N j)
   (pos:atReg H.env .outer (i+1:Nat)) (lt:i<N):
    ∃V q,Run C I prog (atPC σ H (pc+1)) (.step (atPC σ V (pc+1))) q ∧
    q≤500 ∧ V.main=H.main ∧ V.aux=paint H.main H.aux j i (slot xs name N i) a ∧
    (∀z,Spare z→V.env z=H.env z) ∧ Ready V.env N j ∧ atReg V.env .outer i:=by
  have room (x:Nat) (h:x≤10):Small b (pc+x):=loc.cap.down (by change pc+x≤pc+10;omega)
  have t₁:=point (C:=C) (I:=I) (σ:=σ) loc pos
  rw [ite_eq_right (Nat.succ_ne_zero i)] at t₁
  have si:Small b i:=r.count.small.down (by omega)
  have dec:=Eval.add (h:=H.main) (var_read pos) (var_read r.neg) (by
    rw [show ((i+1:Nat):Int)+ -1=i by omega];exact nat_fits si)
  rw [show ((i+1:Nat):Int)+ -1=i by omega] at dec
  let V₂:=save H .outer i
  have t₂:=computeAt (J:=H) (C:=C) (I:=I) (σ:=σ) (room 2 (by decide)) (loc.line 2 (by change 2<10;decide)) dec dec.fits
  have p₂:atReg V₂.env .outer i:=ownEnv _ _ dec.fits
  have r₂:Ready V₂.env N j:=⟨⟨r.one,r.neg,r.space⟩,r.count,r.child⟩
  obtain ⟨n,ptr,cost⟩:=locate s r₂ p₂ lt
  let V₃:=save V₂ .ti (slot xs name N i)
  have t₃:=computeAt (J:=V₂) (C:=C) (I:=I) (σ:=σ) (room 3 (by decide)) (loc.line 3 (by change 3<10;decide)) ptr ptr.fits
  have r₃:Ready V₃.env N j:=⟨⟨r.one,r.neg,r.space⟩,r.count,r.child⟩
  have left:=marked (h:=H.main) r₃ (i:=i) p₂ lt (show 7≤15 by decide)
  let V₄:=save V₃ .tj (mask H.main j i)
  have t₄:=computeAt (J:=V₃) (C:=C) (I:=I) (σ:=σ) (room 4 (by decide)) (loc.line 4 (by change 4<10;decide)) left left.fits
  have r₄:Ready V₄.env N j:=⟨⟨r.one,r.neg,r.space⟩,r.count,r.child⟩
  have right:=marked (h:=H.main) r₄ (i:=i) p₂ lt (show 15≤15 by decide)
  let V₅:=save V₄ .old (route H.main j i)
  have t₅:=computeAt (J:=V₄) (C:=C) (I:=I) (σ:=σ) (room 5 (by decide)) (loc.line 5 (by change 5<10;decide)) right right.fits
  have r₅:Ready V₅.env N j:=⟨⟨r.one,r.neg,r.space⟩,r.count,r.child⟩
  have addr:=tag s r₅ p₂ lt
  let V₆:=save V₅ .seen (a+i:Nat)
  have t₆:=computeAt (J:=V₅) (C:=C) (I:=I) (σ:=σ) (room 6 (by decide)) (loc.line 6 (by change 6<10;decide)) addr addr.fits
  have r₆:Ready V₆.env N j:=⟨⟨r.one,r.neg,r.space⟩,r.count,r.child⟩
  have twin:=pair s r₆ p₂ lt
  let V₇:=save V₆ .inner (mask H.main j (2*i))
  have t₇:=computeAt (J:=V₆) (C:=C) (I:=I) (σ:=σ) (room 7 (by decide)) (loc.line 7 (by change 7<10;decide)) twin twin.fits
  have r₇:Ready V₇.env N j:=⟨⟨r.one,r.neg,r.space⟩,r.count,r.child⟩
  have z:=push (h:=H.main) (m:=H.aux) (i:=i) (w:=slot xs name N i) (a:=a) r₇ p₂
    (ownEnv V₂ .ti ptr.fits) (ownEnv V₃ .tj left.fits) (ownEnv V₄ .old right.fits)
    (ownEnv V₅ .seen addr.fits) (ownEnv V₆ .inner twin.fits)
  let V₈:={V₇ with aux:=paint H.main H.aux j i (slot xs name N i) a}
  have t₈:=Launch.executeAt (H:=V₇) (l:=true) (C:=C) (I:=I) (σ:=σ)
    (room 8 (by decide)) (loc.line 8 (by change 8<10;decide)) z
  have t₉:=jumpAt (H:=V₈) (C:=C) (I:=I) (σ:=σ) (dest:=pc+1) (room 9 (by decide)) (loc.line 9 (by change 9<10;decide))
  refine ⟨V₈,_,.more t₁ (.more t₂ (.more t₃ (.more t₄ (.more t₅ (.more t₆ (.more t₇ (.more t₈ (.one t₉)))))))),
    by omega,rfl,rfl,?_,r₇,p₂⟩
  intro z spare
  rcases spare with ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩
  simp [V₈,V₇,V₆,V₅,V₄,V₃,V₂,save,bind,b₁,b₂,b₃,b₄,b₅,b₆]

structure Loaded (h m:Mem b) (xs:List Nat) (name:Nat→Nat) (N j a i:Nat) : Prop where
  member : ∀x∈xs,i≤x→get m .label (name x) 5 j=mask h j x
  traced : ∀x∈xs,i≤x→get m .coeff (name x) 5 j=route h j x
  row : ∀x∈xs,i≤x→get m .label (name x) 1 j=(a+x:Nat)
  child : ∀x<N,i≤x→get m .label x 4 j=mask h j x
  pair : ∀x<N,i≤x→get m .coeff x 2 j=mask h j (2*x)

theorem InputAt.empty (s:InputAt h xs name N a):Loaded h m xs name N j a N:=by
  constructor
  all_goals intro x e v; have z:x<N:=by first | exact e | exact s.inside _ e
  all_goals omega

theorem InputAt.step (s:InputAt h xs name N a) (r:Ready ρ N j) (e:Loaded h m xs name N j a (i+1))
    (lt:i<N) : Loaded h (paint h m j i (slot xs name N i) a) xs name N j a i:=by
  have sameSlot (x:Nat) (mem:x∈xs):name x=slot xs name N i ↔ x=i:=by
    unfold slot
    split
    next h=>exact ⟨s.injective _ mem _ h,fun h=>congrArg name h⟩
    next h=>exact ⟨fun n=>(Nat.ne_of_lt (s.live x mem) n).elim,fun n=>(h (n ▸ mem)).elim⟩
  have small (x:Nat) (l:x<N):Small b x:=r.count.small.down (by omega)
  have f₀:Fits b (mask h j i):=Subtype.property _
  have f₁:Fits b (route h j i):=Subtype.property _
  have f₂:Fits b (a+i):=by rw [←Int.natCast_add];exact nat_fits (s.capacity.down (by omega))
  have f₃:Fits b (mask h j (2*i)):=Subtype.property _
  have lookup (bank:Bank) (x y:Nat) (ax:x<N) (ay:y≤66):
      get (paint h m j i (slot xs name N i) a) bank x y j=
        if bank=.coeff ∧ x=i ∧ y=2 then mask h j (2*i)
        else if bank=.label ∧ x=i ∧ y=4 then mask h j i
        else if bank=.label ∧ x=slot xs name N i ∧ y=1 then (a+i:Int)
        else if bank=.coeff ∧ x=slot xs name N i ∧ y=5 then route h j i
        else if bank=.label ∧ x=slot xs name N i ∧ y=5 then mask h j i
        else get m bank x y j:=by
    unfold paint
    have l:=small _ ax
    have k:=r.space.down ay
    rw [read_put _ _ _ l k r.child.small _ _ _ f₃,
        read_put _ _ _ l k r.child.small _ _ _ f₀,
        read_put _ _ _ l k r.child.small _ _ _ f₂,
        read_put _ _ _ l k r.child.small _ _ _ f₁,
        read_put _ _ _ l k r.child.small _ _ _ f₀]
    simp
  constructor
  · intro x m hi
    rw [lookup _ _ _ (s.live _ m) (by decide)]
    by_cases h:x=i
    · subst x; simp [slot,m]
    simp [sameSlot x m,h,e.member x m (by omega)]
  · intro x m hi
    rw [lookup _ _ _ (s.live _ m) (by decide)]
    by_cases h:x=i
    · subst x; simp [slot,m]
    simp [sameSlot x m,h,e.traced x m (by omega)]
  · intro x m hi
    rw [lookup _ _ _ (s.live _ m) (by decide)]
    by_cases h:x=i
    · subst x; simp [slot,m]
    simp [sameSlot x m,h,e.row x m (by omega)]
  · intro x m hi
    rw [lookup _ _ _ m (by decide)]
    by_cases h:x=i
    · simp [h]
    simp [h,e.child x m (by omega)]
  · intro x m hi
    rw [lookup _ _ _ m (by decide)]
    by_cases h:x=i
    · simp [h]
    simp [h,e.pair x m (by omega)]

theorem Frame.refl : Frame H H j:=⟨rfl,fun _ _=>rfl,fun _ _ _=>rfl,fun _ _ _ _ _ _ _=>rfl⟩

theorem Frame.step (prior:Frame H Y j) (e:Z.main=Y.main)
   (data:Z.aux=paint Y.main Y.aux j i n a)
   (regs:∀z,Spare z→Z.env z=Y.env z) : Frame H Z j:=by
  refine ⟨e.trans prior.main,fun z s=>(regs z s).trans (prior.regs z s),?_,?_⟩
  · intro v l c;rw [data,←prior.other v l c];funext x y z
    simp [paint,put,l,c]
  intro v x y z sy sz avoid
  rw [data,←prior.read v x y z sy sz avoid]
  simp only [paint,get,put,idx_eq sy,idx_eq sz]
  split_ifs <;> grind

theorem sweep (loc:Lines b pc (code pc) prog)
  (s:InputAt H.main xs name N a) (r:Ready Y.env N j) (f:Frame H Y j)
  (stay:Loaded H.main Y.aux xs name N j a i) (u:i≤N) (pos:atReg Y.env .outer i):
    ∃Z q,Run C I prog (atPC σ Y (pc+1)) (.step (atPC σ Z (pc+10))) q ∧
      q≤500*i+6 ∧ Frame H Z j ∧ Loaded H.main Z.aux xs name N j a 0:=by
  induction i generalizing Y with
  | zero =>
    have q:=point (C:=C) (I:=I) (σ:=σ) loc pos
    rw [ite_eq_left rfl] at q
    exact ⟨Y,6,.one q,by decide,f,stay⟩
  | succ i ih =>
    obtain ⟨V,k,step,fee,main,aux,regs,r',pos'⟩:=single (C:=C) (I:=I) (σ:=σ) loc (f.main.symm ▸ s : InputAt Y.main xs name N a) r pos u
    have live:Loaded H.main V.aux xs name N j a i:=by
      rw [aux,f.main];exact s.step r stay u
    obtain ⟨Z,q,rest,bound,fr,done⟩:=ih r' (f.step main aux regs) live (by omega) pos'
    exact ⟨Z,k+q,step.append rest,by omega,fr,done⟩

theorem native (loc:Lines b pc (code pc) prog) (s:InputAt H.main xs name N a)
    (r:Ready H.env N j):
    ∃Z q,Run C I prog (atPC σ H pc) (.step (atPC σ Z (pc+10))) q ∧
      q≤500*N+50 ∧ Frame H Z j ∧ Loaded H.main Z.aux xs name N j a 0:=by
  let V:=save H .outer N
  have room:Small b pc:=loc.cap.down (by omega)
  have first:=computeAt (C:=C) (I:=I) (σ:=σ) (J:=H) room (loc.line 0 (by change 0<10;decide))
    (var_read r.count) r.count.fit
  have frame:Frame H V j:=⟨rfl,fun z p=>by simp [V,save,bind,p.1],fun _ _ _=>rfl,fun _ _ _ _ _ _ _=>rfl⟩
  have ok:Ready V.env N j:=⟨⟨r.one,r.neg,r.space⟩,r.count,r.child⟩
  obtain ⟨Z,q,go,bound,f,loaded⟩:=sweep (C:=C) (I:=I) (σ:=σ) loc s ok frame s.empty (Nat.le_refl N) (ownEnv H .outer r.count.fit)
  exact ⟨Z,3+q,.more first go,by omega,f,loaded⟩

#print axioms native
end WordRAM.Native.Low32.Chrono.Spray

