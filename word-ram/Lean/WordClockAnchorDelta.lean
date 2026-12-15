import WordCPUMixed
import WordSalaryGather
import WordBasisLaunch
import WordBootAuxCPU
import WordAuditLane
namespace WordAudit.Anchor.Delta
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordRAM.Native.Low32.Salary.Gather (desc)
open WordWide (lit)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {b n R w m K a z k:Nat} {V:Store} {M:Nat→Int} {f:Nat→Int}
  {h old y:Mem b} {ρ:Env b} {H:File b}

def blk : Expr := .load .label (.reg .ti) (lit 2) .zero
def pos : Expr := .load .label (.reg .ti) (lit 3) .zero
def read (r:Reg):Expr := .load .digit blk (.reg r) pos
def diff : Expr := .add (read .seen) (.mul (.reg .scale) (read .old))
def div : Expr := .quot diff (lit 2)
def save : Cmd := .store .coeff (.reg .ti) (lit 6) .zero div
def collect : Cmd := .loop .ti (.reg .terms) save

def Chart (h:Mem b) (n R w:Nat):Prop :=
  ∀d<n,∃t p,t<R ∧ p<w ∧ desc w n (t,p)=some d ∧
    get h .label d 2 0=t ∧ get h .label d 3 0=p

def Frame (h y:Mem b) (k:Nat):Prop:=
  ∀A i j p, (A≠.coeff ∨ k≤i.val ∨ j.val≠6 ∨ p.val≠0) →
    y A i j p=h A i j p

theorem Frame.label (s:Frame h y k):y .label=h .label:=by
  funext i j p
  exact s _ _ _ _ (.inl (by decide))

theorem Frame.digit (s:Frame h y k):y .digit=h .digit:=by
  funext i j p
  exact s _ _ _ _ (.inl (by decide))

theorem Frame.gram (s:Frame h y k):y .gram=h .gram:=by
  funext i j p
  exact s _ _ _ _ (.inl (by decide))

theorem Frame.chart (s:Frame h y k) (v:Chart h n R w):Chart y n R w:=by
  intro d hd
  obtain ⟨t,p,lt,lp,u,i,j⟩:=v d hd
  refine ⟨t,p,lt,lp,u,?_,?_⟩ <;> simp only [WordRAM.get,s.label] <;> assumption

theorem Frame.table (s:Frame h y k) (v:Table h V m R w):Table y V m R w:=by
  refine ⟨?_,?_⟩
  · intro t ht i hi p hp; simp only [WordRAM.get,s.digit];exact v.digits t ht i hi p hp
  · intro t ht i hi j hj; simp only [WordRAM.get,s.gram];exact v.matrix t ht i hi j hj

theorem read_ok {d t p i:Nat} {r:Reg} (c:Const ρ) (ix:atReg ρ .ti d)
    (slot:atReg ρ r i) (B:get h .label d 2 0=t) (D:get h .label d 3 0=p)
    (stored:get h .digit t i p=V i (t,p)) :
    Eval h ρ (read r) (V i (t,p)) 20:=by
  have e₂:Eval h ρ (lit 2) (2:Nat) 5:=c.literal 2 (by decide)
  have e₃:Eval h ρ (lit 3) (3:Nat) 7:=c.literal 3 (by decide)
  have l := Eval.load (a:=.label) (var_read ix) e₂ zero_read
  have r' := Eval.load (a:=.label) (var_read ix) e₃ zero_read
  rw [B] at l
  rw [D] at r'
  rw [←stored]
  exact Eval.load l (var_read slot) r'

theorem save_ok {d:Nat} (c:Const ρ) (ix:atReg ρ .ti d) (en:atReg ρ .seen a)
    (tip:atReg ρ .old z) (ct:Chart h n R w) (tab:Table h V m R w)
    (ha:a<m) (hz:z<m) (hd:d<n)
    (eq:∀q,V a q-V z q=Native.fill (desc w n) (fun i=>2*f i) q)
    (small:∀i j,(V i j).natAbs≤16)
    (bounds:∀i<n, -2≤f i ∧ f i≤2) :
    Exec h ρ save (put h .coeff d 6 0 (f d)) 65:=by
  obtain ⟨t,p,ht,hp,dd,blk,pos⟩:=ct _ hd
  have ap := read_ok (V:=V) c ix en blk pos (tab.digits t ht a ha p hp)
  have zp := read_ok (V:=V) c ix tip blk pos (tab.digits t ht z hz p hp)
  have eq':V a (t,p)-V z (t,p)=2*f d:=by simpa [Native.fill,dd] using eq (t,p)
  have neg := Eval.mul (var_read c.neg) zp (c.fits (by have:=small z (t,p);omega))
  have sum := Eval.add ap neg (c.fits (by have:=bounds d hd;omega))
  rw [show V a (t,p)+(-1)*V z (t,p)=2*f d by omega] at sum
  have den:=c.literal (h:=h) 2 (by decide)
  have ev:=Eval.quot sum den (z:=f d) (by decide) rfl (c.fits (by have:=bounds d hd;omega))
  have addr:Eval h ρ (lit 6) (6:Nat) 13:=c.literal 6 (by decide)
  exact .store (var_read ix) addr zero_read ev

theorem inLoop (c:Const ρ) (en:atReg ρ .seen a) (tip:atReg ρ .old z)
    (space:Small b n) (ct:Chart h n R w) (tab:Table h V m R w)
    (ha:a<m) (hz:z<m)
    (eq:∀q,V a q-V z q=Native.fill (desc w n) (fun i=>2*f i) q)
    (small:∀i j,(V i j).natAbs≤16)
    (bounds:∀i<n, -2≤f i ∧ f i≤2) (hk:k≤n) :
    ∃y,Steps h ρ .ti save k y (1+68*k) ∧ Frame h y k ∧
      ∀d<k,get y .coeff d 6 0=f d:=by
  induction k with
  | zero=>exact ⟨h,.start,fun _ _ _ _ _=>rfl,fun d h=>False.elim (Nat.not_lt_zero d h)⟩
  | succ k ih=>
    obtain ⟨y,path,frame,log⟩:=ih (by omega)
    have index:Small b k:=space.down (by omega)
    have c':Const (bind ρ .ti k):=⟨by simpa [atReg,WordRAM.bind] using c.one,
      by simpa [atReg,WordRAM.bind] using c.neg,c.space⟩
    have ee:atReg (bind ρ .ti k) .seen a:=by simpa [atReg,WordRAM.bind] using en
    have zz:atReg (bind ρ .ti k) .old z:=by simpa [atReg,WordRAM.bind] using tip
    have ii:atReg (bind ρ .ti k) .ti k:=by simp [atReg,WordRAM.bind,decode (nat_fits index)]
    let Y:=put y .coeff k 6 0 (f k)
    have e:=save_ok c' ii ee zz (frame.chart ct) (frame.table tab) ha hz (by omega) eq small bounds
    refine ⟨Y,?_,?_,?_⟩
    · rw [show 1+68*(k+1)= (1+68*k)+65+3 by omega]
      exact .step path index e
    · intro A i j p safe
      have same:Y A i j p=y A i j p:=by
        unfold Y put
        split
        · expose_names
          rcases safe with h|h|h|h <;> simp_all
        · rfl
      exact same.trans (frame _ _ _ _ (by
        rcases safe with h|h|h|h
        · exact .inl h
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))))
    · intro d hd
      rw [show Y=put y .coeff k 6 0 (f k) by rfl,
        read_put y .coeff .coeff (space.down (by omega)) (c.space.down (by decide)) small_zero
          k 6 0 (c.fits (by have:=bounds k (by omega);omega))]
      by_cases e:d=k
      · simp [e]
      · simp [e,log d (by omega)]

theorem run (c:Const ρ) (en:atReg ρ .seen a) (tip:atReg ρ .old z)
    (cnt:atReg ρ .terms n) (ct:Chart h n R w) (tab:Table h V m R w)
    (ha:a<m) (hz:z<m)
    (eq:∀q,V a q-V z q=Native.fill (desc w n) (fun i=>2*f i) q)
    (norm:∀i j,(V i j).natAbs≤16)
    (bounds:∀i<n, -2≤f i ∧ f i≤2) :
    ∃y,Exec h ρ collect y (4+68*n) ∧ Frame h y n ∧ ∀d<n,get y .coeff d 6 0=f d:=by
  obtain ⟨y,run,frame,exactly⟩:=inLoop c en tip cnt.small ct tab ha hz eq norm bounds (Nat.le_refl n)
  refine ⟨y,?_,frame,exactly⟩
  rw [show 4+68*n=1+(1+68*n)+2 by omega]
  exact .loop (var_read cnt) run

def code : List Code := [.execute true collect]

theorem extractAt {F:Type} [Lean.Grind.Field F] [DecidableEq F] {q b':Nat}
    {C:Codec F b'} {I:InputROM b b'} {σ:State b b'} {prog:List Code}
    (layout:Probe.Lines b q code prog) (c:Const H.env)
    (en:atReg H.env .seen a) (tip:atReg H.env .old z) (cnt:atReg H.env .terms n)
    (ct:Chart H.aux n R w) (tab:TripleTable H V M m R w K) (ha:a<m) (hz:z<m)
    (eq:∀q,V a q-V z q=Native.fill (desc w n) (fun i=>2*f i) q)
    (bounds:∀i<n, -2≤f i ∧ f i≤2) :
    ∃Y,Run C I prog (atPC σ H q) (.step (atPC σ Y (q+1))) (5+68*n) ∧
      Y.main=H.main ∧ Y.env=H.env ∧ Frame H.aux Y.aux n ∧
      TripleTable Y V M m R w K ∧ ∀d<n,get Y.aux .coeff d 6 0=f d:=by
  obtain ⟨y,run,p,exactly⟩:=run c en tip cnt ct tab.aux ha hz eq tab.norm bounds
  have cmd:=WordRAM.Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=H) (l:=true)
    (layout.cap.down (Nat.le_add_right _ _)) (layout.line 0 (by decide)) run
  refine ⟨H.save true y,?_,rfl,rfl,p,⟨tab.br,tab.bw,p.table tab.aux,tab.main,tab.norm,tab.size⟩,exactly⟩
  rw [show 5+68*n=4+68*n+1 by omega]
  exact .one cmd

#print axioms extractAt
#print axioms run
end WordAudit.Anchor.Delta
