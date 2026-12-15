import WordAuditBindBackup
import WordAuditPairAcquire
import WordAuditBeacon
import WordAuditSwitching
-- WordAuditBindRows.lean
namespace WordAudit.Anchor.Stripe
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordWide (lit)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {b d k n R w m K:Nat} {V:Store} {M:Nat→Int} {f:Nat→Int}
  {h old y:Mem b} {ρ:Env b} {H:File b}



variable {a z l r:Nat}
def keepSlot (p:Nat) (q:Reg) : Cmd :=.store .coeff (.reg .ti) (lit p) .zero
  (.load .digit (.reg q) (.reg .ti) .zero)
def place : Cmd := .both (keepSlot 7 .seen) (.both (keepSlot 8 .old)
  (.both (.store .digit (.reg .old) (.reg .ti) .zero .zero)
    (.store .digit (.reg .seen) (.reg .ti) .zero (.load .coeff (.reg .ti) (lit 6) .zero))))
def push (h:Mem b) (a z d:Nat) (x:Int) : Mem b :=
  put (put (put (put h .coeff d 7 0 (WordRAM.get h .digit a d 0)) .coeff d 8 0
    (WordRAM.get h .digit z d 0)) .digit z d 0 0) .digit a d 0 x
def pop (h:Mem b) (a z d:Nat) : Mem b :=
  put (put h .digit a d 0 (WordRAM.get h .coeff d 7 0)) .digit z d 0 (WordRAM.get h .coeff d 8 0)
structure Balance (old h:Mem b) (f:Nat→Int) (a z l r:Nat) :Prop where
  cell:∀i j p,h .digit i j p=if l≤j.val ∧ j.val<r ∧ p.val=0 then
    if i.val=a then word b (f j.val) else if i.val=z then word b 0 else old .digit i j p
    else old .digit i j p
  gram:h .gram=old .gram
  pay:∀d,WordRAM.get h .coeff d 6 0=f d
  stash:∀d<r,WordRAM.get h .coeff d 7 0=WordRAM.get old .digit a d 0 ∧
    WordRAM.get h .coeff d 8 0=WordRAM.get old .digit z d 0
  addr:WordRAM.get h .label 0 7 0=a ∧ WordRAM.get h .label 0 8 0=z

theorem Balance.after (p:Balance old h f a z 0 d) (lim:Small b d) (wide:Small b 66):
    Balance old (push h a z d (f d)) f a z 0 (d+1):=by
  have clean (i):WordRAM.get h .digit i d 0=WordRAM.get old .digit i d 0:=by
    simp [WordRAM.get,p.cell,idx_eq lim]
  refine ⟨?_,p.gram,?_,?_,by simpa [push,WordRAM.get,put] using p.addr⟩
  · intro i j k
    simp only [push,put,p.cell]
    split_ifs <;>first | rfl | omega | grind
  · intro i
    simpa [push,WordRAM.get,put,idx_eq (wide.down (by decide:6≤66))] using p.pay i
  · intro i hi
    have si:Small b i:=lim.down (by omega)
    have ra:Fits b (WordRAM.get h .digit a d 0):=(h .digit _ _ _).property
    have rz:Fits b (WordRAM.get h .digit z d 0):=(h .digit _ _ _).property
    by_cases e:i=d
    · subst i
      rw [←clean a,←clean z]
      unfold WordRAM.get at ra rz ⊢
      simp only [push,WordRAM.get,put,idx_eq lim,idx_eq (wide.down (by decide:7≤66)),
        idx_eq (wide.down (by decide:8≤66)),idx_eq small_zero]
      simp [ decode ra,decode rz]
    simpa [push,WordRAM.get,put,idx_eq si,e] using p.stash i (by omega)

theorem Balance.before (p:Balance old h f a z d r) (hl:d<r)
    :
    Balance old (pop h a z d) f a z (d+1) r:=by
  refine ⟨?_,p.gram,by simpa [pop,WordRAM.get,put] using p.pay,
    by simpa [pop,WordRAM.get,put] using p.stash,by simpa [pop,WordRAM.get,put] using p.addr⟩
  intro i j k
  obtain ⟨a₀,z₀⟩:=p.stash d hl
  have fact (i j k:Ix b):word b (WordRAM.get old .digit i.val j.val k.val)=old .digit i j k:=by
    have e(t:Ix b):idx b t.val=t:=Fin.ext (idx_eq t.isLt)
    apply Subtype.ext
    simp only [WordRAM.get,e,decode (old .digit i j k).property]
  simp only [pop,put,p.cell,a₀,z₀]
  split_ifs with e e' <;> first | rfl | omega | simpa [*] using fact i j k | grind

#print axioms Balance.before
end WordAudit.Anchor.Stripe
-- WordAuditBindSurgery.lean
namespace WordAudit.Anchor.Stripe
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordWide (lit)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {b d k n R w m K:Nat} {V:Store} {M:Nat→Int} {f:Nat→Int}
  {h old y:Mem b} {ρ:Env b} {H:File b}



variable {a z l r:Nat}

theorem evPush (p:Balance old h f a z 0 d) (c:Const ρ) (ix:atReg ρ .ti d)
    (en:atReg ρ .seen a) (tip:atReg ρ .old z):
    Exec h ρ place (push h a z d (f d)) 71:=by
  let h₁:=put h .coeff d 7 0 (WordRAM.get h .digit a d 0)
  let h₂:=put h₁ .coeff d 8 0 (WordRAM.get h .digit z d 0)
  let h₃:=put h₂ .digit z d 0 0
  have last:WordRAM.get h₃ .coeff d 6 0=f d:=by
    simpa [h₃,h₂,h₁,WordRAM.get,put,idx_eq (c.space.down (by decide:6≤66))] using p.pay d
  have ev:Eval h₃ ρ (.load .coeff (.reg .ti) (lit 6) .zero) (f d) 16:=by
    rw [←last]
    exact .load (var_read ix) (c.literal 6 (by decide)) zero_read
  have one:Exec h ρ (keepSlot 7 .seen) h₁ 22:=
    .store (var_read ix) (c.literal 7 (by decide)) zero_read
      (.load (var_read en) (var_read ix) zero_read)
  have two:Exec h₁ ρ (keepSlot 8 .old) h₂ 24:=
    .store (var_read ix) (c.literal 8 (by decide)) zero_read
      (.load (var_read tip) (var_read ix) zero_read)
  have third:Exec h₂ ρ (.store .digit (.reg .old) (.reg .ti) .zero .zero) h₃ 5:=
    .store (var_read tip) (var_read ix) zero_read .zero
  exact .both one (.both two (.both third (.store (var_read en) (var_read ix) zero_read ev)))

theorem evPop (p:Balance old h f a z d n) (c:Const ρ) (ix:atReg ρ .ti d):
    Exec h ρ (.both (reset 7) (reset 8)) (pop h a z d) 82:=by
  have first:Eval h ρ (savedLabel 7) a 18:=by
    rw [←p.addr.1]
    exact .load zero_read (c.literal 7 (by decide)) zero_read
  let h₁:=put h .digit a d 0 (WordRAM.get h .coeff d 7 0)
  have last:Eval h₁ ρ (savedLabel 8) z 20:=by
    rw [←p.addr.2]
    exact .load zero_read (c.literal 8 (by decide)) zero_read
  exact .both (.store first (var_read ix) zero_read
      (.load (var_read ix) (c.literal 7 (by decide)) zero_read))
    (.store last (var_read ix) zero_read
      (.load (var_read ix) (c.literal 8 (by decide)) zero_read))

theorem withIndex (c:Const ρ) (lim:Small b d):
    Const (bind ρ .ti d) ∧ atReg (bind ρ .ti d) .ti d:=by
  exact ⟨⟨c.one,c.neg,c.space⟩,by simp [atReg,WordRAM.bind,decode (nat_fits lim)]⟩

theorem unroll (p:Balance old h f a z 0 n) (c:Const ρ) (lim:Small b n) (le:d≤n):
    ∃y,Steps h ρ .ti (.both (reset 7) (reset 8)) d y (1+85*d) ∧ Balance old y f a z d n:=by
  induction d with
  | zero=>exact ⟨_,.start,p⟩
  | succ d ih=>
    obtain ⟨y,ev,v⟩:=ih (by omega)
    have sd:Small b d:=lim.down (by omega)
    obtain ⟨ok,ix⟩:=withIndex c sd
    rw [show 1+85*(d+1)=1+85*d+82+3 by omega]
    exact ⟨_,.step ev sd (evPop v ok ix),v.before (by omega)⟩

theorem access (p:Balance old h f a z 0 n)
    (st:WordRAM.get h .label 0 9 0=n) (tab:WordRAM.Table old V m R w)
    (norm:∀i d,(V i d).natAbs≤16) (size:∀i,(M i).natAbs≤K):
    Backed h V M m R w K n:=by
  refine ⟨?_,norm,size⟩
  intro ρ c
  have lim:Small b n:=by
    have t:Fits b (WordRAM.get h .label 0 9 0):=(h _ _ _ _).property
    rw [st] at t;exact t
  have count:Eval h ρ (savedLabel 9) n 22:=by
    rw [←st]
    exact .load zero_read (c.literal 9 (by decide)) zero_read
  obtain ⟨u,ev,v⟩:=unroll p c lim (Nat.le_refl n)
  have same:u .digit=old .digit:=by
    funext i j q;rw [v.cell,ite_eq_right (by omega)]
  rw [show 25+85*n=22+(1+85*n)+2 by omega]
  exact ⟨u,.loop count ev,⟨by simpa only [WordRAM.get,same] using tab.digits,
    by simpa only [WordRAM.get,v.gram] using tab.matrix⟩⟩

#print axioms access
end WordAudit.Anchor.Stripe
-- WordAuditBindRepair.lean
namespace WordAudit.Anchor.Stripe
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordWide (lit)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {b d k n R w m K:Nat} {V:Store} {M:Nat→Int} {f:Nat→Int}
  {h old y:Mem b} {ρ:Env b} {H:File b}



variable {a z l r:Nat}


def labelSlot (p:Nat) (q:Reg):Cmd:=.store .label .zero (lit p) .zero (.reg q)
def record:Cmd:=.both (labelSlot 7 .seen) (.both (labelSlot 8 .old) (labelSlot 9 .terms))
def overlay :Cmd:=.both record (.loop .ti (.reg .terms) place)

theorem record_ok (c:Const ρ) (en:atReg ρ .seen a) (tip:atReg ρ .old z) (cnt:atReg ρ .terms n):
    ∃y,Exec h ρ record y 63 ∧ Balance h y (fun i=>WordRAM.get h .coeff i 6 0) a z 0 0 ∧
      WordRAM.get y .label 0 9 0=n:=by
  let y₁:=put h .label 0 7 0 a
  let y₂:=put y₁ .label 0 8 0 z
  let y₃:=put y₂ .label 0 9 0 n
  have ev:Exec h ρ record y₃ 63:=
    .both (.store zero_read (c.literal 7 (by decide)) zero_read (var_read en))
      (.both (.store zero_read (c.literal 8 (by decide)) zero_read (var_read tip))
        (.store zero_read (c.literal 9 (by decide)) zero_read (var_read cnt)))
  refine ⟨y₃,ev,⟨by intro i j k;rw [ite_eq_right (by omega)];rfl,rfl,fun _=>rfl,
    fun d hd=>False.elim (Nat.not_lt_zero d hd),?_⟩,?_⟩
  · simp [y₃,y₂,y₁,WordRAM.get,put,idx_eq (c.space.down (by decide:7≤66)),
      idx_eq (c.space.down (by decide:8≤66)),idx_eq small_zero,
      decode (nat_fits en.small),decode (nat_fits tip.small)]
  simp [y₃,WordRAM.get,put,idx_eq (c.space.down (by decide:9≤66)),idx_eq small_zero,
    decode (nat_fits cnt.small)]

theorem wind (p:Balance old h f a z 0 0) (st:WordRAM.get h .label 0 9 0=n)
    (c:Const ρ) (en:atReg ρ .seen a) (tip:atReg ρ .old z) (lim:Small b n) (le:d≤n):
    ∃y,Steps h ρ .ti place d y (1+74*d) ∧ Balance old y f a z 0 d ∧
      WordRAM.get y .label 0 9 0=n:=by
  induction d with
  | zero=>exact ⟨_,.start,p,st⟩
  | succ d ih=>
    obtain ⟨y,ev,v,read⟩:=ih (by omega)
    have sd:Small b d:=lim.down (by omega)
    obtain ⟨ok,ix⟩:=withIndex c sd
    rw [show 1+74*(d+1)=1+74*d+71+3 by omega]
    exact ⟨_,.step ev sd (evPush v ok ix en tip),v.after sd c.space,read⟩

theorem overlay_ok (c:Const ρ) (en:atReg ρ .seen a) (tip:atReg ρ .old z) (cnt:atReg ρ .terms n)
    (tab:WordRAM.Table h V m R w) (norm:∀i d,(V i d).natAbs≤16) (size:∀i,(M i).natAbs≤K)
    (coincide:a=z → ∀d<n,WordRAM.get h .coeff d 6 0=0):
    ∃y,Exec h ρ overlay y (67+74*n) ∧ Backed y V M m R w K n ∧
      ∀d<n,WordRAM.get y .digit a d 0-WordRAM.get y .digit z d 0=WordRAM.get h .coeff d 6 0:=by
  obtain ⟨s,beginning,p,st⟩:=record_ok (h:=h) c en tip cnt
  obtain ⟨y,ev,q,last⟩:=wind p st c en tip cnt.small (Nat.le_refl n)
  rw [show 67+74*n=63+(1+(1+74*n)+2) by omega]
  refine ⟨y,.both beginning (.loop (var_read cnt) ev),access q last tab norm size,?_⟩
  intro d hd
  by_cases e:a=z
  · rw [coincide e d hd,e,Int.sub_self]
  have dz:Small b d:=cnt.small.down (by omega)
  have fv:Fits b (WordRAM.get h .coeff d 6 0):=(h _ _ _ _).property
  unfold WordRAM.get at fv ⊢
  simp [q.cell,idx_eq dz,idx_eq en.small,idx_eq tip.small,idx_eq small_zero,hd,Ne.symm e,
    decode fits_zero]
  exact decode fv

#print axioms overlay_ok
end WordAudit.Anchor.Stripe
-- WordAuditBindExpose.lean
namespace WordAudit.Anchor.Stripe
open WordAudit.Pairs.Build (Arms)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}




open WordBootAuxCPU (atPC)
open Probe (index)


variable {V:Store} {P₀:Nat→Int} {g K m R w e r:Nat}
def prepare :List Code:=
  [.lit .labels 1,.lit .scale (-1),.capture .dig (.reg 14),.capture .width (.reg 19),
   .capture .terms (.reg 15), .capture .seen (.reg 16),.compute false .old Shuttle.physical,
   .execute true overlay]
theorem prepare_ok (L:Lines b pc prepare prog) (start:σ.pc.val=pc)
    (size:Small b 66) (key:index σ 14=k) (span:index σ 19=N)
    (reserve:index σ 15=g) (en:index σ 16=e) (tip:Shuttle.Apex S.main k r)
    (tab:WordRAM.Table S.aux V m R w) (norm:∀i d,(V i d).natAbs≤16) (floor:∀i,(P₀ i).natAbs≤K)
    (coincide:e=r → ∀d<g,WordRAM.get S.aux .coeff d 6 0=0):
    ∃Y q,Run C I prog ⟨σ,S⟩ (.step (atPC σ Y (pc+8))) q ∧ q≤172+74*g ∧
      Arms Y.env N k g ∧ Y.main=S.main ∧ Backed Y.aux V P₀ m R w K g ∧
      ∀d<g,WordRAM.get Y.aux .digit e d 0-WordRAM.get Y.aux .digit r d 0=
        WordRAM.get S.aux .coeff d 6 0:=by
  let A:=setReg S .labels 1
  let B:=setReg A .scale (-1)
  let D:=setReg B .dig k
  let E:=setReg D .width N
  let Y:=setReg E .terms g
  have one:Small b 1:=size.down (by decide)
  have sd:Small b k:=key ▸ (σ.ix (idx b 14)).isLt
  have sn:Small b N:=span ▸ (σ.ix (idx b 19)).isLt
  have sg:Small b g:=reserve ▸ (σ.ix (idx b 15)).isLt
  have a:passage C I σ prog pc 0 1 S A 1:=
    Shuttle.pass (op:=.lit .labels 1) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have b₀:passage C I σ prog pc 1 2 A B 1:=
    Shuttle.pass (op:=.lit .scale (-1)) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have c:passage C I σ prog pc 2 3 B D 3:=Shuttle.grab L ⟨by decide,rfl⟩ key
  have u₀:passage C I σ prog pc 3 4 D E 3:=Shuttle.grab L ⟨by decide,rfl⟩ span
  have v₀:passage C I σ prog pc 4 5 E Y 3:=Shuttle.grab L ⟨by decide,rfl⟩ reserve
  have neg:atReg B.env .scale (-1):=by
    have f:Fits b (-1):=one
    simp [B,setReg,WordRAM.bind,atReg,decode f]
  have cnt:atReg A.env .labels (1:Nat):=one_bound one
  have kd:atReg D.env .dig k:=one_bound sd
  have w:atReg E.env .width N:=one_bound sn

  let F₀:=setReg Y .seen e
  have i₀:passage C I σ prog pc 5 6 Y F₀ 3:=Shuttle.grab L ⟨by decide,rfl⟩ en
  have re:Shuttle.Ready F₀.env k N:=⟨⟨cnt,neg,size⟩,kd,w⟩
  obtain ⟨q,read,bound⟩:=Shuttle.resolve re tip
  let G₀:=setReg F₀ .old r
  have i₁:passage C I σ prog pc 6 7 F₀ G₀ (q+2):=
    Shuttle.pass (op:=.compute false .old Shuttle.physical) L ⟨by decide,rfl⟩ (Do.compute read read.fits)
  have g₀:Arms G₀.env N k g:=⟨⟨⟨cnt,neg,size⟩,w,kd⟩,(show atReg Y.env .terms g from one_bound sg)⟩
  have a₀:atReg G₀.env .seen e:=show atReg F₀.env .seen e from
    one_bound (en ▸ (σ.ix (idx b 16)).isLt)
  have z₀:atReg G₀.env .old r:=one_bound (show Small b r from read.fits)
  obtain ⟨res,ev,back,eq⟩:=overlay_ok g₀.toConst a₀ z₀ g₀.funds tab norm floor coincide
  have i₂:passage C I σ prog pc 7 8 G₀ (G₀.save true res) (67+74*g+1):=
    Shuttle.pass (op:=.execute true overlay) L ⟨by decide,rfl⟩ (Do.execute ev)
  have path:=((((((a.andThen b₀).andThen c).andThen u₀).andThen v₀).andThen i₀).andThen i₁).andThen i₂
  have origin:go σ (pc+0)=σ:=by
    have p:idx b pc=σ.pc:=Fin.ext ((idx_eq (L.cap.down (by omega))).trans start.symm)
    simp only [go,Nat.add_zero,p]
  unfold passage at path
  rw [origin] at path
  exact ⟨_,_,path,by omega,g₀,rfl,back,eq⟩

#print axioms prepare_ok
end WordAudit.Anchor.Stripe
-- WordAuditBindWonder.lean
namespace WordAudit.Anchor.Stripe
open WordAudit.Pairs.Build (Arms)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat hiding axes
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}




open WordBootAuxCPU (atPC)
open Probe (index)


variable {V:Store} {P₀:Nat→Int} {g K m R w e r:Nat}

open WordAudit.Pairs
open WordAudit.Foreign.Weave (Intake GateIndex)
variable {base:Nat} {dec:Coord→Option Nat}

theorem identities (r:Realized sc u x k t)
    (same:axes x.pre=axes x): entry x k∈axes x ∧ x.book.tip k∈axes x:=by
  rw [←same]
  have st:=r.pre.state.mounted.st
  have dk:=Slice.docket st r.pre.state.mounted.stock.cab
  exact ⟨st.rowOrder.mem_iff.mpr (r.sites.door.reach _ r.sites.lay.gate).1,
    st.escrow.loc.scope _ r.sites.mem _ (dk.both r.sites.mem).1⟩

theorem evidence (r:Realized sc u x k t)
    (same:axes x.pre=axes x) (st:x.pre.line.desk.s=x.line.desk.s)
    (e:Intake h N x name) (lim:∀i∈axes x,i<N) (small:Small b N)
    (blocks:∀i∈axes x,WordRAM.get h .gram 8 0 i=x.line.desk.s.g.block i+1) (gates:GateIndex h x) :
    Switch.Evidence h k (name (entry x k)) := by
  have enter:entry x k∈axes x:=(identities r same).1
  have plus:x.line.desk.s.g.role (x.book.stalk k)=.plus:=by
    rw [←st]
    exact (r.pre.state.mounted.st.flag r.sites.mem r.sites.pay).2
  have nm:entry x k=x.line.desk.s.entry (x.book.stalk k):=by unfold WordAudit.Foreign.Notify.entry;rw [st]
  have mk:k∈x.book.cs:=r.sites.mem
  have each (i:Nat) (flag:i=(x.book.link k).1 ∨ i=(x.book.link k).2) : i∈axes x:=by
    rw [←same]
    apply r.pre.state.mounted.st.rowOrder.mem_iff.mpr
    apply List.mem_append_right
    apply ParityTight.ends_iff.mpr
    exact ⟨x.book.link k,List.mem_map_of_mem mk,flag⟩
  have left:=each _ (.inl rfl)
  have right:=each _ (.inr rfl)
  have small₁:=lim _ left
  have small₂:=lim _ right
  have live:x.book.stalk k∈axes x:=by unfold Books.stalk;split <;> assumption
  refine ⟨_,_,x.line.desk.s.g.block (x.book.stalk k)+1,entry x k,small.down small₁,
    small.down small₂,?_,?_,?_,(gates _ plus).trans (congrArg Nat.cast nm.symm),(e.view _ enter).fwd⟩
  · simpa [Ingest.dir] using e.index.first _ mk
  · simpa [Ingest.dir] using e.index.last _ mk
  have bit₁:=e.index.bits k mk _ small₁
  unfold Ingest.dir Ingest.bit at bit₁
  have get₁:=blocks _ live
  rw [bit₁]
  unfold Books.stalk at get₁ ⊢
  cases val:x.book.sets k (x.book.link k).1 <;> simpa [val] using get₁

theorem actual (r:Realized sc u x k t) (same:axes x.pre=axes x) (ages:WordOrbit.Address.Fits x name top)
    (rows:∀c,V (base+entry x k) c - V (base+x.book.tip k) c =
      Native.fill dec (fun d=>2*delta u x k d) c)
    (full:∀d<grand u,∃c,dec c=some d)
    (L:Lines b pc prepare prog) (start:σ.pc.val=pc)
    (size:Small b 66) (key:index σ 14=k) (span:index σ 19=N)
    (reserve:index σ 15=grand u) (en:index σ 16=name (entry x k))
    (tip:Shuttle.Apex S.main k (name (x.book.tip k)))
    (tab:WordRAM.Table S.aux V m R w) (norm:∀i d,(V i d).natAbs≤16) (floor:∀i,(P₀ i).natAbs≤K)
    (read:∀d<grand u,WordRAM.get S.aux .coeff d 6 0=delta u x k d):
    ∃Y q,Run C I prog ⟨σ,S⟩ (.step (atPC σ Y (pc+8))) q ∧ q≤172+74*grand u ∧
      Arms Y.env N k (grand u) ∧ Y.main=S.main ∧ Backed Y.aux V P₀ m R w K (grand u) ∧
      Witness sc u x k Y.aux name:=by
  obtain ⟨ma,mz⟩:=identities r same
  have apart (eq:name (entry x k)=name (x.book.tip k)) (d:Nat) (hd:d<grand u) :
      WordRAM.get S.aux .coeff d 6 0=0:=by
    obtain ⟨c,cc⟩:=full d hd
    have p:=rows c
    rw [ages.inj _ ma _ mz eq] at p
    simp [Native.fill,cc] at p
    rw [read _ hd]; omega
  obtain ⟨Y,q,run,fee,ready,main,back,answer⟩:=prepare_ok (C:=C) (I:=I)
    L start size key span reserve en tip tab norm floor apart
  have price(d:Nat)(hd:d<grand u):= (answer d hd).trans (read d hd)
  refine ⟨Y,q,run,fee,ready,main,back,price,?_⟩
  intro d hd i pos
  rw [pair_support r.pre r.sites d hd pos,←price _ hd]
  omega

#print axioms actual
#print axioms evidence
end WordAudit.Anchor.Stripe
