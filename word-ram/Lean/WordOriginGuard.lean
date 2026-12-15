import WordRosterOrigin
namespace WordRoll.Buckets
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (index face inside renewal shiftedP)
open WordOrbit.Packed (priorAxis)
open WordSize (mainAxis maxPrice)
variable {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P} {L : Nat→Nat→Int} {W : Nat}

open WordGram WordRAM
open WordRAM.Native.Stitch (putAt)
open WordRAM.Native.Linear (Rule)
open WordRAM.Native.Consult.Roster (Slot)
open WordRAM.Native.Repack.Active (sources)
variable {V : Store} {M : Nat→Int} {m a b K : Nat} {dec : Coord→Option Nat}
  {A B : List Nat} {D : Nat→Nat} {v : Coord→Int} {z : Int}


open WordRAM.Native.Low32.Salary.Carry (ptr remaining Controls marker turnSign polarity mem mask)
open WordRAM.Native.Dynamic (Feed Same)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
variable {J E : Native.File b} {h : Mem b}


open WordRAM.Native.Low32.Ingest (inc)
open WordRAM.Native.Low32.Salary.Carry (remaining Controls marker polarity mem)
variable {t l : Nat} {U : List Nat}
variable {S : WordTree.Masks} {ρ : Env b} {axis cnt : Expr} {p q : Nat}


open WordRAM.Native (Code TripleTable Run Tick)
open WordRAM.Native.Dynamic (Exact)
open WordRAM.Native.Linear (RoomFor)

open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {r width f₀ s N : Nat} {σ : Ordinary.State b f₀} {C : Ordinary.Codec F f₀} {I : Native.InputROM b f₀} {rev : Bool}
  {ys : Terms Nat} {es : List (Expr×Expr)} {G Y₀ : Native.File b}

variable {g : Mem b}

structure ThreadAt (ot : Nat→Int) (sc : Scalars P) (u : Input F P) (H : Harvest F P) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (J : Native.File b) (m n t i r width K : Nat) : Prop where
  base : ReadyAt J m i (grand u) (cuts H)
  rows : ∃V M D,TripleTable J V M m r width K ∧ Present J.main D (cuts H) ∧
    Wallet sc u H L dec V M D m n t ∧ Slot sc M V dec m (remaining H u+1) H.front.desk.s.origin ot
  saved : Meta J.main H u


variable {ot : Nat→Int}
theorem upO (front tail : List Code) (pc : Small b (front.length+26))
    (job : Job T c L dec b W K width)
    (p : ThreadAt ot sc u (contactAt c).x.harvest L dec J m (cuts (contactAt c).x.harvest) t t r width K)
    (lt : t<grand u) (sm : Small b (m+1)) :
    ∃E a,Run C I (front++block false front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E front.length)) a ∧
      a≤rate r width (cuts (contactAt c).x.harvest) m ∧ Preserves J.main E.main ∧
      ThreadAt ot sc u (contactAt c).x.harvest L dec E (m+1) (cuts (contactAt c).x.harvest) (t+1) (t+1) r width K := by
  let H:=(contactAt c).x.harvest
  have low:2*t<span u:=by rw [←PortController.totalColumns u job.en.even];omega
  obtain ⟨V,M,D,tab,dir,wa,org⟩:=p.rows
  obtain ⟨cost,ev,bill⟩:=real (u:=u) (H:=H) p.base.const p.base.src
    (job.small.down (by omega)) p.base.top (p.saved.controls.turn _ low)
    (fun _ l=>p.saved.mask _ l _ (by unfold remaining;omega))
  let A:=save J .seen (voter H u t)
  have f:=offeredAt (J:=A) (H:=H) (u:=u) (i:=t) (D:=D)
    ⟨p.base.const.one,p.base.const.neg,p.base.const.space⟩ p.base.src
    (job.small.down (by omega)) (ownEnv J .seen ev.fits) (dir _ (sourceKey H u t))
  obtain ⟨z,v,rule,next⟩:=voted job.en (cycle c).1.restart job.input job.raw job.room job.cover wa lt
  obtain ⟨E,a,run,bill',tb,pos,d,eq⟩:=iterate (C:=C) (I:=I) (σ:=σ) (rev:=false) (j:=t+1)
    front tail pc tab p.base dir rfl sm (job.small.down (by omega)) ev (by change cost≤31+32*(reserve H.board).cs.length;omega)
    f rule job.safe (fun _=>lt)
  exact ⟨E,a,run,bill',eq,pos,⟨_,_,_,tb,d,next,extend org _ _⟩,p.saved.stay eq p.base.const.space⟩

#print axioms upO

theorem downO (front tail : List Code) (pc : Small b (front.length+26))
    (job : Job T c L dec b W K width)
    (p : ThreadAt ot sc u (contactAt c).x.harvest L dec J m (k+1) (grand u) (k+1) r width K)
    (lt : k<cuts (contactAt c).x.harvest) (sm : Small b (m+1)) :
    ∃E a,Run C I (front++block true front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E front.length)) a ∧
      a≤rate r width (cuts (contactAt c).x.harvest) m ∧ Preserves J.main E.main ∧
      ThreadAt ot sc u (contactAt c).x.harvest L dec E (m+1) k (grand u) k r width K := by
  let H:=(contactAt c).x.harvest
  obtain ⟨V,M,D,tab,dir,wa,org⟩:=p.rows
  obtain ⟨cost,ev,bill⟩:=child (S:=(accounts H u).sets) p.base.const p.base.src
    (p.saved.tip k lt) (fun j l=>p.saved.mask j (by omega) _ (bounded c lt))
  let A:=save J .seen (par H u k)
  have f:=refundAt (J:=A) (H:=H) (u:=u) (k:=k) (D:=D)
    ⟨p.base.const.one,p.base.const.neg,p.base.const.space⟩ p.base.src
    (ownEnv J .seen ev.fits) (dir _ (Nat.le_trans (limit _ _ k) (Nat.le_of_lt lt))) (dir _ lt)
  obtain ⟨z,v,rule,next⟩:=paid job.en job.re job.input job.raw job.room job.cover wa lt
  obtain ⟨E,a,run,bill',tb,pos,d,eq⟩:=iterate (C:=C) (I:=I) (σ:=σ) (rev:=true) (j:=k)
    front tail pc tab p.base dir rfl sm (p.base.src.small.down (by omega)) ev (by omega)
    f rule job.safe (by simp)
  exact ⟨E,a,run,bill',eq,pos,⟨_,_,_,tb,d,next,extend org _ _⟩,p.saved.stay eq p.base.const.space⟩

#print axioms downO
theorem forwardO (front tail : List Code) (pc : Small b (front.length+26))
    (job : Job T c L dec b W K width)
    (p : ThreadAt ot sc u (contactAt c).x.harvest L dec J m (cuts (contactAt c).x.harvest) t t r width K)
    (eq : t+n=grand u) (sm : Small b (m+n)) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++block false front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E (front.length+27))) a ∧
      a≤n*rate r width (cuts H) (m+n)+12 ∧ Preserves J.main E.main ∧
      ThreadAt ot sc u H L dec E (m+n) (cuts H) (grand u) (grand u) r width K := by
  dsimp only
  induction n generalizing t m J with
  | zero =>
    have g:=guard (C:=C) (I:=I) (σ:=σ) (rev:=false) front tail (pc.down (by omega)) p.base (by omega)
    rw [ite_eq_left (show todo false t (grand u)=0 by simp [todo];omega)] at g
    exact ⟨J,_,.one g,by omega,.id,by rw [←eq];exact p⟩
  | succ n ih =>
    obtain ⟨A,q,step,fee,f,next⟩:=upO (C:=C) (I:=I) (σ:=σ) front tail pc job p (by omega) (sm.down (by omega))
    obtain ⟨E,z,run,bill,s,out⟩:=ih next (by omega) (sm.down (by omega))
    have e:m+1+n=m+(n+1):=by omega
    rw [e] at out bill
    have := Nat.le_trans fee (rateMono (s:=m+(n+1)) (by omega))
    exact ⟨E,_,step.append run,by rw [Nat.succ_mul];omega,f.trans s,out⟩

theorem backwardO (front tail : List Code) (pc : Small b (front.length+26))
    (job : Job T c L dec b W K width)
    (p : ThreadAt ot sc u (contactAt c).x.harvest L dec J m n (grand u) n r width K)
    (le : n≤cuts (contactAt c).x.harvest) (sm : Small b (m+n)) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++block true front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E (front.length+27))) a ∧
      a≤n*rate r width (cuts H) (m+n)+12 ∧ Preserves J.main E.main ∧
      ThreadAt ot sc u H L dec E (m+n) 0 (grand u) 0 r width K := by
  dsimp only
  induction n generalizing m J with
  | zero =>
    have g:=guard (C:=C) (I:=I) (σ:=σ) (rev:=true) front tail (pc.down (by omega)) p.base (by simp)
    rw [ite_eq_left (show todo true 0 (grand u)=0 by rfl)] at g
    exact ⟨J,_,.one g,by omega,.id,p⟩
  | succ n ih =>
    obtain ⟨A,q,step,fee,f,next⟩:=downO (C:=C) (I:=I) (σ:=σ) front tail pc job p le (sm.down (by omega))
    obtain ⟨E,z,run,bill,s,out⟩:=ih next (by omega) (sm.down (by omega))
    have e:m+1+n=m+(n+1):=by omega
    rw [e] at out bill
    have := Nat.le_trans fee (rateMono (s:=m+(n+1)) (by omega))
    exact ⟨E,_,step.append run,by rw [Nat.succ_mul];omega,f.trans s,out⟩

#print axioms forwardO
#print axioms backwardO

open Native.Repack.Active (Published)
theorem passO (front tail : List Code) (pc : Small b (front.length+54))
    (job : Job T c L dec b W K width)
    (p : ThreadAt ot sc u (contactAt c).x.harvest L dec J m (cuts (contactAt c).x.harvest) 0 0 r width K)
    (sm : Small b (m+grand u+cuts (contactAt c).x.harvest)) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++prepare front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E (front.length+55))) a ∧
      a≤toll (grand u) (cuts H) m r width ∧ Preserves J.main E.main ∧
      ThreadAt ot sc u H L dec E (m+grand u+cuts H) 0 (grand u) 0 r width K := by
  dsimp only
  let H:=(contactAt c).x.harvest
  let before := block false front.length
  let back := block true (front.length+28)
  have l : (front++before).length=front.length+27:=by rw [List.length_append,len]
  have l' : (front++before++reset).length=front.length+28:=by rw [List.length_append,l];rfl
  obtain ⟨A,q,t0,b0,f,g⟩:=forwardO (C:=C) (I:=I) (σ:=σ) front (reset++back++tail)
    (pc.down (by omega)) job p (Nat.zero_add _) (sm.down (by omega))
  let B:=save A .old (cuts H)
  have t1:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.old)
    (pc.down (show (front++before).length+0≤front.length+54 by omega))
    (WordBootCell.embedded (front++before) reset (back++tail) 0 (show 0<1 by decide))
    (var_read g.base.top) g.base.top.fit
  have g' : ThreadAt ot sc u H L dec B (m+grand u) (cuts H) (grand u) (cuts H) r width K := by
    obtain ⟨V,M,D,tab,dir,wa,org⟩:=g.rows
    exact ⟨⟨⟨ownEnv A .old g.base.top.fit,g.base.dst,g.base.blk,g.base.dig,
        g.base.count,g.base.top⟩,⟨g.base.const.one,g.base.const.neg,g.base.const.space⟩⟩,
      ⟨V,M,D,⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩,dir,wa,org⟩,g.saved⟩
  obtain ⟨E,y,t2,b2,k,v⟩:=backwardO (C:=C) (I:=I) (σ:=σ) (front++before++reset) tail
    (pc.down (by omega)) job g' (Nat.le_refl _) sm
  dsimp only [H] at b2
  rw [l] at t1
  rw [l'] at t2
  simp only [prepare,before,back,List.append_assoc] at t0 t1 t2 ⊢
  exact ⟨E,_,t0.append (.more t1 t2),by unfold toll;omega,Preserves.trans f k,v⟩

theorem stageO (front tail : List Code) (pc : Small b (front.length+1))
    (job : Job T c L dec b W K width)
    (p : ThreadAt ot sc u (contactAt c).x.harvest L dec J m 0 (grand u) 0 r width K) :
    let H:=(contactAt c).x.harvest
    ∃E V M D,Run C I (front++publish++tail) (atPC σ J front.length)
        (.step (atPC σ E (front.length+2))) 72 ∧ Preserves J.main E.main ∧
      TripleTable E V M m r width K ∧ Published E 0 m ∧ Peripherals E.main H u D ∧
      WordRAM.get E.main .gram 14 0 0=remaining H u ∧ Prior sc H u L M V dec m ∧
      Installed sc H M V dec m D ∧ Slot sc M V dec m 0 0 (fun _=>0) ∧ Slot sc M V dec m (remaining H u+1) H.front.desk.s.origin ot := by
  let H:=(contactAt c).x.harvest
  let g:=put J.main .gram 14 0 0 (remaining H u)
  let A:=J.save false g
  let E:=save A .old 1
  let ins:=Cmd.store .gram (lit 14) .zero .zero (.load .gram (lit 14) .zero (lit 3))
  have fixed:=p.base.const
  have read : Eval J.main J.env (.load .gram (lit 14) .zero (lit 3)) (remaining H u) 38 := by
    change Eval _ _ _ (remaining (contactAt c).x.harvest u) _
    rw [←p.saved.size];exact .load (fixed.literal _ (by decide)) zero_read (fixed.literal _ (by decide))
  have emit : Exec J.main J.env ins g 70 :=
    .store (fixed.literal _ (by decide)) zero_read zero_read read
  have t0:=Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=J) (l:=false) (c:=ins)
    (pc.down (show front.length+0≤front.length+1 by omega))
    (WordBootCell.embedded front publish tail 0 (show 0<2 by decide)) emit
  have t1:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.old)
    pc (WordBootCell.embedded front publish tail 1 (show 1<2 by decide)) fixed.one.fit
  have keep : Native.Low32.Ingest.Same J.main g 14 0 1:=
    .add (j:=0) (i:=0) .id (by decide) _
  have f : Preserves J.main g:=fun a sa i j ne sj=>keep.gr _ sa _ _ sj (by omega)
  have src:=p.saved.stay f fixed.space
  obtain ⟨V,M,D,tab,dir,wa,org⟩:=p.rows
  have s14:=fixed.space.down (show 14≤66 by decide)
  refine ⟨E,V,M,putAt D 0 0,.more t0 (.one t1),f,⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩,
    ⟨⟨ownEnv A .old fixed.one.fit,p.base.dst,p.base.blk,p.base.dig⟩,⟨fixed.one,fixed.neg,fixed.space⟩⟩,
    ⟨src.controls,src.mask,?_,rfl⟩,written s14 small_zero small_zero read.fits,wa.prior,
    closeWallet (cycle c).1.restart job.en job.raw job.cover wa,wa.zero,org⟩
  · intro l hl
    change WordRAM.get g .digit 0 l 0=M l
    unfold WordRAM.get; rw [keep.other _ (by decide)];exact tab.main _ hl
  intro l hl
  change WordRAM.get g .gram 14 (l+1) 0=_
  rw [read_put _ _ _ s14 (p.base.top.small.down hl) small_zero _ _ _ read.fits]
  simp [putAt,dir (l+1) hl]

#print axioms stageO
#print axioms passO

end WordRoll.Buckets

