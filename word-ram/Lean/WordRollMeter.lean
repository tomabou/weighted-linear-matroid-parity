import WordRollVisitGuard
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

theorem bounded (c : Cursor sc u) (lt : k<cuts (contactAt c).x.harvest) :
    Reopen.tip (accounts (contactAt c).x.harvest u) k<remaining (contactAt c).x.harvest u := by
  have h:=renew c
  have eq : (after c).book.cs.length=cuts (contactAt c).x.harvest:=List.length_map _
  have mk : k∈(after c).book.cs:=by rw [h.1,List.mem_range,eq];exact lt
  change Reopen.tip (after c).book k<_
  rw [Reopen.tip,h.2 _ mk]
  unfold cuts at lt
  unfold remaining
  split <;>simp only <;>omega

theorem Preserves.trans {y : Mem b} (eg : Preserves h g) (gy : Preserves g y) :
    Preserves h y := fun i si j k ne sk=>(gy i si j k ne sk).trans (eg i si j k ne sk)
theorem Preserves.id : Preserves h h:=fun _ _ _ _ _ _ =>rfl

structure Meta (h : Mem b) (H : Harvest F P) (u : Input F P) : Prop where
  controls : Controls h H u
  mask : ∀j<cuts H,∀i<remaining H u,
    WordRAM.get h .gram 4 j (i+1)=if mem H u j i then 1 else 0
  tip : ∀j<cuts H,WordRAM.get h .gram 2 j 2=(Reopen.tip (accounts H u) j+1:Nat)
  size : WordRAM.get h .gram 14 0 3=remaining H u

theorem Meta.stay (m : Meta h H u) (eq : Preserves h g) (small : Small b 66) :
    Meta g H u := by
  have six (i j : Nat) (hj : j≤2) := eq 6 (small.down (by decide)) i j (.inl (by decide)) (small.down (by omega))
  refine ⟨⟨fun _ l=>(six _ _ (by decide)).trans (m.controls.mark _ l),
    fun _ l=>(six _ _ (by decide)).trans (m.controls.turn _ l),
    fun _ l=>(six _ _ (by decide)).trans (m.controls.shift _ l)⟩,?_,?_,?_⟩
  · intro i mi j mj
    have s : Small b (remaining H u):=by
      have fit := (h .gram (idx b 14) (idx b 0) (idx b 3)).property
      change WordRAM.Fits b (WordRAM.get h .gram 14 0 3) at fit
      rw [m.size] at fit
      exact fit
    exact (eq 4 (small.down (by decide)) i _ (.inl (by decide)) (s.down mj)).trans (m.mask _ mi _ mj)
  · intro j mj
    exact (eq 2 (small.down (by decide)) j 2 (.inl (by decide)) (small.down (by decide))).trans (m.tip _ mj)
  exact (eq 14 (small.down (by decide)) 0 3 (.inr (by decide)) (small.down (by decide))).trans m.size

structure StateAt (sc : Scalars P) (u : Input F P) (H : Harvest F P) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (J : Native.File b) (m n t i r width K : Nat) : Prop where
  base : ReadyAt J m i (grand u) (cuts H)
  rows : ∃V M D,TripleTable J V M m r width K ∧ Present J.main D (cuts H) ∧
    Wallet sc u H L dec V M D m n t
  saved : Meta J.main H u

structure Job (T : TensorBlocks.Table) (c : Cursor sc u) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (b W K width : Nat) : Prop where
  en : Enabled T sc u (contactAt c).x
  re : Reach T sc u (after c)
  input : WordSize.Axis.Integers sc u W
  raw : Raw sc u (contactAt c).x.harvest L
  room : grand u*(maxPrice u W+maxPrice u W)≤K
  cover : Covers dec (grand u)
  safe : RoomFor b 3 1 K width 1 1
  small : Small b (2*grand u)

theorem up (front tail : List Code) (pc : Small b (front.length+26))
    (job : Job T c L dec b W K width)
    (p : StateAt sc u (contactAt c).x.harvest L dec J m (cuts (contactAt c).x.harvest) t t r width K)
    (lt : t<grand u) (sm : Small b (m+1)) :
    ∃E a,Run C I (front++block false front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E front.length)) a ∧
      a≤rate r width (cuts (contactAt c).x.harvest) m ∧ Preserves J.main E.main ∧
      StateAt sc u (contactAt c).x.harvest L dec E (m+1) (cuts (contactAt c).x.harvest) (t+1) (t+1) r width K := by
  let H:=(contactAt c).x.harvest
  have low:2*t<span u:=by rw [←PortController.totalColumns u job.en.even];omega
  obtain ⟨V,M,D,tab,dir,wa⟩:=p.rows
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
  exact ⟨E,a,run,bill',eq,pos,⟨_,_,_,tb,d,next⟩,p.saved.stay eq p.base.const.space⟩

#print axioms up

theorem down (front tail : List Code) (pc : Small b (front.length+26))
    (job : Job T c L dec b W K width)
    (p : StateAt sc u (contactAt c).x.harvest L dec J m (k+1) (grand u) (k+1) r width K)
    (lt : k<cuts (contactAt c).x.harvest) (sm : Small b (m+1)) :
    ∃E a,Run C I (front++block true front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E front.length)) a ∧
      a≤rate r width (cuts (contactAt c).x.harvest) m ∧ Preserves J.main E.main ∧
      StateAt sc u (contactAt c).x.harvest L dec E (m+1) k (grand u) k r width K := by
  let H:=(contactAt c).x.harvest
  obtain ⟨V,M,D,tab,dir,wa⟩:=p.rows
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
  exact ⟨E,a,run,bill',eq,pos,⟨_,_,_,tb,d,next⟩,p.saved.stay eq p.base.const.space⟩

#print axioms down
end WordRoll.Buckets
