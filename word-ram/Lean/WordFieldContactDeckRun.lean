import WordFieldContactCardLap
namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint.Archive (tail count succTail)
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open WordRAM.Native.Low32.Flat (fromCut)
open WordRAM.FieldCPU.DonorScan.Deck (read)
open WordBootAuxCPU (atPC)
open WordRelative.Source (Reach contactAt)
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortBill (physical)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {b f M E A base : Nat}
  {C : Codec F f} {c : Cursor sc u} {T : TensorBlocks.Table}

theorem FileHeld.trans {A B D : File b} (a : FileHeld A B) (z : FileHeld B D) : FileHeld A D :=
  ⟨z.1.trans a.1,z.2.1.trans a.2.1,fun r i j k=>(z.2.2 r i j k).trans (a.2.2 r i j k)⟩

theorem runDeck (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach T sc u (contactAt c).x) (contact : (src c).Contact sc u)
    (k n J p : Nat) (X : Ctrl F P) (H : File b) (data : Actual c H) (hn : k≤count c)
    (start : Start (loopImage front back maskE) u (jump X front.length) n)
    (pc : loopAfter front≤n) (word : Small b (n+k*fee (physical u.n))) (low : 37≤J)
    (cursor : X.index 25=k) (dst : X.index 24=J) (ptr : X.index 30=p)
    (scratch : X.index 35=M) (addr : X.index 27=base) (blank : X.index 29=0)
    (width : X.index 36=physical u.n)
    (above : M+physical u.n≤J) (before : J+7*k≤E) (endpoints : E<p ∧ p+physical u.n*k≤A)
    (ptrFit : Small b (p+physical u.n*k)) :
    ∃Y B q,Run C ⟨image b C u,weights⟩ (loopImage front back maskE)
        (state C H (jump X front.length)) (.step (state C B (jump Y (loopAfter front)))) q ∧
      q≤k*fee (physical u.n)+1 ∧ Start (loopImage front back maskE) u (jump Y (loopAfter front)) (n+q) ∧
      Y.index 25=0 ∧ Y.index 24=J+7*k ∧ Y.index 30=p+physical u.n*k ∧
      Deck (physical u.n) M A E Y J p ((tail c k).map (src c).board.active) ∧
      (∀i,(i<30∨34<i)→i≠24→i≠25→(i<J∨J+7*k≤i)→(i<p∨p+physical u.n*k≤i)→Y.index i=X.index i) ∧
      Y.field=X.field ∧ Y.value=X.value ∧ Y.result=X.result ∧ FileHeld H B := by
  match k with
  | 0 =>
    have l : front.length+4≤n := by
      unfold loopAfter headPC at pc
      rw [fieldsLen,stubLen] at pc
      omega
    have pos := cursor
    let σ := lower b C X
    have q : read σ 25=0 := (DonorScan.stateIndex C (data.plan.space.down (show 25≤66 by decide))
      (word.down (by exact Nat.le_trans (start.moves.2 25) (by omega)))).trans pos
    have run := loopStop (C:=C) (I:=⟨image b C u,weights⟩) (σ:=σ) (H:=H) (front:=front) (back:=back)
      maskE (word.down (by omega)) q
    have out : Start (loopImage front back maskE) u (jump X (loopAfter front)) (n+1) :=
      ⟨⟨by change loopAfter front≤n+1;omega,fun i=>Nat.le_trans (start.moves.2 i) (by omega)⟩,
        Nat.le_trans start.prog (by omega),Nat.le_trans start.rows (by omega),
        Nat.le_trans start.pairs (by omega),Nat.le_trans start.columns (by omega)⟩
    exact ⟨X,H,1,run,by simp,out,cursor,by simpa using dst,by simpa using ptr,trivial,
      fun _ _ _ _ _ _=>rfl,rfl,rfl,rfl,⟨rfl,rfl,fun _ _ _ _=>rfl⟩⟩
  | k+1 =>
    let N:=physical u.n
    have I : k<count c := by omega
    have xend : J+7*k+7≤E := by simpa only [Nat.mul_succ,Nat.add_assoc] using before
    have pend : p+N*k+N≤A := by simpa only [Nat.mul_succ,Nat.add_assoc] using endpoints.2
    have pf : Small b (p+N*k+N) := by simpa only [Nat.mul_succ,Nat.add_assoc] using ptrFit
    have funds : Small b (n+fee N+k*fee N) := by
      have cc : n+fee N+k*fee N=n+(k+1)*fee N := by rw [Nat.succ_mul];omega
      rwa [cc]
    have room0 : Small b (n+fee N) := funds.down (Nat.le_add_right _ _)
    have pd0 : p+N≤A := by omega
    have fp0 : Small b (p+N) := pf.down (by omega)
    obtain ⟨Z,G,v,head,vFee,mid,next,inc,tick,card,more,hf,hv,hr,hhold⟩:=
      lap (C:=C) (c:=c) (weights:=weights) front back legal re contact data I start pc
        room0 low cursor dst ptr scratch addr blank width above
        (by omega) ⟨endpoints.1,pd0⟩ fp0
    have vfee : v≤fee N:=vFee
    have room1 : Small b (n+v+k*fee N) :=
      funds.down (Nat.add_le_add_right (Nat.add_le_add_left vfee n) _)
    have pend' : p+N+N*k≤A := by omega
    have pf' : Small b (p+N+N*k) := pf.down (by omega)
    have survives (i : Nat) (rr : i<30∨34<i) (a : i≠24) (b : i≠25) (l : i<37) :
        Z.index i=X.index i := more _ rr a b (.inl (by omega)) (.inl (by omega))
    obtain ⟨Y,B,q,run,qFee,post,at25,at24,at30,rest,kept,yf,yv,yr,files⟩:=
      runDeck weights front back legal re contact k (n+v) (J+7) (p+N) Z G (data.keep hhold) (by omega)
        mid (by omega) room1 (by omega) next inc tick
        ((survives 35 (by decide) (by decide) (by decide) (by decide)).trans scratch)
        ((survives 27 (by decide) (by decide) (by decide) (by decide)).trans addr)
        ((survives 29 (by decide) (by decide) (by decide) (by decide)).trans blank)
        ((survives 36 (by decide) (by decide) (by decide) (by decide)).trans width)
        (by omega) (by omega) ⟨by omega,pend'⟩ pf'
    have first : Made N M A E Y J p ((src c).board.active (fromCut c k)) :=
      card.move (fun i a b=>kept _ (.inr (by omega)) (by omega) (by omega) (.inl (by omega)) (.inl (by omega)))
        (fun i a b=>kept _ (.inr (by omega)) (by omega) (by omega) (.inr (by omega)) (.inl (by omega)))
    refine ⟨Y,B,v+q,head.append run,?_,?_,at25,?_,?_,?_,?_,yf.trans hf,yv.trans hv,yr.trans hr,hhold.trans files⟩
    · rw [Nat.succ_mul]
      omega
    · simpa only [Nat.add_assoc] using post
    · rw [at24,Nat.mul_succ]
      omega
    · have e : Y.index 30=p+N+N*k := at30
      change Y.index 30=p+N*(k+1)
      rw [e,Nat.mul_succ]
      omega
    · rw [succTail,List.map_cons]
      exact ⟨first,rest⟩
    intro i br neq neq' off off'
    change i<J∨J+7*(k+1)≤i at off
    change i<p∨p+N*(k+1)≤i at off'
    simp only [Nat.mul_succ] at off off' 
    exact (kept _ br neq neq' (by omega) (show i<p+N∨p+N+N*k≤i by omega)).trans
      (more _ br neq neq' (by omega) (show i<p∨p+N≤i by omega))

#print axioms runDeck
end WordRAM.FieldCPU.ContactSeed.CardWords
