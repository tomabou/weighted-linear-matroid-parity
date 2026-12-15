import WordBootFooter

/-! Reinitialization after the native row footer and whole first-event
scan. Neither the row footer nor the inner-loop uses precomputed
predicate outcomes. -/
namespace WordBootRows
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode PortEvent
open PortController (grand Written loc span totalColumns Begin)
open ParityPriceDigits (count)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootCursor (bump write addAt write_read write_other bump_read bump_other)
open WordBootRow (InputRow Position Addr)

def tailCode (loop done : Nat) : List Code :=
  [.ordinary (.inc (.reg 1) (.reg 1)),.ordinary (.lit (.reg 2) 0),
   .ordinary (.le (.reg 6) (.reg 1) done),.ordinary (.jump loop)]

structure Tail (pr : List Code) (base loop done : Nat) : Prop where
  point : ∀ j<4, pr.getD (base+j) (.ordinary .abort) = (tailCode loop done).getD j (.ordinary .abort)

variable {b f : Nat} {F P : Type} [Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {C : Codec F f} {I : InputROM b f} {u : Input F P} {sc : Scalars P}
  {x : Ctrl F P} {pr : List Code} {p loop done : Nat}

theorem litAt {σ : State b f} {H : File b} {pc r z : Nat} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .ordinary (.lit (.reg r) z)) :
    Tick C I pr (atPC σ H pc) (.step (atPC (write σ r z) H (pc+1))) 1 := by
  apply inst room entry (R:=.step _)
  unfold dispatch si socket next go write
  simp only [idx_eq room]

def ret (s : State b f) := write (bump s 1) 2 0

theorem tail (L : Tail pr p loop done) (room : Small b (p+3))
    {σ : State b f} {H : File b} (regs : Small b 12)
    (v : Small b (labelAt σ (.reg 1)+1)) :
    ∃ fee, Run C I pr (atPC σ H p) (.step (atPC (ret σ) H
      (if labelAt σ (.reg 6) ≤ labelAt σ (.reg 1)+1 then done else loop))) fee ∧ fee≤4 := by
  have q (j : Nat) (h : j≤3) : Small b (p+j) := room.down (by omega)
  have t0 := addAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=1)
    (room.down (show p≤p+3 by omega)) (L.point 0 (by decide))
  have t1 := litAt (C:=C) (I:=I) (σ:=bump σ 1) (H:=H) (r:=2) (z:=0)
    (q 1 (by decide)) (L.point 1 (by decide))
  have t2 := leAt (C:=C) (I:=I) (σ:=ret σ) (H:=H) (a:=6) (c:=1) (dest:=done)
    (q 2 (by decide)) (L.point 2 (by decide))
  have sm (n : Nat) (h : n≤12) : Small b n := regs.down h
  have h1 : labelAt (ret σ) (.reg 1)=labelAt σ (.reg 1)+1 := by
    unfold ret
    rw [write_other _ _ (sm 2 (by decide)) (sm 1 (by decide)) (by decide),bump_read _ _ v]
  have h6 : labelAt (ret σ) (.reg 6)=labelAt σ (.reg 6) := by
    unfold ret
    rw [write_other _ _ (sm 2 (by decide)) (sm 6 (by decide)) (by decide),
      bump_other _ (sm 1 (by decide)) (sm 6 (by decide)) (by decide)]
  rw [h1,h6] at t2
  by_cases turn : labelAt σ (.reg 6) ≤ labelAt σ (.reg 1)+1
  · rw [ite_eq_left turn] at t2 ⊢
    exact ⟨3,.more t0 (.more t1 (.one t2)),by decide⟩
  · rw [ite_eq_right turn] at t2 ⊢
    have t3 := jumpAt (C:=C) (I:=I) (σ:=ret σ) (H:=H) room (L.point 3 (by decide))
    exact ⟨4,.more t0 (.more t1 (.more t2 (.one t3))),by decide⟩

structure Footer (pr : List Code) (base loop done : Nat) : Prop where
  reset : pr.getD base (.ordinary .abort) = .ordinary (.lit (.reg 8) 0)
  skip : WordBootFooter.Placed pr (base+1) (base+8)
  tail : Tail pr (base+8) loop done

def addrs (u : Input F P) (b : Nat) : Prop :=
  ∀ i<u.m, Addr u b i

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem col_next (even : u.m%2=0) (i : Nat) :
    loc u i (2*count u)+2*u.m=loc u (i+1) 0 ∧
    loc u i (2*count u+1)+2*u.m=loc u (i+1) 1 := by
  have h := totalColumns u even
  unfold grand at h
  simp only [loc,Nat.add_mul,Nat.one_mul,Nat.add_zero]
  omega

omit [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem footer (L : Footer pr p loop done) (room : Small b (p+11)) (regs : Small b 12)
    {σ : State b f} {H : File b} {i k l : Nat}
    (s : Position u σ i (count u) k l) (i0 : i<u.m) (hh : labelAt σ (.reg 6)=u.m)
    (even : u.m%2=0) (mRoom : Small b u.m)
    (hl : Small b (loc u (i+1) 0)) (hr : Small b (loc u (i+1) 1)) :
    ∃ (z : State b f) (fee : Nat), Run C I pr (atPC σ H p)
      (.step (atPC z H (if u.m≤i+1 then done else loop))) fee ∧ fee≤7*u.m+6 ∧
      Position u z (i+1) 0 k l ∧ labelAt z (.reg 6)=u.m ∧ z.data=σ.data ∧ z.out=σ.out := by
  let S := write σ 8 0
  have sm (j : Nat) (h : j≤12) : Small b j := regs.down h
  have t0 := litAt (C:=C) (I:=I) (σ:=σ) (H:=H)
    (room.down (show p≤p+11 by omega)) L.reset
  have m6 : labelAt S (.reg 6)=u.m := by
    unfold S
    rw [write_other _ _ (sm 8 (by decide)) (sm 6 (by decide)) (by decide),hh]
  have m8 : labelAt S (.reg 8)=0 := write_read _ _ small_zero
  have s11 : labelAt S (.reg 11)=loc u i (2*count u) := by
    unfold S
    rw [write_other _ _ (sm 8 (by decide)) (sm 11 (by decide)) (by decide),s.left]
  have s12 : labelAt S (.reg 12)=loc u i (2*count u+1) := by
    unfold S
    rw [write_other _ _ (sm 8 (by decide)) regs (by decide),s.right]
  have eo := col_next (u:=u) even i
  obtain ⟨z,q,pad,fee,df,of,m8',l,r,keep⟩ :=
    WordBootFooter.skip (C:=C) (I:=I) (σ:=S) (H:=H) L.skip
      (room.down (by omega : p+1+6≤p+11)) regs m6 m8 (Nat.zero_le _) mRoom
      (by rw [s11,Nat.sub_zero,eo.1]; exact hl)
      (by rw [s12,Nat.sub_zero,eo.2]; exact hr)
  have parent (j : Nat) (hj : j≤12) (h8:j≠8) (h11:j≠11) (h12:j≠12) :
      labelAt z (.reg j)=labelAt σ (.reg j) :=
    (keep j (sm _ hj) h8 h11 h12).trans (write_other _ _ (sm 8 (by decide)) (sm _ hj) h8)
  have i1 := (parent 1 (by decide) (by decide) (by decide) (by decide)).trans s.row
  have mm := (parent 6 (by decide) (by decide) (by decide) (by decide)).trans hh
  have ir : Small b (labelAt z (.reg 1)+1) := by rw [i1]; exact mRoom.down (by omega)
  obtain ⟨c,res,cfee⟩ := tail (C:=C) (I:=I) (σ:=z) (H:=H) L.tail
    (by simpa only [Nat.add_assoc] using room) regs ir
  rw [i1,mm] at res
  have keepRet (j : Nat) (hj : j≤12) (h1:j≠1) (h2:j≠2) :
      labelAt (ret z) (.reg j)=labelAt z (.reg j) := by
    unfold ret
    rw [write_other _ _ (sm 2 (by decide)) (sm _ hj) h2,
      bump_other _ (sm 1 (by decide)) (sm _ hj) h1]
  refine ⟨ret z,1+(q+c),.more t0 (pad.append res),by omega,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,df,of⟩
  · unfold ret
    rw [write_other _ _ (sm 2 (by decide)) (sm 1 (by decide)) (by decide),bump_read _ _ ir,i1]
  · exact write_read _ _ small_zero
  · rw [keepRet 3 (by decide) (by decide) (by decide),parent 3 (by decide) (by decide) (by decide) (by decide),s.bestRow]
  · rw [keepRet 4 (by decide) (by decide) (by decide),parent 4 (by decide) (by decide) (by decide) (by decide),s.bestLine]
  · rw [keepRet 5 (by decide) (by decide) (by decide),parent 5 (by decide) (by decide) (by decide) (by decide),s.endCol]
  · rw [keepRet 11 (by decide) (by decide) (by decide),l,s11,Nat.sub_zero,eo.1]
  · rw [keepRet 12 (by decide) (by decide) (by decide),r,s12,Nat.sub_zero,eo.2]
  · rw [keepRet 6 (by decide) (by decide) (by decide),mm]

structure Program (pr : List Code) (loop footer done : Nat) : Prop where
  row : WordBootRow.Layout pr loop footer
  tail : Footer pr footer loop done

structure Panel (C : Codec F f) (u : Input F P) (x : Ctrl F P) (σ : State b f)
    (H : File b) : Prop where
  rows : ∀ i<u.m, InputRow C u x σ H i

omit [Field F] [DecidableEq F] [IntModule P] [DecidableLE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Panel.frame {σ z : State b f} {H J : File b} (a : Panel C u x σ H)
    (d : z.data=σ.data) (m : J.main=H.main)
    (s : (J.env .scale).val=(H.env .scale).val) (o : (J.env .outer).val=(H.env .outer).val) :
    Panel C u x z J := by
  constructor
  intro i hi
  have old := a.rows i hi
  constructor
  · rw [d]; exact old.cells
  · rw [m]; exact old.main
  · rw [m]; exact old.diffRoom
  · rw [s]; exact old.scale
  · rw [o]; exact old.one

def perRow (u : Input F P) := 55*count u+7*u.m+6

theorem rows_run {fpc : Nat} (program : Program pr loop fpc done)
    (siteRow : Small b (loop+25)) (siteFooter : Small b (fpc+11)) (regs : Small b 12)
    (w : Written sc u x (grand u))
    (addr : addrs u b)
    (endRoom : ∀ i≤u.m, Small b (loc u i 0) ∧ Small b (loc u i 1))
    (rankRoom : Small b u.m) (even : u.m%2=0) (cols : 0<count u)
    {σ : State b f} {H : File b} {i k l : Nat} (hi : i<u.m)
    (pos : Position u σ i 0 k l) (sz : labelAt σ (.reg 6)=u.m)
    (bk : k<u.m) (bl : l<count u) (panel : Panel C u x σ H)
    (least : Least u x i 0 (gap u x k l)) :
    ∃ (z : State b f) (T : File b) (a c fee : Nat),
      Run C I pr (atPC σ H loop) (.step (atPC z T done)) fee ∧ fee≤(u.m-i)*perRow u ∧
      Panel C u x z T ∧ Position u z u.m 0 a c ∧
      a<u.m ∧ c<count u ∧ Least u x u.m 0 (gap u x a c) := by
  let fuel := u.m-i
  have amount : fuel=u.m-i := rfl
  clear_value fuel
  induction fuel generalizing σ H i k l with
  | zero => omega
  | succ n ih =>
    obtain ⟨r,T,k',l',cost,scan,fee,df,_o,mp,_a,s,o,six,current,_same,bk',bl',winner⟩ :=
      WordBootRow.row program.row siteRow regs w hi (addr i hi) cols bk bl pos (panel.rows i hi) least
    obtain ⟨z,d,tail,fee',pos',m,df',_o'⟩ :=
      footer (C:=C) (I:=I) program.tail siteFooter regs current hi (six.trans sz)
        even rankRoom (endRoom (i+1) (by omega)).1 (endRoom (i+1) (by omega)).2
    have preserved := panel.frame (df'.trans df) mp s o
    have least' := Least.nextRow winner
    have introRun := scan.append tail
    have oneFee : cost+d≤perRow u := by unfold perRow; omega
    by_cases fin : u.m≤i+1
    · rw [ite_eq_left fin] at introRun
      have e : i+1=u.m := by omega
      refine ⟨z,T,k',l',cost+d,introRun,?_,preserved,e ▸ pos',bk',bl',e ▸ least'⟩
      rw [show u.m-i=1 by omega,Nat.one_mul]
      exact oneFee
    · rw [ite_eq_right fin] at introRun
      obtain ⟨final,U,a,c,f,run,lim,place,last,ak,cl,won⟩ :=
        ih (by omega) pos' m bk' bl' preserved least' (by omega)
      refine ⟨final,U,a,c,cost+d+f,introRun.append run,?_,place,last,ak,cl,won⟩
      rw [show u.m-i=(u.m-(i+1))+1 by omega,Nat.add_mul,Nat.one_mul]
      omega

theorem from_begin {fpc : Nat} (program : Program pr loop fpc done)
    (siteRow : Small b (loop+25)) (siteFooter : Small b (fpc+11)) (regs : Small b 12)
    (start : Begin sc u x) (addr : addrs u b)
    (endRoom : ∀ i≤u.m, Small b (loc u i 0) ∧ Small b (loc u i 1))
    (rankRoom : Small b u.m) (even : u.m%2=0) (rank : 0<u.m)
    {σ : State b f} {H : File b} (pos : Position u σ 0 0 0 u.g)
    (size : labelAt σ (.reg 6)=u.m) (panel : Panel C u x σ H) :
    ∃ (z : State b f) (T : File b) (i j fee : Nat),
      Run C I pr (atPC σ H loop) (.step (atPC z T done)) fee ∧
      fee≤u.m*perRow u ∧ Position u z u.m 0 i j ∧ i<u.m ∧ j<count u ∧
      First u x (gap u x i j) := by
  -- The actual score selected below is returned as indices; no exponentially
  -- long scalar gap is emitted by the machine.
  have g : u.g<count u := by unfold count; omega
  obtain ⟨z,T,i,j,fee,run,cost,_pres,pos',hi,hj,l⟩ :=
    rows_run program siteRow siteFooter regs start.prices addr endRoom rankRoom
      even (by omega) rank pos size rank g panel (PortEvent.seed start rank even)
  exact ⟨z,T,i,j,fee,run,by simpa only [Nat.sub_zero] using cost,pos',hi,hj,PortEvent.event start even l⟩

#print axioms rows_run
#print axioms footer
end WordBootRows
