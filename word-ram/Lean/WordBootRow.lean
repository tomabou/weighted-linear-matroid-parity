import WordBootCursor

/-! The first-event scan within one physical row. All chosen cells and
address increments execute the same fixed finite program. -/
namespace WordBootRow
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode PortEvent
open PortController (grand slot Written loc)
open ParityPriceDigits (count)
open WordBootAuxCPU (atPC)
open WordBootGate (sample)
open WordBootCursor (bumpAll)

variable {b f : Nat} {F P : Type} [Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {C : Codec F f} {I : InputROM b f} {u : Input F P} {sc : Scalars P}
  {x : Ctrl F P} {pr : List Code} {p rowEnd : Nat}

structure Layout (pr : List Code) (p rowEnd : Nat) : Prop where
  cell : WordBootCell.Layout pr p (p+16) (p+19)
  keep : WordBootReplace.Placed pr (p+16) (p+19)
  move : WordBootCursor.Placed pr (p+19) p rowEnd

structure Addr (u : Input F P) (b i : Nat) : Prop where
  all : ∀ j ≤ count u, Small b (loc u i (2*j+1)+2)
  col : ∀ j ≤ count u, Small b (j+1)

structure Position (u : Input F P) (σ : State b f) (i j k l : Nat) : Prop where
  row : labelAt σ (.reg 1)=i
  column : labelAt σ (.reg 2)=j
  bestRow : labelAt σ (.reg 3)=k
  bestLine : labelAt σ (.reg 4)=l
  endCol : labelAt σ (.reg 5)=count u
  left : labelAt σ (.reg 11)=loc u i (2*j)
  right : labelAt σ (.reg 12)=loc u i (2*j+1)

structure InputRow (C : Codec F f) (u : Input F P) (x : Ctrl F P) (σ : State b f)
    (H : File b) (i : Nat) : Prop where
  cells : ∀ c<2*count u, C.dec (σ.data (idx b (loc u i c))) = x.field (loc u i c)
  main : ∀ j<count u, ∀ l<count u,
    get H.main .digit j 0 0 ≤ get H.main .digit l 0 0 ↔ x.value (slot j)≤x.value (slot l)
  diffRoom : ∀ j<count u, ∀ l<count u, Fits b (get H.main .digit j 0 0 - get H.main .digit l 0 0)
  scale : (H.env .scale).val = -1
  one : (H.env .outer).val = 1

omit [Field F] [DecidableEq F] in
theorem sample_eq {σ : State b f} {reg addr : Nat}
    (eq : labelAt σ (.reg reg) = addr) (h : Small b addr) :
    sample C σ (.ptr reg) = C.dec (σ.data (idx b addr)) := by
  have ptr : socket σ (.ptr reg) = idx b addr := by
    apply Fin.eq_of_val_eq
    rw [idx_eq h]
    exact eq
  simp only [sample,ptr]

omit [Field F] [DecidableEq F] [IntModule P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem data {σ : State b f} {H : File b} {i j k l : Nat} (s : Position u σ i j k l)
    (a : Addr u b i) (m : InputRow C u x σ H i) (hj : j<count u)
    (hl : l<count u) : WordBootFirstCell.Data C σ H u x i j k l := by
  have high := a.all j (by omega)
  have first : Small b (loc u i (2*j)) := high.down (by unfold loc; omega)
  have second : Small b (loc u i (2*j+1)) := high.down (by omega)
  exact ⟨s.row,s.column,s.bestRow,s.bestLine,
    (sample_eq s.left first).trans (m.cells _ (by omega)),
    (sample_eq s.right second).trans (m.cells _ (by omega)),
    m.scale,m.one,⟨m.main _ hj _ hl,m.main _ hl _ hj⟩,
    ⟨m.diffRoom _ hj _ hl,m.diffRoom _ hl _ hj⟩⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem move_position {σ : State b f} {i j k l : Nat}
    (s : Position u σ i j k l) (a : Addr u b i) (hj : j<count u) (regs : Small b 12) :
    WordBootCursor.FitsCursor σ ∧ Position u (bumpAll σ) i (j+1) k l := by
  have h := a.all j (by omega)
  have bound : WordBootCursor.FitsCursor σ := ⟨regs,by rw [s.column]; exact a.col _ (by omega),
    by rw [s.left]; exact h.down (by unfold loc; omega),by rw [s.right]; exact h⟩
  obtain ⟨c,l',r⟩ := WordBootCursor.nextRegs σ bound
  refine ⟨bound,⟨?_,c.trans (by rw [s.column]),?_,?_,?_,?_,?_⟩⟩
  · rw [WordBootCursor.otherReg _ regs (by decide) (by decide) (by decide) (by decide),s.row]
  · rw [WordBootCursor.otherReg _ regs (by decide) (by decide) (by decide) (by decide),s.bestRow]
  · rw [WordBootCursor.otherReg _ regs (by decide) (by decide) (by decide) (by decide),s.bestLine]
  · rw [WordBootCursor.otherReg _ regs (by decide) (by decide) (by decide) (by decide),s.endCol]
  · rw [l',s.left,loc,loc]
    omega
  · rw [r,s.right,loc,loc]
    omega

theorem row (L : Layout pr p rowEnd) (codeRoom : Small b (p+25)) (regs : Small b 12)
    (w : Written sc u x (grand u)) {i : Nat} (hi : i<u.m) (addr : Addr u b i)
    {j k l : Nat} {σ : State b f} {H : File b}
    (live : j<count u) (bk : k<u.m) (bl : l<count u)
    (pos : Position u σ i j k l) (mem : InputRow C u x σ H i)
    (least : Least u x i j (gap u x k l)) :
    ∃ (z : State b f) (T : File b) (r s fee : Nat),
       Run C I pr (atPC σ H p) (.step (atPC z T rowEnd)) fee ∧ fee≤55*(count u-j) ∧
       z.data=σ.data ∧ z.out=σ.out ∧ T.main=H.main ∧ T.aux=H.aux ∧
       (T.env .scale).val=(H.env .scale).val ∧ (T.env .outer).val=(H.env .outer).val ∧
       labelAt z (.reg 6)=labelAt σ (.reg 6) ∧
       Position u z i (count u) r s ∧ InputRow C u x z T i ∧
       r<u.m ∧ s<count u ∧ Least u x i (count u) (gap u x r s) := by
  let fuel := count u-j
  have amount : fuel=count u-j := rfl
  clear_value fuel
  induction fuel generalizing j k l σ H with
  | zero => omega
  | succ n ih =>
    obtain ⟨σ',H',r,s,cost,t,fee,sameF,sameOut,sameM,sameA,scale,one,
        row',col',r',s',bounds,frame,win⟩ :=
      WordBootFirstCell.advance L.cell L.keep (codeRoom.down (by omega : p+18≤p+25))
        (regs.down (by decide)) w (data pos addr mem live bl) ⟨hi,live⟩ ⟨bk,bl⟩ least
    have sm (j : Nat) (h : j≤12) : Small b j := regs.down h
    have left := (frame 11 (sm _ (by decide)) (by decide) (by decide)).trans pos.left
    have right := (frame 12 regs (by decide) (by decide)).trans pos.right
    have endCol := (frame 5 (sm _ (by decide)) (by decide) (by decide)).trans pos.endCol
    have pos' : Position u σ' i j r s := ⟨row',col',r',s',endCol,left,right⟩
    obtain ⟨safe,next⟩ := move_position pos' addr live regs
    obtain ⟨mv,op,mfee⟩ := WordBootCursor.advance (C:=C) (I:=I) (σ:=σ') (H:=H') L.move
      (by simpa only [Nat.add_assoc] using codeRoom) safe
    rw [col',endCol] at op
    have inp : InputRow C u x (bumpAll σ') H' i := by
      constructor
      · intro c hc
        change C.dec (σ'.data _) = _
        rw [sameF]
        exact mem.cells c hc
      · rw [sameM]; exact mem.main
      · rw [sameM]; exact mem.diffRoom
      · rw [scale]; exact mem.scale
      · rw [one]; exact mem.one
    have ix6 : labelAt (bumpAll σ') (.reg 6)=labelAt σ (.reg 6) :=
      (WordBootCursor.otherReg _ regs (by decide) (by decide) (by decide) (by decide)).trans
        (frame 6 (sm _ (by decide)) (by decide) (by decide))
    by_cases endHere : count u≤j+1
    · rw [ite_eq_left endHere] at op
      have eq : j+1=count u := by omega
      exact ⟨_,_,r,s,cost+mv,t.append op,by omega,sameF,sameOut,sameM,sameA,scale,one,ix6,eq ▸ next,inp,bounds.1,bounds.2,eq ▸ win⟩
    · rw [ite_eq_right endHere] at op
      obtain ⟨z,T,a',b',fee',tail,lim,xf,xout,xm,xa,xs,xo,x6,spec,packed,keya,keyb,done⟩ :=
        ih (by omega) bounds.1 bounds.2 next inp win (by omega)
      exact ⟨z,T,a',b',cost+(mv+fee'),t.append (op.append tail),by omega,xf.trans sameF,xout.trans sameOut,xm.trans sameM,xa.trans sameA,
        xs.trans scale,xo.trans one,x6.trans ix6,spec,packed,keya,keyb,done⟩

#print axioms row
end WordBootRow
