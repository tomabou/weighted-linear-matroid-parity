import WordBasisPrimary
/-! A fixed nine-instruction bootstrap, including the captures of
all four variable bounds, both literal constants and the label count. -/
namespace WordRAM.Native.Basis
open WordGram Ordinary ParityCode Lean.Grind
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {b r m w i j d k t u n p a K : Nat} {ρ : Env b} {h g : Mem b}
  {x y z : Int}

variable {F : Type} [Field F] [DecidableEq F] {f s : Nat}
  {σ : State b f} {H : File b} {C : Codec F f} {I : InputROM b f}
  {code : List Code} {L : Nat→Int}

def advance (σ : State b f) : Nat→State b f
  | 0 => σ
  | i+1 => next (advance σ i)

def Placed (code : List Code) (σ : State b f) (line : List Code) :=
  ∀i<line.length, fetch code (advance σ i)=line.getD i (.ordinary .abort)

theorem advance_pc (σ : State b f) (room : Small b (σ.pc.val+i)) :
    (advance σ i).pc.val=σ.pc.val+i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (idx b ((advance σ i).pc.val+1)).val=_
    rw [ih (room.down (by omega)),Nat.add_assoc,idx_eq room]

theorem placed {front back text : List Code}
    (pos : σ.pc.val=front.length) (room : Small b (front.length+text.length)) :
    Placed (front++(text++back)) σ text := by
  intro i lt
  unfold fetch
  rw [advance_pc _ (room.down (by omega)),pos]
  simp only [List.getD,List.getElem?_append_right (show front.length≤front.length+i by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left lt]

structure Slots where
  blocks : Adr
  width : Adr
  shift : Adr
  count : Adr

def countExpr := Expr.add (.reg .outer) (.reg .terms)
def load (a : Slots) : List Code :=
  [.capture .blocks a.blocks,.capture .width a.width,.capture .outer a.shift,
    .capture .terms a.count,.lit .seen 1,.lit .scale (-1),.compute false .labels countExpr,
    .execute false primary,.execute true init]

def grab (H : File b) (σ : State b f) (r : Reg) (a : Adr) :=
  {H with env:=bind H.env r (labelAt σ a)}

def record (H : File b) (r : Reg) (v : Int) := {H with env:=bind H.env r v}

theorem beginAt (a : Slots) (pl : Placed code σ (load a)) (room : Small b (s+n))
    (bound : r*w+1≤s)
    (cr : labelAt σ a.blocks=r) (cw : labelAt σ a.width=w)
    (cs : labelAt σ a.shift=s) (cn : labelAt σ a.count=n) :
    ∃D, Run C I code ⟨σ,H⟩ (.step ⟨advance σ 7,D⟩) 19 ∧
      D.main=H.main ∧ D.aux=H.aux ∧ Plan D.env (s+n) r w ∧
      atReg D.env .outer s ∧ atReg D.env .terms n := by
  let A := grab H σ .blocks a.blocks
  let B := grab A σ .width a.width
  let E := grab B σ .outer a.shift
  let J := grab E σ .terms a.count
  let K := record J .seen 1
  let U := record K .scale (-1)
  let D := record U .labels (s+n : Nat)
  have one : Fits b 1 := room.down (by change 1≤s+n;omega)
  have neg : Fits b (-1) := room.down (by change 1≤s+n;omega)
  have t0 : Tick C I code ⟨σ,H⟩ (.step ⟨advance σ 1,A⟩) 3 := by
    unfold Tick
    change Do C I σ H (fetch code (advance σ 0)) _ _
    rw [pl 0 (by simp [load])]
    exact .capture .blocks a.blocks
  have t1 : Tick C I code ⟨advance σ 1,A⟩ (.step ⟨advance σ 2,B⟩) 3 := by
    unfold Tick;dsimp only;rw [pl 1 (by simp [load])];exact .capture .width a.width
  have t2 : Tick C I code ⟨advance σ 2,B⟩ (.step ⟨advance σ 3,E⟩) 3 := by
    unfold Tick;dsimp only;rw [pl 2 (by simp [load])];exact .capture .outer a.shift
  have t3 : Tick C I code ⟨advance σ 3,E⟩ (.step ⟨advance σ 4,J⟩) 3 := by
    unfold Tick;dsimp only;rw [pl 3 (by simp [load])];exact .capture .terms a.count
  have t4 : Tick C I code ⟨advance σ 4,J⟩ (.step ⟨advance σ 5,K⟩) 1 := by
    unfold Tick;dsimp only;rw [pl 4 (by simp [load])];exact .lit _ one
  have t5 : Tick C I code ⟨advance σ 5,K⟩ (.step ⟨advance σ 6,U⟩) 1 := by
    unfold Tick;dsimp only;rw [pl 5 (by simp [load])];exact .lit _ neg
  have su : atReg U.env .outer s := by
    simp [U,K,J,E,record,grab,atReg,bind,cs,decode (nat_fits (room.down (show s≤s+n by omega)))]
  have nu : atReg U.env .terms n := by
    simp [U,K,J,record,grab,atReg,bind,cn,decode (nat_fits (room.down (show n≤s+n by omega)))]
  have ev : Eval U.main U.env countExpr ((s+n : Nat):Int) 3 := by
    rw [Int.natCast_add];exact .add (var_read su) (var_read nu) (by rw [←Int.natCast_add];exact nat_fits room)
  have t6 : Tick C I code ⟨advance σ 6,U⟩ (.step ⟨advance σ 7,D⟩) 5 := by
    unfold Tick;dsimp only;rw [pl 6 (by simp [load])];exact .compute ev (nat_fits room)
  have sr : Small b r := cr ▸ (σ.ix (socket σ a.blocks)).isLt
  have sw : Small b w := cw ▸ (σ.ix (socket σ a.width)).isLt
  refine ⟨D,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.one t6)))))),
    rfl,rfl,⟨?_,?_,?_,?_,?_,by omega⟩,su,nu⟩
  · simp [D,U,K,J,E,B,A,record,grab,atReg,bind,cr,decode (nat_fits sr)]
  · simp [D,U,K,J,E,B,record,grab,atReg,bind,cw,decode (nat_fits sw)]
  · exact decode (nat_fits room)
  · exact decode one
  exact decode neg

def fee (s n r w : Nat) := 21 + primaryFee s n + initFee r (s+n) w

theorem native (a : Slots) (pl : Placed code σ (load a)) (room : Small b (s+n))
    (bound : r*w+1≤s)
    (cr : labelAt σ a.blocks=r) (cw : labelAt σ a.width=w)
    (cs : labelAt σ a.shift=s) (cn : labelAt σ a.count=n)
    (old : ∀j<n,get H.main .digit j 0 0=L j) (mag : ∀j<n,(L j).natAbs ≤ K) :
    ∃D, Run C I code ⟨σ,H⟩ (.step ⟨advance σ 9,D⟩) (fee s n r w) ∧
      TripleTable D (array r w) (mainStore s (fun j=>if j<n then L j else 0)) (s+n) r w K ∧
      away H.main D.main 0 (s+n) ∧ Initialized H.aux D.aux (s+n) r w := by
  obtain ⟨D,k,hm,ha,plan,out,num⟩ := beginAt (C:=C) (I:=I) (H:=H) a pl room bound cr cw cs cn
  obtain ⟨x,e,free,main⟩ := primary_ok num out room (by omega) old
  obtain ⟨y,d,aux⟩ := init_ok (h:=H.aux) plan
  have mainAt : Tick C I code ⟨advance σ 7,D⟩ (.step ⟨advance σ 8,D.save false x⟩) (primaryFee s n+1) := by
    unfold Tick;dsimp only;rw [pl 7 (by simp [load])]
    rw [←hm] at e
    exact .execute e
  have auxAt : Tick C I code ⟨advance σ 8,D.save false x⟩
      (.step ⟨advance σ 9,⟨x,y,D.env⟩⟩) (initFee r (s+n) w+1) := by
    unfold Tick;dsimp only;rw [pl 8 (by simp [load])]
    rw [←ha] at d
    exact .execute d
  rw [show fee s n r w=19+((primaryFee s n+1)+(initFee r (s+n) w+1)) by unfold fee;omega]
  refine ⟨_,k.append (.more mainAt (.one auxAt)),⟨plan.blocks,plan.width,transfer aux.table,?_,?_,?_⟩,free,aux⟩
  · intro i hi
    change get x .digit 0 i 0=_
    rw [main _ hi]
    unfold mainStore;split
    · rfl
    exact (ite_eq_left (by omega)).symm
  · intro i c
    unfold array;split
    · exact norm _ _ _
    exact Nat.zero_le _
  intro i
  unfold mainStore
  split
  · exact Nat.zero_le _
  dsimp only
  split
  · exact mag _ (by assumption)
  exact Nat.zero_le _

#print axioms native
end WordRAM.Native.Basis
