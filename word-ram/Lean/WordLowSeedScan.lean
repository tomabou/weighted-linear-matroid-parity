import WordLowSeedCell
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

namespace Gate


open WordBootRow (Addr sample_eq move_position)
open WordBootCursor (bumpAll)
open WordBootRows (footer addrs)

def program (p done : Nat) : List Code :=
  [.execute false clean] ++
  block (p+1) (p+15) ++ WordBootCursor.code (p+1) (p+22) ++
  [.ordinary (.lit (.reg 8) 0)] ++ WordBootFooter.code (p+23) (p+30) ++
  WordBootRows.tailCode (p+1) done

structure Program (code : List Code) (p done : Nat) : Prop where
  clear : code.getD p (.ordinary .abort)=.execute false clean
  cell : Layout code (p+1) (p+15)
  move : WordBootCursor.Placed code (p+15) (p+1) (p+22)
  tail : WordBootRows.Footer code (p+22) (p+1) done

theorem program_placed (front back : List Code) (done : Nat) :
    Program (front++program front.length done++back) front.length done := by
  let p:=front.length
  let Z : List Code := [.execute false clean]
  let A := block (p+1) (p+15)
  let B := WordBootCursor.code (p+1) (p+22)
  let D : List Code := [.ordinary (.lit (.reg 8) 0)]
  let E := WordBootFooter.code (p+23) (p+30)
  let T := WordBootRows.tailCode (p+1) done
  change Program (front++(Z++A++B++D++E++T)++back) p done
  refine ⟨?_,?_,?_,⟨?_,?_,?_⟩⟩
  · have e := WordBootCell.embedded front Z (A++B++D++E++T++back) 0 (by decide)
    change _ = Code.execute false clean at e
    simpa only [List.append_assoc,p,Nat.add_zero] using e
  · have a : (front++Z).length=p+1 := by simp only [List.length_append,p];rfl
    have e := placed (front++Z) (B++D++E++T++back) (p+15)
    rw [a] at e
    simpa only [List.append_assoc] using e
  · have a : (front++Z++A).length=p+15 := by simp only [List.length_append,p];rfl
    have e := WordBootCursor.placed (front++Z++A) (D++E++T++back) (p+1) (p+22)
    rw [a] at e
    simpa only [List.append_assoc] using e
  · have a : (front++Z++A++B).length+0=p+22 := by simp only [List.length_append,p];rfl
    rw [←a]
    have e := WordBootCell.embedded (front++Z++A++B) D (E++T++back) 0 (by decide)
    change _ = Code.ordinary (.lit (.reg 8) 0) at e
    simpa only [List.append_assoc] using e
  · have a : (front++Z++A++B++D).length=p+23 := by simp only [List.length_append,p];rfl
    have e := WordBootFooter.placed (front++Z++A++B++D) (T++back) (p+30)
    rw [a] at e
    simpa only [List.append_assoc] using e
  constructor
  intro j hj
  have a : (front++Z++A++B++D++E).length=p+22+8 := by simp only [List.length_append,p];rfl
  rw [←a]
  simpa only [List.append_assoc] using WordBootCell.embedded (front++Z++A++B++D++E) T back j hj

def Matrix (C : Codec F f) (u : Input F P) (σ : State b f) :=
  ∀ i<u.m, ∀ c<2*ParityPriceDigits.count u, C.dec (σ.data (idx b (PortController.loc u i c)))=ParityPad.matrix u i c

theorem scanRow (prog : Program code p done) (space : Small b (p+33))
    (s : Start J file.env) (price : Weights J file.main) (cur : current J file.main i j)
    (hi : i<J.u.m) (hj : j<ParityPriceDigits.count J.u) (pos : Position J.u σ i j k m)
    (addr : Addr J.u b i) (data : Matrix C J.u σ) :
    ∃ target out fee,Run C I code (atPC σ file (p+1)) (.step (atPC target out (p+22))) fee ∧
      fee≤77*(ParityPriceDigits.count J.u-j) ∧ Start J out.env ∧ current J out.main (i+1) 0 ∧
      out.main .digit=file.main .digit ∧ out.aux=file.aux ∧ target.data=σ.data ∧ target.out=σ.out ∧
      labelAt target (.reg 6)=labelAt σ (.reg 6) ∧ Position J.u target i (ParityPriceDigits.count J.u) k m := by
  have regs : Small b 12 := s.space.down (by decide)
  let fuel:=ParityPriceDigits.count J.u-j
  have eq : fuel=ParityPriceDigits.count J.u-j := rfl
  clear_value fuel
  induction fuel generalizing σ file j with
  | zero => omega
  | succ n ih =>
    have big := addr.all j (by omega)
    have a := big.down (show PortController.loc J.u i (2*j)≤PortController.loc J.u i (2*j+1)+2 by unfold PortController.loc;omega)
    have b₀ := big.down (show PortController.loc J.u i (2*j+1)≤PortController.loc J.u i (2*j+1)+2 by omega)
    have left := (sample_eq (C:=C) pos.left a).trans (data i hi _ (by omega))
    have right := (sample_eq (C:=C) pos.right b₀).trans (data i hi _ (by omega))
    obtain ⟨u,_,cell,lc,s',cur',dg,ax⟩ := scanCell (C:=C) (I:=I) prog.cell (space.down (by omega))
      s price cur hi hj pos left right
    obtain ⟨safe,next⟩ := move_position pos addr hj regs
    obtain ⟨mv,op,lm⟩ := WordBootCursor.advance (C:=C) (I:=I) (σ:=σ) (H:=u) prog.move
      (space.down (by omega)) safe
    rw [pos.column,pos.endCol] at op
    have six : labelAt (bumpAll σ) (.reg 6)=labelAt σ (.reg 6) :=
      WordBootCursor.otherReg _ regs (by decide) (by decide) (by decide) (by decide)
    by_cases fin : ParityPriceDigits.count J.u≤j+1
    · have z : j+1=ParityPriceDigits.count J.u := by omega
      rw [ite_eq_left fin] at op
      rw [z] at next cur'
      exact ⟨_,_,_,cell.append op,by omega,s',cur'.next,dg,ax,rfl,rfl,six,next⟩
    rw [ite_eq_right fin] at op
    obtain ⟨_,_,_,tail,l,t,w,da,xa,r,o,map,v⟩ :=
      ih s' (Weights_preserve price dg) cur' (by omega) next data (by omega)
    exact ⟨_,_,_,cell.append (op.append tail),by omega,t,w,da.trans dg,xa.trans ax,r,o,map.trans six,v⟩

def per (u : Input F P) := 77*lim u+7*u.m+6
def cost (u : Input F P) := 5+41*lim u+u.m*per u

theorem scanRows (prog : Program code p done) (space : Small b (p+33))
    (s : Start J file.env) (price : Weights J file.main) (cur : current J file.main i 0)
    (hi : i<J.u.m) (pos : Position J.u σ i 0 k m) (size : labelAt σ (.reg 6)=J.u.m)
    (room : Small b ((J.u.m+1)*span J.u+2)) (data : Matrix C J.u σ) :
    ∃ target out fee,Run C I code (atPC σ file (p+1)) (.step (atPC target out done)) fee ∧
      fee≤(J.u.m-i)*per J.u ∧ Start J out.env ∧ current J out.main J.u.m 0 ∧
      out.main .digit=file.main .digit ∧ out.aux=file.aux ∧ target.data=σ.data ∧ target.out=σ.out := by
  obtain ⟨add,last,rank⟩ := WordBootProgram.word_addr J.even room
  let fuel:=J.u.m-i
  have eq : fuel=J.u.m-i := rfl
  clear_value fuel
  induction fuel generalizing σ file i with
  | zero => omega
  | succ n ih =>
    obtain ⟨target,out,_,row,l,start,cur',dg,ax,d,o,six,now⟩ := scanRow (C:=C) (I:=I) prog space
      s price cur hi (Nat.zero_lt_of_lt J.offer.line) pos (add i hi) data
    obtain ⟨z,_,tail,q,atZ,u,d',o'⟩ :=
      footer (C:=C) (I:=I) (H:=out) prog.tail (space.down (by omega)) (s.space.down (by decide))
        now hi (six.trans size) J.even rank (last _ (by omega : i+1≤J.u.m)).1 (last _ (by omega : i+1≤J.u.m)).2
    have df := d'.trans d
    have ofr := o'.trans o
    unfold per
    unfold lim at *
    by_cases fin : J.u.m≤i+1
    · rw [ite_eq_left fin] at tail
      rw [show i+1=J.u.m by omega] at cur'
      rw [show J.u.m-i=1 by omega,Nat.one_mul]
      exact ⟨_,_,_,row.append tail,by omega,start,cur',dg,ax,df,ofr⟩
    rw [ite_eq_right fin] at tail
    obtain ⟨_,_,_,chain,f,a,w,di,au,e,r⟩ := ih start (Weights_preserve price dg) cur' (by omega)
      atZ u (by unfold Matrix;rw [df];exact data) (by omega)
    rw [show J.u.m-i=(J.u.m-(i+1))+1 by omega,Nat.add_mul,Nat.one_mul]
    unfold per lim at f
    exact ⟨_,_,_,row.append (tail.append chain),by omega,a,w,di.trans dg,au.trans ax,e.trans df,r.trans ofr⟩

theorem run (prog : Program code p done) (space : Small b (p+33))
    (s : Start J file.env) (price : Weights J file.main)
    (pos : Position J.u σ 0 0 k m) (size : labelAt σ (.reg 6)=J.u.m)
    (room : Small b ((J.u.m+1)*span J.u+2)) (data : Matrix C J.u σ) :
    ∃ target out fee,Run C I code (atPC σ file p) (.step (atPC target out done)) fee ∧
      fee≤cost J.u ∧ Start J out.env ∧ current J out.main J.u.m 0 ∧
      out.main .digit=file.main .digit ∧ out.aux=file.aux ∧ target.data=σ.data ∧ target.out=σ.out := by
  obtain ⟨h,l,ev,le,d,pre⟩ := initScan s file.main
  have sm := space.down (show p≤p+33 by omega)
  have cl : Tick C I code (atPC σ file p) (.step (atPC σ {file with main:=h} (p+1))) (l+1) := by
    unfold Tick Native.fetch atPC
    change Do C I (go σ p) file (code.getD (idx b p).val _) _ _
    rw [idx_eq sm,prog.clear]
    have t := Do.execute (C:=C) (I:=I) (σ:=go σ p) (H:=file) (lane:=false) ev
    unfold onward Ordinary.next go at t
    rw [idx_eq sm] at t
    exact t
  obtain ⟨_,_,_,scan,fee,v,c,dg,a,da,o⟩ := scanRows (file:={file with main:=h})
    (C:=C) (I:=I) prog space s (Weights_preserve price d) pre J.legal.1 pos size room data
  rw [Nat.sub_zero] at fee
  exact ⟨_,_,_,.more cl scan,by unfold cost;omega,v,c,dg.trans d,a,da,o⟩

#print axioms run
end Gate
end Seed
end WordRAM.Native.Low32
