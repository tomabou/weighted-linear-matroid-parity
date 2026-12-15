import WordGiftWatermark
import WordGaugeBitmapRise

namespace WordRAM.FieldCPU.Cold
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.RoundState.Rotor
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
open PortBill (physical)
open PortController (grand)
open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv)
open WordRAM.Native.Consult.Track.Flow.Fuse.Counter (Numbers Frame first install)
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

def whole : Expr := .mul (lit 2) (.reg .seen)
def basisE : Expr := .quot
  (.add whole (.mul (.reg .scale) (.quot (.reg .terms) (.mul (lit 8) (lit 8)))))
  (lit 3)
def colsE : Expr := .add whole (.mul (.reg .scale) (.reg .ti))

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {s : PortChart.Exit.RoundState.Rotor.Sheet F P}
  {b f pc : Nat} {T : TensorBlocks.Table} {H : File b} {C : Codec F f} {I : InputROM b f}
  {σ : State b f} {ρ : Env b} {h : Mem b}

theorem wholeAt (cfg : Const ρ) (gg : atReg ρ .seen (grand u))
    (cap : Small b (physical u.n)) (legal : u.Legal) :
    Eval h ρ whole (2*grand u:Nat) 7 := by
  have x:2*grand u≤physical u.n:=by
    have hb:=legal.2.1
    unfold grand ParityPriceDigits.count physical Input.n at *
    omega
  unfold whole
  rw [Int.natCast_mul]
  exact .mul (cfg.literal 2 (by decide)) (var_read gg) (by change Fits b (↑(2*grand u:Nat));exact nat_fits (cap.down x))

theorem basisAt (cfg : Const ρ) (gg : atReg ρ .seen (grand u))
    (dim : atReg ρ .terms (physical u.n)) (legal : u.Legal) (even : u.m%2=0) :
    Eval h ρ basisE u.m 55 := by
  have cap:=dim.small
  have nn : Small b u.n:=cap.down (by unfold physical;omega)
  have m : Small b u.m:=nn.down legal.2.1
  have sixty : Eval h ρ (.mul (lit 8) (lit 8)) 64 35 :=
    .mul (cfg.literal 8 (by decide)) (cfg.literal 8 (by decide)) (cfg.fits (by decide))
  have n : Eval h ρ (.quot (.reg .terms) (.mul (lit 8) (lit 8))) u.n 37 :=
    .quot (var_read dim) sixty (by decide) (by unfold physical;omega) (nat_fits nn)
  have neg : Fits b ((-1:Int)*u.n) := by unfold Fits Small at *;omega
  have eq : ((2*grand u:Nat):Int)+(-1:Int)*u.n=3*u.m := by
    unfold grand ParityPriceDigits.count Input.n
    unfold ParityCode.Input.n at nn
    omega
  have bnd : 3*u.m≤physical u.n := by have t:=legal.2.1;unfold physical;omega
  have fit : Fits b (((2*grand u:Nat):Int)+(-1:Int)*u.n) := by
    rw [eq]
    change Fits b (↑(3*u.m:Nat))
    exact nat_fits (cap.down bnd)
  exact .quot (.add (wholeAt cfg gg cap legal) (.mul (var_read cfg.neg) n neg) fit)
    (cfg.literal 3 (by decide)) (by decide) eq (nat_fits m)

theorem colsAt (cfg : Const ρ) (gg : atReg ρ .seen (grand u))
    (ti : atReg ρ .ti u.m) (cap : Small b (physical u.n))
    (legal : u.Legal) (ready : Ready sc u s) (book : s.book.cs=[]) :
    Eval h ρ colsE s.line.desk.shelf.N.length 11 := by
  have m:=ti.small
  have rwB : s.line.desk.shelf.B.length=u.m:=by
    simpa [Input.rows] using ready.state.mounted.st.armed.ready.table.real.1
  have j:=RoundState.countAxes ready.state.mounted.st ready.state.even
  have d:=WordRAM.Native.Consult.Track.Flow.Fuse.Counter.full ready
  rw [book,List.length_nil,Nat.add_zero] at j
  change (WordOrbit.Address.axes s).length=2*grand u at j
  rw [book,List.length_nil,Nat.add_zero,rwB] at d
  have eq : ((2*grand u:Nat):Int)+(-1:Int)*u.m=s.line.desk.shelf.N.length:=by omega
  have nn : s.line.desk.shelf.N.length≤physical u.n := by
    have h:=legal.2.1
    unfold grand ParityPriceDigits.count physical Input.n at *
    omega
  have neg : Fits b ((-1:Int)*u.m) := by unfold Fits Small at *;omega
  rw [←eq]
  exact .add (wholeAt cfg gg cap legal) (.mul (var_read cfg.neg) (var_read ti) neg)
    (by rw [eq];exact nat_fits (cap.down nn))

def seedNumbers (T : TensorBlocks.Table) : List Code :=
  [.capture .seen (.reg 16),.capture .terms (.reg (StencilPort.header T)),
   .compute false .ti basisE,.compute false .tj colsE,.lit .inner 0,.execute false first]

theorem seedNumbersAt (front back : List Code) (legal : u.Legal) (even : u.m%2=0)
    (ready : Ready sc u s) (book : s.book.cs=[])
    (cfg : Const H.env)
    (hasG : labelAt σ (.reg 16)=grand u)
    (hasN : labelAt σ (.reg (StencilPort.header T))=physical u.n)
    (room : Small b (front.length+5)) :
    ∃ G,Run C I (front++seedNumbers T++back) (atPC σ H front.length)
      (.step (atPC σ G (front.length+6))) 221 ∧
      Numbers G.main s (WordOrbit.Address.axes s).length ∧ Frame H.main G.main ∧
      G.aux=H.aux ∧ atReg G.env .terms (physical u.n) ∧
      atReg G.env .ti u.m ∧ atReg G.env .tj s.line.desk.shelf.N.length ∧ atReg G.env .inner 0 ∧
      (∀ (r : Reg), r ≠ .seen → r ≠ .terms → r ≠ .ti → r ≠ .tj → r ≠ .inner → G.env r=H.env r) := by
  have cg : Small b (grand u) := hasG ▸ (σ.ix (socket σ (.reg 16))).isLt
  have cn : Small b (physical u.n) := hasN ▸ (σ.ix (socket σ (.reg (StencilPort.header T)))).isLt
  let B:=save H .seen (grand u)
  let D:=save B .terms (physical u.n)
  let E:=save D .ti u.m
  let F₁:=save E .tj s.line.desk.shelf.N.length
  let Z:=save F₁ .inner 0
  have loc (i:Nat) (hi:i<6) := WordBootCell.embedded front (seedNumbers T) back i hi
  have pc₁ (i:Nat) (hi:i<6):Small b (front.length+i) := room.down (by omega)
  have e₀:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=.reg 16) (dst:=.seen)
    (pc₁ 0 (by decide)) (loc 0 (by decide))
  rw [hasG] at e₀
  have e₁:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (a:=.reg (StencilPort.header T)) (dst:=.terms)
    (pc₁ 1 (by decide)) (loc 1 (by decide))
  rw [hasN] at e₁
  have cD : Const D.env := ⟨cfg.one,cfg.neg,cfg.space⟩
  have d : atReg D.env .terms (physical u.n) := ownEnv B .terms (nat_fits cn)
  have g : atReg D.env .seen (grand u) := ownEnv H .seen (nat_fits cg)
  have a := basisAt (h:=D.main) cD g d legal even
  have e₂:=DonorScan.Deck.compute (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.ti)
    (pc₁ 2 (by decide)) (loc 2 (by decide)) a a.fits
  have ti : atReg E.env .ti u.m := ownEnv D .ti a.fits
  have cE : Const E.env := ⟨cfg.one,cfg.neg,cfg.space⟩
  have q := colsAt (h:=E.main) cE g ti cn legal ready book
  have e₃:=DonorScan.Deck.compute (C:=C) (I:=I) (σ:=σ) (H:=E) (dst:=.tj)
    (pc₁ 3 (by decide)) (loc 3 (by decide)) q q.fits
  have tj : atReg F₁.env .tj s.line.desk.shelf.N.length := ownEnv E .tj q.fits
  have e₄:=WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=F₁) (dst:=.inner)
    (pc₁ 4 (by decide)) (loc 4 (by decide)) fits_zero
  have rwB : s.line.desk.shelf.B.length=u.m:=by
    simpa [Input.rows] using ready.state.mounted.st.armed.ready.table.real.1
  have rows : atReg Z.env .ti s.line.desk.shelf.B.length := by rw [rwB];exact ti
  have inn : atReg Z.env .inner s.book.cs.length := by rw [book,List.length_nil];exact ownEnv F₁ .inner fits_zero
  have Zc : Const Z.env := ⟨cfg.one,cfg.neg,cfg.space⟩
  have size : Small b (WordOrbit.Address.axes s).length:=cn.down (by
    have j:=RoundState.countAxes ready.state.mounted.st ready.state.even
    rw [book,List.length_nil,Nat.add_zero] at j
    rw [j]
    have t:=legal.2.1
    unfold grand ParityPriceDigits.count Input.n physical at *
    omega)
  obtain ⟨last,num,frame⟩:=WordRAM.Native.Consult.Track.Flow.Fuse.Counter.install (C:=C) (I:=I) (σ:=σ) (H:=Z)
    ready Zc size rows tj inn room (loc 5 (by decide))
  have e₅ := (Run.one e₄).append last
  have e := (Run.one e₀).append ((Run.one e₁).append ((Run.one e₂).append ((Run.one e₃).append e₅)))
  let G:File b:={Z with main:=WordRAM.Native.Consult.Track.Flow.Fuse.Counter.startAt Z.main s}
  refine ⟨G,?_,num,frame,rfl,d,ti,tj,ownEnv F₁ .inner fits_zero,?_⟩
  · simpa only [Nat.add_assoc,Nat.add_zero,show (5:Nat)+1=6 from rfl] using e
  intro r a b c e f
  simp [G,Z,F₁,E,D,B,save,bind,a,b,c,e,f]

def restoreGrand : List Code := [.capture .inner (.reg 16),.capture .terms (.reg 16)]

theorem restoreGrandAt (front back : List Code) (hasG : labelAt σ (.reg 16)=grand u)
    (room : Small b (front.length+1)) :
    ∃G,Run C I (front++restoreGrand++back) (atPC σ H front.length)
      (.step (atPC σ G (front.length+2))) 6 ∧
      atReg G.env .inner (grand u) ∧ atReg G.env .terms (grand u) ∧
      G.main=H.main ∧ G.aux=H.aux ∧ (∀ (r : Reg), r ≠ .inner → r ≠ .terms → G.env r=H.env r) := by
  have fit : Fits b (grand u:Nat) := nat_fits (hasG ▸ (σ.ix (socket σ (.reg 16))).isLt)
  let Z:=save H .inner (grand u)
  let G:=save Z .terms (grand u)
  have a:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.inner) (a:=.reg 16)
    (room.down (show front.length+0≤front.length+1 by omega))
    (WordBootCell.embedded front restoreGrand back 0 (show 0<2 by decide))
  have d:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (dst:=.terms) (a:=.reg 16) room
    (WordBootCell.embedded front restoreGrand back 1 (show 1<2 by decide))
  rw [hasG] at a d
  refine ⟨G,?_,ownEnv H .inner fit,ownEnv Z .terms fit,rfl,rfl,?_⟩
  · simpa only [Nat.add_assoc,Nat.add_zero,show (1:Nat)+1=2 from rfl] using (Run.one a).append (.one d)
  intro r a b
  simp [G,Z,save,bind,a,b]

#print axioms restoreGrandAt
#print axioms seedNumbersAt
#print axioms basisAt
#print axioms colsAt
end WordRAM.FieldCPU.Cold
