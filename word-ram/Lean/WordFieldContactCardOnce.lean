import WordFieldContactCardHead
import WordFieldContactCardIssue
import WordFieldContactBare
import WordGaugeDeckCtrl

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.FieldCPU.DonorScan.Deck (read)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (Source Stable loader loaderLength)
open WordBootGate (save)
open PortBill (physical)
open ParityPeelPass (Gate)
set_option maxHeartbeats 400000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

def fieldsFront (front : List Code) := front++issueFields front.length
def headPC (front : List Code) := (fieldsFront front).length+materialize.size+1
def afterCard (front : List Code) := ChartNative.code materialize (fieldsFront front) (headPC front) []
def cardImage (front back : List Code) (e : Expr) :=
  afterCard front++loader e (headPC front)++back

theorem fieldsLen (front : List Code) : (fieldsFront front).length=front.length+18 := by
  rw [fieldsFront,List.length_append]
  rfl
theorem headLen (front : List Code) : (afterCard front).length=headPC front := by
  simp [afterCard,ChartNative.code,ChartNative.body,PortChart.Cmd.length,headPC,Nat.add_assoc]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {X : Ctrl F P} {b f n J M E A p base : Nat}
  {H : File b} {C : Codec F f} {g : Gate Nat}

theorem once (sc : Scalars P) (weights : Ix b→Word b) (front back : List Code) (e : Expr) (limit : Nat)
    (start : Start (cardImage front back e) u (jump X front.length) n)
    (roomPC : headPC front+14≤n) (film : Small b (n+2153+26*physical u.n))
    (small : Small b 66) (dim : Small b (physical u.n)) (low : 37≤J)
    (dst : X.index 24=J) (ptr : X.index 30=p) (scratch : X.index 35=M)
    (addr : X.index 27=base) (blank : X.index 29=0) (width : X.index 36=physical u.n)
    (range : g.row<physical u.n ∧ g.col<physical u.n)
    (mask : Source (save H .hit 0) e (physical u.n) limit (fun i=>(PortTwin.inside g i).toNat))
    (neg : atReg H.env .scale (-1)) (clear : H.env .hit=word b 0)
    (tip : ∃n,Eval H.main H.env tipE (PortTwin.tip g) n ∧ n≤800)
    (bud : ∃n,Eval H.main H.env budE (PortTwin.bud g) n ∧ n≤800)
    (mode : ∃n,Eval H.main H.env modeE (!g.tipRow).toNat n ∧ n≤500)
    (above : M+physical u.n≤J) (before : J+7≤E) (endpoints : E<p ∧ p+physical u.n≤A)
    (size : Small b (p+physical u.n)) :
    ∃Y B q,Run C ⟨image b C u,weights⟩ (cardImage front back e)
        (state C H (jump X front.length)) (.step (state C B (jump Y (headPC front+14)))) q ∧
      q≤2158+(43+limit)*physical u.n ∧ Start (cardImage front back e) u (jump Y (headPC front+14)) (n+q) ∧
      Y.index 24=J+7 ∧ Y.index 30=p+physical u.n ∧ Y.index (J+3)=p ∧
      PortTwin.Seed.Bare (physical u.n) M A E Y g J ∧
      PortGauge.Polish.Card (physical u.n) M A Y g J ∧
      (∀i,(i<30∨34<i)→i≠24→(i<J∨J+7≤i)→(i<p∨p+physical u.n≤i)→Y.index i=X.index i) ∧
      Y.field=X.field ∧ Y.value=X.value ∧ Y.result=X.result ∧ Stable H B := by
  let N:=physical u.n
  let prog:=cardImage front back e
  have fit : Small b n := film.down (by omega)
  have h₀ : front.length+18≤n := by unfold headPC at roomPC;rw [fieldsLen] at roomPC;omega
  have split : prog=front++issueFields front.length++
      (ChartNative.body materialize (fieldsFront front).length++ .ordinary (.jump (headPC front))::(loader e (headPC front)++back)) := by
    simp only [prog,cardImage,afterCard,ChartNative.code,fieldsFront,List.append_assoc,List.cons_append,List.nil_append]
  have site : DonorScan.Deck.Site prog b front.length (issueFields front.length) := by
    refine ⟨fit.down (show front.length+(issueFields front.length).length≤n from h₀),?_⟩
    rw [split]
    exact WordBootCell.embedded front _ _
  obtain ⟨τ,i,ev,iFee,t32,b33,m34,ix,fd,out⟩:=
    emitFields (C:=C) (I:=⟨image b C u,weights⟩) (σ:=lower b C X) site small dim range.1 range.2 neg clear tip bud mode
  have delta : Alumni.Changes (lower b C X) τ p N :=
    ⟨fun i si hlo _=>ix _ si (by omega) (by omega) (by omega),fd,out⟩
  obtain ⟨issued,atIssue⟩:=Alumni.reloadRun start h₀ ev delta
  let Z:=Alumni.reload X τ
  have same (i : Nat) (a : i≠32) (b₀ : i≠33) (c : i≠34) : Z.index i=X.index i := by
    by_cases si:Small b i
    · rw [Alumni.reload_eq _ _ si,ix _ si a b₀ c]
      exact DonorScan.stateIndex C si (fit.down (start.moves.2 i))
    exact ite_eq_right si
  obtain ⟨T,put,at24,atJ,b1,b2,b3,b6,preserved,matrix,value,res⟩:=
    materializeRun (sc:=sc) (u:=u) (X:=Z) low ((same 24 (by decide) (by decide) (by decide)).trans dst)
      ((Alumni.reload_eq _ _ (small.down (by decide))).trans t32)
      ((Alumni.reload_eq _ _ (small.down (by decide))).trans b33)
      ((Alumni.reload_eq _ _ (small.down (by decide))).trans m34)
      ((same 30 (by decide) (by decide) (by decide)).trans ptr)
      ((same 35 (by decide) (by decide) (by decide)).trans scratch)
  have shape : prog=ChartNative.code materialize (fieldsFront front) (headPC front) (loader e (headPC front)++back) := by
    simp only [prog,cardImage,afterCard,ChartNative.code,List.append_assoc,List.cons_append,List.nil_append]
  rw [←fieldsLen] at issued atIssue
  change Start prog u (jump Z (fieldsFront front).length) (n+i) at atIssue
  rw [shape] at atIssue
  have space : Small b (n+i+12) := film.down (by omega)
  obtain ⟨j,jFee,fin,typed⟩:=ChartNative.run C H weights (fieldsFront front)
    (loader e (headPC front)++back) (headPC front) materialize clean put atIssue space
  rw [←shape] at typed fin
  have fin' : Start prog u (jump T (headPC front)) (n+i+j+1) := by
    refine ⟨⟨?_,fun a=>Nat.le_trans (fin.moves.2 a) (by omega)⟩,
      Nat.le_trans fin.prog (by omega),Nat.le_trans fin.rows (by omega),
      Nat.le_trans fin.pairs (by omega),Nat.le_trans fin.columns (by omega)⟩
    change headPC front≤n+i+j+1
    omega
  have close : Small b (n+i+j+1) := film.down (by omega)
  have get (k : Nat) (sm : k≤66) : read (lower b C T) k=T.index k :=
    DonorScan.stateIndex C (small.down sm) (close.down (fin'.moves.2 k))
  have smallReg (k : Nat) (sm : k<37) (not24 : k≠24) (a : k≠32) (b₁ : k≠33) (c : k≠34) :
      read (lower b C T) k=X.index k := by
    exact (get _ (by omega)).trans ((preserved _ not24 (.inl (by omega))).trans (same _ a b₁ c))
  have maskLoc : DonorScan.Deck.Site prog b (headPC front) (loader e (headPC front)) := by
    refine ⟨fit.down (by rw [loaderLength];exact roomPC),?_⟩
    unfold prog cardImage
    rw [←headLen]
    exact WordBootCell.embedded _ _ _
  obtain ⟨Y,B,r,paint,bill,done,values,unchanged,at30,resF,resV,resR,st⟩:=
    maskNative (C:=C) ⟨image b C u,weights⟩ e limit maskLoc mask
      ((smallReg 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans addr)
      ((smallReg 29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans blank)
      ((smallReg 30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ptr)
      ((smallReg 36 (by decide) (by decide) (by decide) (by decide) (by decide)).trans width)
      (by omega) size fin' (by omega) close
  have keep (i : Nat) (s : i≤6) : Y.index (J+i)=T.index (J+i) :=
    unchanged _ (.inr (by omega)) (.inl (by omega))
  have bare := buildBare (Y:=Y) above before endpoints ((keep 0 (by decide)).trans atJ)
    ((keep 1 (by decide)).trans b1) ((keep 2 (by decide)).trans b2) ((keep 3 (by decide)).trans b3)
    values ⟨range.2,range.1⟩
  have finalPtr : Y.index (J+3)=p := (keep 3 (by decide)).trans b3
  refine ⟨Y,B,i+(j+1+r),issued.append (typed.append paint),by simp only [Nat.add_mul] at bill ⊢;omega,?_,
    (unchanged 24 (.inl (by decide)) (.inl (by omega))).trans at24,at30,finalPtr,bare,
    fromBareOld bare ((keep 6 (by decide)).trans b6),?_,resF.trans matrix,resV.trans value,resR.trans res,st⟩
  · simpa only [Nat.add_assoc] using done
  intro i big n24 off no
  exact (unchanged _ (by omega) no).trans
    ((preserved _ n24 off).trans (same _ (by omega) (by omega) (by omega)))

#print axioms once
end WordRAM.FieldCPU.ContactSeed.CardWords
