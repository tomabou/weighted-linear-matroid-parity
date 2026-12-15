import WordFieldRestartMaps
import WordGaugeDeckCtrl
import WordFieldContactMapSetup

namespace WordRAM.FieldCPU.Restart.Maps
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart (Atom block seq after act setI set_eq set_ne straight)
open PortChart.Replay (hop jumped hopRun)
open PortBill (physical)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live)
open PortChart.Exit.RoundState.Rotor (Cursor)
set_option maxHeartbeats 3400000
set_option maxRecDepth 9200
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def initWords (T:TensorBlocks.Table) : List Atom :=
  [.lit 26 (header T+8),.lit 27 (header T+8),.lit 28 (header T+8)]
def finalWords (T:TensorBlocks.Table) : List Atom :=
  [.mov 24 27,.mov 25 28,.lit 29 0,.mov 30 (header T),.mov 31 20,.mov 32 21]

def words (T:TensorBlocks.Table) :=
  seq (seq (seq (seq (block (initWords T)) (hop 26 (header T) 35))
    (hop 27 (header T) 40)) (hop 28 (header T) 41)) (block (finalWords T))

def rowAt (T:TensorBlocks.Table) (n:Nat) := directory T n+37*physical n
def colAt (T:TensorBlocks.Table) (n:Nat) := directory T n+38*physical n

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {X : Ctrl F P} {S : FiveStore.Store F}

private theorem hopOther (X : Ctrl F P) {q dst m N : Nat} (d : q≠dst) (s : q≠11) :
    (jumped X dst m N).index q=X.index q := by unfold jumped;rw [set_ne _ _ s,set_ne _ _ d]

private theorem hopTarget (X : Ctrl F P) {dst m N : Nat} (d : dst≠11) :
    (jumped X dst m N).index dst=X.index dst+N*m := by
  unfold jumped
  rw [set_ne _ _ d,set_eq]

theorem prepare (live : Live T u S X)
    (rows : X.index 20=(WordRelative.Source.after c).line.desk.shelf.rows.length)
    (size : X.index 21=WordRAM.Native.Low32.Chrono.Tint.Archive.size c)
    (deck : WordRAM.Native.Low32.Chrono.Tint.Alumni.Stowed T X c
      (WordRAM.Native.Low32.Chrono.Tint.Alumni.room T u) (WordRAM.Native.Low32.Chrono.Tint.Alumni.block T u)) :
    let N:=physical u.n
    ∃Y, PortChart.Runs sc u (words T) X Y (125*N+15) ∧ Live T u S Y ∧
      Active Y Y N (rowAt T u.n) (colAt T u.n)
        (WordRAM.Native.Low32.Chrono.Tint.Alumni.room T u) (WordRelative.Source.after c).line.desk.shelf.rows.length
        (WordRAM.Native.Low32.Chrono.Tint.Archive.size c) 0
        (WordRAM.Native.Low32.Chrono.Tint.Alumni.logical c) ∧
      Y.field=X.field ∧ Y.result=X.result ∧ Y.value=X.value ∧
      ∀i,33<i→Y.index i=X.index i := by
  intro N
  let P:=after sc X (initWords T)
  let A:=jumped P 26 35 N
  let B:=jumped A 27 40 N
  let C:=jumped B 28 41 N
  let Y:=after sc C (finalWords T)
  have hd : 36<header T := by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have hl : header T≤directory T u.n := by unfold directory;omega
  have start := straight sc u X (initWords T)
  have pin (i:Nat) (a:i≠26) (b:i≠27) (c:i≠28) : P.index i=X.index i := by
    simp only [P,initWords,after,act,set_ne _ _ a,set_ne _ _ b,set_ne _ _ c]
  have co (i:Nat) (z:i≠11) (a:i≠26) (b:i≠27) (c:i≠28) : C.index i=X.index i :=
    (hopOther B c z).trans ((hopOther A b z).trans ((hopOther P a z).trans (pin _ a b c)))
  have hP : P.index (header T)=N := (pin _ (by omega) (by omega) (by omega)).trans live.live.dim
  have hA : A.index (header T)=N := (hopOther P (by omega) (by omega)).trans hP
  have hB : B.index (header T)=N := (hopOther A (by omega) (by omega)).trans hA
  have hC : C.index (header T)=N := (hopOther B (by omega) (by omega)).trans hB
  have r0 := hopRun sc u P 26 (header T) 35 (by omega) (by decide) (by omega)
  have r1 := hopRun sc u A 27 (header T) 40 (by omega) (by decide) (by omega)
  have r2 := hopRun sc u B 28 (header T) 41 (by omega) (by decide) (by omega)
  rw [hP] at r0
  rw [hA] at r1
  rw [hB] at r2
  have pf : C.index 26=WordRAM.Native.Low32.Chrono.Tint.Alumni.room T u := by
    rw [show C.index 26=B.index 26 from hopOther B (by decide) (by decide),
      show B.index 26=A.index 26 from hopOther A (by decide) (by decide),
      show A.index 26=P.index 26+N*35 from hopTarget P (by decide)]
    have base : P.index 26=header T+8 := by simp [P,initWords,after,act,set_eq,set_ne]
    rw [base]
    unfold WordRAM.Native.Low32.Chrono.Tint.Alumni.room directory N physical
    omega
  have baseR : C.index 27=rowAt T u.n := by
    rw [show C.index 27=B.index 27 from hopOther B (by decide) (by decide),
      show B.index 27=A.index 27+N*40 from hopTarget A (by decide),
      show A.index 27=P.index 27 from hopOther P (by decide) (by decide)]
    have base : P.index 27=header T+8 := by simp [P,initWords,after,act,set_eq,set_ne]
    rw [base]
    unfold rowAt directory N physical
    omega
  have baseC : C.index 28=colAt T u.n := by
    rw [show C.index 28=B.index 28+N*41 from hopTarget B (by decide),
      show B.index 28=A.index 28 from hopOther A (by decide) (by decide),
      show A.index 28=P.index 28 from hopOther P (by decide) (by decide)]
    have base : P.index 28=header T+8 := by simp [P,initWords,after,act,set_eq,set_ne]
    rw [base]
    unfold colAt directory N physical
    omega
  have fixed (i:Nat) (g:i<24∨33<i) (z:i≠11) : Y.index i=X.index i := by
    have e : Y.index i=C.index i := by
      simp [Y,finalWords,after,act,set_ne,
        show i≠24 by omega,show i≠25 by omega,show i≠29 by omega,
        show i≠30 by omega,show i≠31 by omega,show i≠32 by omega]
    rw [e,co _ z (by omega) (by omega) (by omega)]
  have fp : Y.field=X.field := rfl
  have live' : Live T u S Y := by
    apply Arena.preserve (Y:=PortChart.tape Y) live _ fp
    intro i h
    change i<7 ∨ i=9 ∨ (header T≤i ∧ i<directory T u.n+N*9) ∨ X.index (header T+1)≤i at h
    have s:36<X.index (header T+1):=
      Nat.lt_of_lt_of_le (by omega) live.directory.eligible.2.1
    exact fixed _ (by omega) (by omega)
  have x26:Y.index 26=WordRAM.Native.Low32.Chrono.Tint.Alumni.room T u+4*0 := by
    simpa [Y,finalWords,after,act,set_ne] using pf
  have x27:Y.index 27=rowAt T u.n := by simpa [Y,finalWords,after,act,set_ne] using baseR
  have x28:Y.index 28=colAt T u.n := by simpa [Y,finalWords,after,act,set_ne] using baseC
  have x24:Y.index 24=rowAt T u.n := by simp [Y,finalWords,after,act,set_ne,set_eq,baseR]
  have x25:Y.index 25=colAt T u.n := by simp [Y,finalWords,after,act,set_ne,set_eq,baseC]
  have x29:Y.index 29=0 := by simp [Y,finalWords,after,act,set_ne,set_eq]
  have x30:Y.index 30=N := by simp [Y,finalWords,after,act,set_ne,set_eq,show header T≠24 by omega,
    show header T≠25 by omega,show header T≠29 by omega,hC]
  have x31:Y.index 31=(WordRelative.Source.after c).line.desk.shelf.rows.length := by
    simp [Y,finalWords,after,act,set_ne,set_eq,co 20 (by decide) (by decide) (by decide) (by decide),rows]
  have x32:Y.index 32=WordRAM.Native.Low32.Chrono.Tint.Archive.size c := by
    simp [Y,finalWords,after,act,set_ne,set_eq,co 21 (by decide) (by decide) (by decide) (by decide),size]
  have data:∀j<WordRAM.Native.Low32.Chrono.Tint.Archive.size c,
      Y.index (WordRAM.Native.Low32.Chrono.Tint.Alumni.room T u+4*j)=
        WordRAM.Native.Low32.Chrono.Tint.Alumni.logical c j:=by
    intro j hj
    have base:=deck.low
    have low : 33<WordRAM.Native.Low32.Chrono.Tint.Alumni.room T u+4*j := by omega
    rw [fixed _ (.inr low) (by omega)]
    exact (deck.words j hj).1
  have run : PortChart.Runs sc u (words T) X Y
      ((((initWords T).length+(N*(35+3)+2))+(N*(40+3)+2))+(N*(41+3)+2)+(finalWords T).length) :=
    (((start.seq r0).seq r1).seq r2).seq (straight sc u C (finalWords T))
  have billed : PortChart.Runs sc u (words T) X Y (125*N+15) :=
    run.mono (by simp [initWords,finalWords];omega)
  have st : Active Y Y N (rowAt T u.n) (colAt T u.n)
      (WordRAM.Native.Low32.Chrono.Tint.Alumni.room T u) (WordRelative.Source.after c).line.desk.shelf.rows.length
      (WordRAM.Native.Low32.Chrono.Tint.Archive.size c) 0
      (WordRAM.Native.Low32.Chrono.Tint.Alumni.logical c) :=
    ⟨x24,x25,x26,x27.trans (Nat.add_zero _).symm,x28.trans (Nat.add_zero _).symm,
      x29,x30,x31,x32,data,fun _ h=>(Nat.not_lt_zero _ h).elim,fun _ h=>(Nat.not_lt_zero _ h).elim,
      fun _ _ _ _=>rfl,rfl,rfl,rfl⟩
  exact ⟨Y,billed,live',st,fp,rfl,rfl,fun i h=>fixed _ (.inr h) (by omega)⟩

#print axioms prepare
end WordRAM.FieldCPU.Restart.Maps
