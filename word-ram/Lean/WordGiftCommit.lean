import WordGiftCampus
/-! A rank host action starting only from the current header directory
and scalar request registers. The driver never receives preloaded
masks, rank vectors or an oracle for an inverse. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

namespace Portal
open Joined (Exits exits)
open WordField.Painter (Job Rig Progress)
open WordField.Gate (blockCmd)
open ForestLine.Executable
variable {out : Exits} {exit : Nat} {job : Job}


variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
variable {s z : Frontline F P} {name stage : Nat→Nat}
  {J : WordField.Gate.Spec} {limit target top high i pc' pc'' : Nat}
  {es : List (Op F)} {post : Machine b f→Prop} {reads h : Nat}

open StencilPort (header)
open WordField.Painter (quiet kept)


theorem Track.commit (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (put : Site q (WordField.Painter.cmd job.mode) pc pc')
    (site : Site q (blockCmd a.tab J.rev J.border) pc' pc'')
    (rank : Site q (edit a (J.op s z stage)) pc'' ret)
    (v : s.desk.shelf.Sparse) (model : WordField.Model s name top S)
    (agree : WordField.Agree s z name stage top high) (ok : WordField.Gate.Safe s z J)
    (f : WordField.Painter.Fits z stage (physical u.n) J job limit target)
    (dir : Pane.Directory b n D (physical u.n) X z stage)
    (rig : Rig X a.tab (physical u.n) D limit target stage J)
    (buf : Buffer a.tab S (physical u.n) (width u.n) D X) (small : high≤physical u.n)
    (hd : X.ix 22=name J.row) (hr : X.ix 23=name J.col)
    (pre : Start q u (pack x X pc) n) (p₁ : pc'≤n) (p₂ : pc''≤n)
    (outcome : tick (width u.n) S (J.op s z stage)=some (T,i))
    (dest : ret≤n) (space : Small b (n+maskCharge u.n+prep a u.n+
      quoteEdit a (physical u.n) (width u.n) (J.op s z stage) i)) :
    ∃Z t, Run C (env C u weights) q (state C H (pack x X pc))
        (.step (state C H (pack x Z ret))) t ∧
      t ≤ maskCharge u.n+prep a u.n+quoteEdit a (physical u.n) (width u.n) (J.op s z stage) i ∧
      Buffer a.tab T (physical u.n) (width u.n) D Z ∧ Start q u (pack x Z ret) (n+t) ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀k,D+11*physical u.n≤k→k<X.ix (header a.tab+1)→Z.ix k=X.ix k:=by
  obtain ⟨Y,g,buf',selected,move⟩:=WordField.Painter.prepare (directory dir rig)
    f.toFormula rig buf agree ok small
  obtain ⟨front,back,rfl,rfl⟩:=put
  obtain ⟨l,bound,pre',path⟩:=run sc C H weights front back pc' g pre
    (space.down (by unfold maskCharge;omega))
  have charge : l+1≤maskCharge u.n:=by unfold maskCharge;omega
  have st : Start (link front (WordField.Painter.cmd job.mode) pc' back) u (pack x Y pc') (n+l) :=
    ⟨⟨Nat.le_trans p₁ (Nat.le_add_right _ _),pre'.moves.2⟩,pre'.prog,pre'.rows,pre'.pairs,pre'.columns⟩
  have lo:=rig.low

  obtain ⟨R,r,rt,r₀,p₀,bf,fm,ld⟩:=formRun (a:=a) (u:=u) sc C H weights site
    v model agree ok selected buf' small
    ((move.keep 22 (by decide) (.inl (by omega))).trans hd)
    ((move.keep 23 (by decide) (.inl (by omega))).trans hr)
    st (by omega) (space.down (by omega))
  obtain ⟨Z,w,lt,compiled,bz,fz⟩:=loaded bf ld outcome
  obtain ⟨front',back',eq,pe⟩:=rank
  let prog:=link front' (edit a (J.op s z stage)) ret back'
  have pre₀:Start prog u (pack x R front'.length) (n+l+r):=by
    unfold prog;rw [←eq,←pe];exact p₀
  obtain ⟨e,fee,end_,q'⟩:=run sc C H weights front' back' ret compiled pre₀
    (space.down (by omega))
  rw [←eq,←pe] at q'
  rw [←eq] at end_
  have fr:=fm.trans fz
  have first := rig.lane
  have second:=rig.mid
  have third:=rig.src
  unfold WordField.Painter.base at first
  have hi : 30<header a.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have hd:=buf.live.rptr
  have rt:=buf.ptr
  have preserved : Y.ix (header a.tab+1)=X.ix (header a.tab+1):=
    move.keep _ (by unfold quiet kept;omega) (.inl (by omega))
  refine ⟨Z,_,path.append (r₀.append q'),by omega,bz,
    ⟨⟨by change ret≤_;omega,fun i=>(end_.moves.2 i).trans (by omega)⟩,
      end_.prog.trans (by omega),end_.rows.trans (by omega),end_.pairs.trans (by omega),
      end_.columns.trans (by omega)⟩,preserved ▸ fr.base,?_⟩
  intro j lo₀ hi₀
  rw [fr.free _ (by omega) (by omega),move.keep _ (by unfold quiet kept;omega) (.inr (by omega))]

#print axioms Track.commit
end Portal
end WordRAM.FieldCPU
