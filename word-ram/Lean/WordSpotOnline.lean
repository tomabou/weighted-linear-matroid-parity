import WordSpotBuild
namespace WordRAM.Native.Spot
open Mixed Ordinary ParityCode ParityPrice Lean.Grind Probe Dense Threaded WordPairMachine
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m t n pc done hit addr base x y l r : Nat}
  {H : File b} {σ τ : State b f} {v : Nat → ParityPrice.Lex P}
  {R w u : Nat} {M : Nat → Int} {V : Store}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}


open WordFredman
open ParityGuard ForestLine.Executable PortChart.Exit.RoundState.Rotor
open Exact (look solves Solves scale opposite)
variable {a : Sheet F P} {inp : Input F P} {T : TensorBlocks.Table} {h : Enabled T sc inp a}
  {j d s t K : Nat} {role : Role} {xs : List Cell} {name : Cell → Nat}
  {dec : Coord → Option Nat}


open Alarm (legs Ground quotePair Label)
open Virtual (vector prices)
open Virtual.Feed (Quoted Map firstKey highKey rows plus)
open WordClockMin (hgt o pair both score task)
open WordAudit.Clock.Cuts (launch)
open Alarm (raw admitted)
variable {A:Virtual.Feed.Map} {L U:Nat→Nat} {lane:Bool} {p N i:Nat}


open WordAudit.Clock (united Broadcast)
open WordAudit.Clock.Agenda (population pointer aliasOf)
open Alarm (bankKey)
open Consult Consult.Track.Live
open Consult.Alias (AliasHeader)
open RollCode (Tape)
variable {D l:Nat} {X:Tape F} {sender js:List Nat} {owner:Cell→Nat}



open FieldCPU StencilCode WordAudit.Clock.Agenda
open RollCode (pack)
variable {Y Z:Tape F} {control:Ctrl F P} {S:FiveStore.Store F} {stage top:Nat}


open StencilRelink (Buffer)
open PortBill (physical)
open FiveBound (width)
open Track
variable {front back:List Code} {ret:Nat} {weights:Ix b→Word b} {tab:TensorBlocks.Table}
  {k gatePc emptyPc exit:Nat} {recipe:RollKernel.Recipe .rect (2*k) (4*k+1)}
  {stock:File b}

theorem lowered (C:Codec F f) (pre:Start prog inp (pack control X pc) n)
    (small:Small b n) (next:Nat):
    Display C control X (lower b C (pack control X next)) n:=by
  have eq (i) (si:Small b i):index (lower b C (pack control X next)) i=X.ix i:=by
    change (idx b (X.ix (idx b i).val)).val=X.ix i
    rw [idx_eq si]
    exact idx_eq (small.down (pre.moves.2 i))
  refine ⟨fun i si _=>eq i si,rfl,rfl,?_⟩
  intro i _
  change (idx b (X.ix (idx b i).val)).val≤n
  rw [idx_eq (small.down (show X.ix (idx b i).val≤n from pre.moves.2 _))]
  exact pre.moves.2 _

def fee (recipe:RollKernel.Recipe .rect (2*k) (4*k+1)) (inp:Input F P)
    (a:Sheet F P) (lane:Bool) (d R w:Nat):=
  19+Build.fee d (population a).length+
    ((a.line.desk.domain (kind lane)).length*Live.rate recipe inp d (Spot.charge R w)+8)

theorem online (en:Enabled T sc inp a) (lane:Bool)
    (weights:Ix b→Word b)
    (code:prog=FieldCPU.link front (loadCode lane) gatePc back)
    (L₁:Live.Sequence recipe b (gatePc+5) pc hit emptyPc ret exit prog)
    (beginLoop:Lines b gatePc save prog)
    (site:Spot.Placed b pc (emptyPc+5) hit prog)
    (size:(population a).length<2^d)
    (model:WordField.Model a.line A.name top S) (fit:top≤physical inp.n)
    (q:Quoted sc inp a A stock dec m R w K p (physical inp.n) V M L U)
    (bank:Live.Panel H V M m R w K L U (rows p (physical inp.n)))
    (cab:Cabinet X a b n D (physical inp.n) p A)
    (pre:Start prog inp (pack control X front.length) n)
    (pr:hit+26≤n) (gate:gatePc≤n)
    (room:Small b (n+(18+Build.fee d (population a).length)+
      (a.line.desk.domain (kind lane)).length*bump recipe inp))
    (buf:Buffer recipe.tab S (physical inp.n) (width inp.n) D X)
    (head:StencilPort.header recipe.tab≤D)
    (space:D+120*physical inp.n≤X.ix (StencilPort.header recipe.tab+1)):
    ∃τ J Z t z, Run C (env C inp weights) prog (FieldCPU.state C H (pack control X front.length))
        (.step ⟨τ,J⟩) t ∧ t≤fee recipe inp a lane d R w ∧
      z≤n+(18+Build.fee d (population a).length)+(a.line.desk.domain (kind lane)).length*bump recipe inp ∧
      Live.Panel J V M m R w K L U (rows p (physical inp.n)) ∧
      Buffer recipe.tab S (physical inp.n) (width inp.n) D Z ∧
      (∀i,high D (physical inp.n) i→Z.ix i=X.ix i) ∧
      D+120*physical inp.n≤Z.ix (StencilPort.header recipe.tab+1) ∧
      Start prog inp (pack control Z (hit+26)) z ∧
      Stops C control Z (a.line.desk.probe (kind lane)) z ret exit τ ∧
      J.main .gram=H.main .gram ∧ Roots J a A.name Z z (a.line.desk.probe (kind lane)):=by
  let N:=physical inp.n
  subst prog
  have sn:Small b n:=room.down (by omega)
  obtain ⟨Y,r,post,tr,hi,same⟩:=generate (f:=f) cab lane size sn buf head space
  obtain ⟨j,jle,out,ev⟩:=FieldCPU.run sc C H weights front back gatePc r pre
    (room.down (by omega))
  have ok:Start (FieldCPU.link front (loadCode lane) gatePc back) inp (pack control Y (hit+26)) (n+j):=
    ⟨⟨by change hit+26≤_;omega,out.moves.2⟩,out.prog,out.rows,out.pairs,out.columns⟩
  have sv:=lowered C ok (room.down (by omega)) gatePc
  have pos:(lower b C (pack control Y gatePc)).pc.val=gatePc:=
    idx_eq (sn.down gate)
  have stage:=tr.toCabinet.move (Y:=Y) (Nat.le_add_right n j) (fun _ _=>rfl)
  have allowed:kind lane=.plus ∨ kind lane=.idle:=by cases lane<;>simp [kind]
  have low:28≤recBase D N lane:=by have:=cab.pos;unfold recBase N;split<;>omega
  have endAt:recBase D N lane+3*(a.line.desk.domain (kind lane)).length≤n+j:=by
    have:=cab.hi
    have:=cab.domain (kind lane)
    unfold recBase N;split<;>omega
  have list:=Spot.entries en q stage.panel (sorted a) allowed (List.Subset.refl _) low endAt (tr.entries lane)
  obtain ⟨τ,J,Z,c,z,run,cap,limit,panel,mem,keep,_,last,done⟩:=
    Live.loose en weights L₁ beginLoop site (by rw [sendLen];exact size) tr.loaded
      (stage.panel.headers (sorted a) p (kind lane)) model fit list tr.cur pos
      bank sv ok (room.down (by omega)) post
  refine ⟨τ,J,Z,_,z,ev.append run,by unfold fee;omega,by omega,panel,mem,
    fun i h=>(keep i (Nat.le_of_lt h.1)).trans (same i h),?_,last,done⟩
  have lo:28≤StencilPort.header recipe.tab+1:=by
    unfold StencilPort.header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  rw [keep _ lo];exact hi

#print axioms online
end WordRAM.Native.Spot
