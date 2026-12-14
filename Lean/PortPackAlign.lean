import PortPackHeader
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


structure Strip (x y : Ctrl F P) (N U T X : Nat) (a : Alias) (rs cs : List Nat) : Prop
    extends Joint x y N U T X a rs cs where
  pointers : Reroll.Maps y N (address N a rs) (address N a cs)

theorem Joint.enter (h : Joint x y N U T X a rs cs) (q₀ : Same y z) (lo : 49≤U)
    (band : U+2*N≤T) (gap : T+2*N≤X) :
    Joint x z N U T X a rs cs := by
  refine ⟨⟨q₀.field.trans h.field,q₀.val.trans h.value,q₀.res.trans h.result⟩,
    ⟨fun i hi=>(q₀.same _ (by omega)).trans (h.first _ hi),
     fun i hi=>(q₀.same _ (by omega)).trans (h.last _ hi),
     fun i hi=>(q₀.same _ (by omega)).trans (h.direct _ hi),
     fun i hi=>(q₀.same _ (by omega)).trans (h.back _ hi)⟩,
    rawMove h.raw (fun _ m _=>q₀.same _ (by omega)),?_⟩
  exact fun _ e d g f=>(q₀.same _ e).trans (h.same _ e d g f)

theorem Joint.pre (h : Joint y z N U T X a rs cs) (q₀ : Same x y) :
    Joint x z N U T X a rs cs :=
  ⟨⟨h.field.trans q₀.field,h.value.trans q₀.val,h.result.trans q₀.res⟩,
    h.toDoubleMap,h.raw,fun _ e d g f=>(h.same _ e d g f).trans (q₀.same _ e)⟩

def free := block [.mov 24 32,.mov 25 33]
def align := prime ;;ₚ join ;;ₚ free
def load (t : Table) := headerCmd t ;;ₚ align
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem alignRun (sc : Scalars P) (u : Input F P)
    (h : Head x N n U T X (X+rs.length) (X+rs.length+cs.length))
    (lo : 49≤U) (band : U+2*N≤T) (gap : T+2*N≤X)
    (data : Raw x X (rs++cs))
    (r : Ribbon n N a n rs) (c : Ribbon n N a (n+1) cs)
    (nd : (rs++cs).Nodup) :
    ∃y,Runs sc u align x y (20*N+23+bill N rs.length+bill N cs.length) ∧
      Strip x y N U T X a rs cs := by
  obtain ⟨v,m,f,h₁⟩:= primeRun sc u h lo band
  have copied : Raw v X (rs++cs) := rawMove data
    (fun _ hi _=>f.same _ (.inr (by omega)) (by omega) (by omega))
  obtain ⟨z,j,z₀,i₀,i₁⟩:=joinRun sc u h₁ lo band gap f.toFilled copied r c nd
  let y:=setI (setI z 24 U) 25 (U+N)
  have l : Runs sc u free z y 2 := by
    have e:=straight sc u z [.mov 24 32,.mov 25 33]
    simp only [after,act,i₀,set_ne _ _ (show 33≠24 by decide),i₁] at e
    exact e
  have p : Same z y := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k hk
    unfold y;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have s:=z₀.enter p lo band gap
  refine ⟨y,(m.seq (j.seq l)).mono (by omega),
    ⟨⟨f.toQuiet.link s.toQuiet,s.toDoubleMap,s.raw,?_⟩,
      ⟨lo,show 49≤U+N by omega,s.first,s.last⟩⟩⟩
  exact fun _ e d b g=>(s.same _ e d b g).trans (f.same _ e d b)

theorem loadRun (sc : Scalars P)
    (words : Words x (control t u.n) p) (manifest : Manifest t u q x)
    (ev : u.m%2=0) (hn : 0<u.n) (small : span u≤physical u.n)
    (dim : x.index 1=physical u.n) (e : p.M=p.U+physical u.n)
    (s₁ : p.Y=p.X+rs.length) (s₂ : p.V=p.Y+cs.length)
    (lo : 49≤p.U) (band : p.U+2*physical u.n≤p.T) (gap : p.T+2*physical u.n≤p.X)
    (data : Raw x p.X (rs++cs))
    (r : Ribbon (span u) (physical u.n) a (span u) rs)
    (c : Ribbon (span u) (physical u.n) a (span u+1) cs)
    (nd : (rs++cs).Nodup) :
    ∃y,Runs sc u (load t) x y (138*physical u.n+75+bill (physical u.n) rs.length+
      bill (physical u.n) cs.length) ∧ Strip x y (physical u.n) p.U p.T p.X a rs cs := by
  obtain ⟨v,p₁,f,b⟩:= anchorsRun sc words dim e
  have bot:=archiveMin t hn
  obtain ⟨z,p₂,g,h⟩:= measureRun (t:=t) sc b
    ((f.same _ (by omega)).trans manifest.pairs) ((f.same _ (by omega)).trans manifest.rank) ev hn small
  rw [s₂,s₁] at h
  have l:=Reroll.Same.link f g
  have d : Raw z p.X (rs++cs):=rawMove data (fun _ m _=>l.same _ (by omega))
  obtain ⟨y,p₃,k⟩:= alignRun sc u h lo band gap d r c nd
  exact ⟨y,((p₁.seq p₂).seq p₃).mono (by omega),⟨k.toJoint.pre l,k.pointers⟩⟩

#print axioms loadRun
end PortGauge.Trim.Pack
