import WordBootPivotBlock
import PortPivotCode

namespace WordBootPivotLayout
set_option maxRecDepth 4096
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootPivotBlock (ordinaryCode priceCode OrdinaryBlock PriceBlock)

def codePC (base q : Nat) := base+6*(q-192)
def old (q : Nat) := (PortPivot.suffix []).getD (q-192) .abort

def block (base q : Nat) : List Code :=
  let a := codePC base
  if q=229 then priceCode (a q) 25 30 (a 231) (a 230)
  else if q=231 then priceCode (a q) 30 25 (a 233) (a 232)
  else ordinaryCode a q (old q)

def code (base : Nat) : List Code :=
  List.ofFn (fun i : Fin 390 => (block base (192+i.val/6)).getD (i.val%6) (.ordinary .abort))

theorem length (base : Nat) : (code base).length=390 := List.length_ofFn

theorem get (before after : List Code) {q j : Nat} (lo : 192≤q) (hi : q<257) (hj : j<6) :
    (before++code before.length++after).getD (codePC before.length q+j) (.ordinary .abort) =
      (block before.length q).getD j (.ordinary .abort) := by
  have fit : 6*(q-192)+j<390 := by omega
  rw [codePC, Nat.add_assoc,WordBootCell.embedded before _ after _ (by rw [length]; exact fit)]
  simp only [code,List.getD,List.getElem?_ofFn, dite_eq_left fit,Option.getD_some]
  rw [show (6*(q-192)+j)/6=q-192 by omega,
    show (6*(q-192)+j)%6=j by omega, show 192+(q-192)=q by omega]

theorem plainAt (before after : List Code) {q : Nat} (lo : 192≤q) (hi : q<257)
    (a : q≠229) (c : q≠231) :
    OrdinaryBlock (before++code before.length++after) (codePC before.length) q (old q) := by
  constructor
  intro j hj
  rw [get before after lo hi (by omega),block,ite_eq_right a,ite_eq_right c]

theorem left (before after : List Code) :
    PriceBlock (before++code before.length++after) (codePC before.length 229) 25 30
      (codePC before.length 231) (codePC before.length 230) := by
  constructor
  intro j hj
  rw [get before after (by decide) (by decide) hj,block,ite_eq_left rfl]

theorem right (before after : List Code) :
    PriceBlock (before++code before.length++after) (codePC before.length 231) 30 25
      (codePC before.length 233) (codePC before.length 232) := by
  constructor
  intro j hj
  rw [get before after (by decide) (by decide) hj,block,ite_eq_right (by decide : 231≠229),ite_eq_left rfl]

theorem ordinaryAt {q : Nat} (lo : 192≤q) (hi : q<257) (h : q≠229) (k : q≠231) :
    Address.price (old q)=false := by
  have e : ∀ i : Fin 65, i.val≠37 → i.val≠39 → Address.price (old (192+i.val))=false := by decide
  have p := e ⟨q-192,by omega⟩ (by change q-192≠37; omega) (by change q-192≠39; omega)
  rwa [show 192+(q-192)=q by omega] at p

theorem opSize {q : Nat} (lo : 192≤q) (hi : q<257) : Address.span (old q)≤400 := by
  have e : ∀ i : Fin 65, Address.span (old (192+i.val))≤400 := by decide
  have p := e ⟨q-192,by omega⟩
  rwa [show 192+(q-192)=q by omega] at p

#print axioms get
#print axioms ordinaryAt
end WordBootPivotLayout
