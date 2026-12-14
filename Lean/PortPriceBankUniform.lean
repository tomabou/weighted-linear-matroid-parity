import PortPriceBank
import PortChartReach

/-! The signed bank is no longer a startup premise. The open
solver premise starts at the actual initialized dynamic store. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart

theorem uniform : PortChart.UniformPrice program 4 := by
  intro F P _ _ _ _ _ _ _ _ _ _ D x h
  exact verified D h

#print axioms uniform
end PortChart.PriceBank
