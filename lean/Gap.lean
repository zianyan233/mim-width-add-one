import Mathlib.Data.Fintype.BigOperators
import Upper
import Projection

/-! The two implications of the fixed-baseline quartet reduction and
the exact size of its vertex set. -/
namespace Amplify
open scoped Classical
variable {P Q : Type} {c : ℕ}

theorem wire_card (c : ℕ) : Fintype.card (Wire c) = 2*c := by simp [Wire]

theorem vertex_card (P Q : Type) [Fintype P] [Fintype Q] (c : ℕ) :
    Fintype.card (Vertex P Q c) =
      Fintype.card P * (4*c-3) + (Fintype.card Q * Nat.choose (4*c-3) c ^ 4) * (2*c*2) := by
  simp [Vertex,Clone,Port,Gadget,Choice,Role,Cloud,Wire,
    Fintype.card_finset_len]

theorem Instance.gap [Fintype P] [Fintype Q] (D : Instance P Q) (hc : 2 ≤ c) :
    ((∃ r, D.Ordered r) → D.LinearLow c) ∧
    (¬D.QuartetTree → ∀ F, Binary Set.univ F →
      ∃ A ∈ F, ∃ a b : Wire c → Vertex P Q c, D.Strong A a b) :=
  ⟨fun ⟨_,h⟩ => Instance.forward hc h,fun no _ t => Instance.force_strong hc no t⟩

end Amplify
