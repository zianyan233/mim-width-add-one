import Graft
import LinearDown

/-! Universal additive-one identities, including the null graph. The
ordinary and linear operators have distinct vertex constructions. -/
namespace Guard
open scoped Classical
variable {X : Type} [Fintype X]

theorem tiny (G : SimpleGraph X) [IsEmpty X] : mim G = 0 ∧ lmim G = 0 := by
  have m : mim G ≤ Fintype.card X :=
    mim_min (Tree.any (fun U _ => Below.total G U))
  have l : lmim G ≤ Fintype.card X := lmim_min
    ⟨fun x => isEmptyElim x,fun x => isEmptyElim x,fun A _ => Below.total G A⟩
  simpa using And.intro m l

theorem complete_one (A : Set Bool) : Below (⊤ : SimpleGraph Bool) A 1 := by
  intro I _ a b m
  apply Fintype.card_le_one_iff.mpr
  intro i j
  by_contra ne
  apply m.absent i j ne
  change a i ≠ b j
  intro e
  exact m.right j (e ▸ m.left i)

theorem two : mim (⊤ : SimpleGraph Bool) = 1 ∧ lmim (⊤ : SimpleGraph Bool) = 1 := by
  have e : (⊤ : SimpleGraph Bool).Adj true false := Bool.false_ne_true.symm
  obtain ⟨r,inj,_⟩ := lmim_line (⊤ : SimpleGraph Bool)
  exact ⟨le_antisymm (mim_min (Tree.any fun U _ => complete_one U)) (mim_pos e),
    le_antisymm (lmim_min ⟨r,inj,fun U _ => complete_one U⟩) (lmim_pos e)⟩

structure Model where
  carrier : Type
  finite : Fintype carrier
  graph : SimpleGraph carrier

def pack (G : SimpleGraph X) : Model := ⟨X,inferInstance,G⟩
noncomputable def Model.ord (M : Model) := @mim M.carrier M.finite M.graph
noncomputable def Model.lin (M : Model) := @lmim M.carrier M.finite M.graph
def Model.size (M : Model) := @Fintype.card M.carrier M.finite

def ordOp (G : SimpleGraph X) : Model :=
  if 0 < Fintype.card X then pack (cover (twins G)) else pack (⊤ : SimpleGraph Bool)

def linOp (G : SimpleGraph X) : Model :=
  if 0 < Fintype.card X then pack (cover (copies G)) else pack (⊤ : SimpleGraph Bool)

theorem ordinary_identity (G : SimpleGraph X) : (ordOp G).ord = mim G + 1 := by
  unfold ordOp
  split
  · have : Nonempty X := Fintype.card_pos_iff.mp ‹0 < Fintype.card X›
    exact ordinary G
  · let : IsEmpty X := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos ‹¬0 < Fintype.card X›)
    rw [(tiny G).1]
    exact two.1

theorem linear_identity (G : SimpleGraph X) : (linOp G).lin = lmim G + 1 := by
  unfold linOp
  split
  · have : Nonempty X := Fintype.card_pos_iff.mp ‹0 < Fintype.card X›
    exact linear G
  · let : IsEmpty X := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos ‹¬0 < Fintype.card X›)
    rw [(tiny G).2]
    exact two.2

theorem sizes (G : SimpleGraph X) :
    (ordOp G).size = (if 0 < Fintype.card X then Fintype.card X * 14 else 2) ∧
    (linOp G).size = (if 0 < Fintype.card X then Fintype.card X * 6 else 2) := by
  by_cases h : 0 < Fintype.card X
  · simp [ordOp,linOp,h,pack,Model.size,Clone,Triple,Nat.mul_assoc]
  · simp [ordOp,linOp,h,pack,Model.size]

def Model.nextO (M : Model) := @ordOp M.carrier M.finite M.graph
def Model.nextL (M : Model) := @linOp M.carrier M.finite M.graph

theorem increase (M : Model) (d : ℕ) :
    (Model.nextO^[d] M).ord = M.ord + d ∧ (Model.nextL^[d] M).lin = M.lin + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have o : ∀ U : Model, U.nextO.ord = U.ord + 1 :=
      fun U => @ordinary_identity U.carrier U.finite U.graph
    have l : ∀ U : Model, U.nextL.lin = U.lin + 1 :=
      fun U => @linear_identity U.carrier U.finite U.graph
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',o,l,ih.1,ih.2]
    omega

end Guard
