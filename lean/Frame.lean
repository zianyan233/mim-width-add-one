import Projection
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin

/-! Numerical mim-width via two equivalent layout conventions: rooted binary
clades, and initial segments of an injective natural-number ranking. -/
namespace Guard
open Amplify
open scoped Classical
variable {X I : Type} {G : SimpleGraph X} {A B : Set X} {k : ℕ}

/-- Induced in the bipartite crossing graph only. Injectivity follows. -/
structure Cross (G : SimpleGraph X) (A : Set X) (a b : I → X) : Prop where
  left : ∀ i, a i ∈ A
  right : ∀ i, b i ∉ A
  edge : ∀ i, G.Adj (a i) (b i)
  absent : ∀ i j, i ≠ j → ¬G.Adj (a i) (b j)

variable {a b : I → X}

theorem Cross.inj (m : Cross G A a b) : Function.Injective a := by
  intro i j e
  by_contra ne
  exact m.absent i j ne (e.symm ▸ m.edge j)

theorem Cross.flip (m : Cross G A a b) : Cross G Aᶜ b a :=
  ⟨m.right,fun i h => h (m.left i),fun i => (m.edge i).symm,
    fun i j ne h => m.absent j i ne.symm h.symm⟩

def Below (G : SimpleGraph X) (A : Set X) (k : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (a b : I → X), Cross G A a b → Fintype.card I ≤ k

theorem Below.flip (h : Below G A k) : Below G Aᶜ k := by
  intro I _ a b m
  exact h I b a (by simpa using m.flip)

theorem Below.total [Fintype X] (G : SimpleGraph X) (A : Set X) :
    Below G A (Fintype.card X) :=
  fun _ _ _ _ m => Fintype.card_le_of_injective _ m.inj

theorem Below.one (ha : A.Subsingleton) (G : SimpleGraph X) : Below G A 1 := by
  intro I _ a b m
  exact Fintype.card_le_one_iff.mpr fun i j => m.inj (ha (m.left i) (m.left j))

theorem Below.positive (h : Below G A k) {x y : X} (hx : x ∈ A) (hy : y ∉ A)
    (e : G.Adj x y) : 1 ≤ k := by
  have t := h Unit (fun _ => x) (fun _ => y)
    ⟨fun _ => hx,fun _ => hy,fun _ => e,fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  simpa using t

theorem Below.mono {s : ℕ} (h : Below G A k) (m : k ≤ s) : Below G A s :=
  fun _ _ _ _ t => le_trans (h _ _ _ t) m

def Tree (G : SimpleGraph X) (k : ℕ) (A : Set X) : Prop :=
  ∃ F, Binary A F ∧ ∀ U ∈ F, Below G U k

theorem Tree.top (t : Tree G k A) : Below G A k := by
  obtain ⟨_,u,x⟩ := t
  exact x _ u.root

theorem Tree.leaf (ha : A.Subsingleton) (z : Below G A k) : Tree G k A :=
  ⟨{A},.leaf A ha, by simpa using z⟩

theorem Tree.join (t : Tree G k A) (u : Tree G k B)
    (sep : Disjoint A B) (z : Below G (A ∪ B) k) : Tree G k (A ∪ B) := by
  obtain ⟨_,lt,l⟩ := t
  obtain ⟨_,rt,r⟩ := u
  refine ⟨_,.fork sep lt rt,?_⟩
  rintro C (rfl|h|h)
  · exact z
  · exact l _ h
  · exact r _ h

theorem BinarySub {F} (t : Binary A F) : ∀ U ∈ F, U ⊆ A := by
  induction t with
  | leaf _ _ => simp
  | fork _ _ _ l r =>
    rintro U (rfl|h|h)
    · exact Set.Subset.rfl
    · exact (l _ h).trans Set.subset_union_left
    · exact (r _ h).trans Set.subset_union_right

theorem Tree.any [Fintype X] (h : ∀ U ⊆ A, Below G U k) : Tree G k A := by
  obtain ⟨F,t⟩ := Binary.any A
  exact ⟨F,t,fun U hu => h _ (BinarySub t U hu)⟩

theorem BinaryLeaf {F} (t : Binary A F) {x} (hx : x ∈ A) : {x} ∈ F := by
  induction t with
  | leaf S sub =>
    have eq : S = {x} := Set.Subset.antisymm (fun _ h => sub h hx)
      (Set.singleton_subset_iff.mpr hx)
    exact Set.mem_singleton_iff.mpr eq.symm
  | fork _ _ _ l r =>
    rcases hx with h|h
    · exact Set.mem_insert_of_mem _ (Or.inl (l h))
    · exact Set.mem_insert_of_mem _ (Or.inr (r h))

def Prefix (r : X → ℕ) (A : Set X) := ∀ x y, x ∈ A → y ∉ A → r x < r y

def Line (G : SimpleGraph X) (k : ℕ) :=
  ∃ r : X → ℕ, Function.Injective r ∧ ∀ A, Prefix r A → Below G A k

variable [Fintype X]

theorem finite_tree (G : SimpleGraph X) : ∃ k, Tree G k Set.univ :=
  ⟨Fintype.card X,.any (fun U _ => Below.total G U)⟩

theorem finite_line (G : SimpleGraph X) : ∃ k, Line G k :=
  ⟨Fintype.card X, fun x => (Fintype.equivFin X x).val,
    fun _ _ h => (Fintype.equivFin X).injective (Fin.ext h),fun A _ => Below.total G A⟩

noncomputable def mim (G : SimpleGraph X) := Nat.find (finite_tree G)
noncomputable def lmim (G : SimpleGraph X) := Nat.find (finite_line G)

theorem mim_tree (G : SimpleGraph X) : Tree G (mim G) Set.univ :=
  Nat.find_spec (finite_tree G)

theorem lmim_line (G : SimpleGraph X) : Line G (lmim G) :=
  Nat.find_spec (finite_line G)

theorem mim_min (t : Tree G k Set.univ) : mim G ≤ k :=
  Nat.find_min' (finite_tree G) t

theorem lmim_min (t : Line G k) : lmim G ≤ k :=
  Nat.find_min' (finite_line G) t

theorem mim_pos {x y} (e : G.Adj x y) : 1 ≤ mim G := by
  obtain ⟨_,t,h⟩ := mim_tree G
  exact (h _ (BinaryLeaf t (Set.mem_univ x))).positive rfl (fun eq => e.ne eq.symm) e

theorem lmim_pos {x y} (e : G.Adj x y) : 1 ≤ lmim G := by
  obtain ⟨r,hr,h⟩ := lmim_line G
  have aux : ∀ a b, G.Adj a b → r a < r b → 1 ≤ lmim G := by
    intro a b ab lt
    have p : Prefix r {z | r z ≤ r a} := fun _ _ hz hw =>
      lt_of_le_of_lt hz (lt_of_not_ge hw)
    exact (h _ p).positive (show a ∈ {z | r z ≤ r a} from le_refl (r a))
      (show b ∉ {z | r z ≤ r a} from lt.not_ge) ab
  rcases lt_or_gt_of_ne (hr.ne e.ne) with u|u
  · exact aux x y e u
  · exact aux y x e.symm u

end Guard
