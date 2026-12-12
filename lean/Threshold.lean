import Identities
import Gap

/-! Numeric interface on the same graph for the fixed-baseline gap. -/
namespace Guard
open scoped Classical
variable {X : Type} {G : SimpleGraph X} {k : ℕ}

theorem line_to_tree (hk : 1 ≤ k) (h : Line G k) (U : Finset X)
    (all : ∀ x, x ∈ U) : Tree G k Set.univ := by
  obtain ⟨r,inj,w⟩ := h
  have recut : ∀ S : Finset X, Prefix r (S : Set X) → Tree G k (S : Set X) := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro p
      by_cases ne : S.Nonempty
      · obtain ⟨x,hx,top⟩ := Finset.exists_max_image S r ne
        have below : Prefix r (↑(S.erase x) : Set X) := by
          intro y z a b
          obtain ⟨yx,ys⟩ := Finset.mem_erase.mp a
          by_cases e : z = x
          · subst z
            exact lt_of_le_of_ne (top y ys) (inj.ne yx)
          · exact p _ _ ys (fun zs => b (Finset.mem_erase.mpr ⟨e,zs⟩))
        have t := ih _ (Finset.erase_ssubset hx) below
        have l : Tree G k {x} := .leaf Set.subsingleton_singleton
          ((Below.one Set.subsingleton_singleton _).mono hk)
        have d : Disjoint (↑(S.erase x) : Set X) {x} :=
          Set.disjoint_left.mpr fun _ a b => (Finset.mem_erase.mp a).1 b
        have e : (↑(S.erase x) : Set X) ∪ {x} = (S : Set X) := by
          ext y
          simp only [Finset.mem_coe,Set.mem_union,Set.mem_singleton_iff,Finset.mem_erase]
          by_cases eq : y = x
          · subst y
            simp [hx]
          simp [eq]
        have bound := w _ p
        rw [←e] at bound ⊢
        exact .join t l d bound
      · apply Tree.leaf _ (w _ p)
        exact fun u hu _ _ => (ne ⟨u,hu⟩).elim
  have eq : (U : Set X) = Set.univ := Set.eq_univ_of_forall all
  rw [←eq]
  exact recut U (fun _ y _ b => (b (all y)).elim)

theorem rank_nat {R : Type} [LinearOrder R] [Fintype X] (f : X → R)
    (hf : Function.Injective f) :
    ∃ r : X → ℕ, Function.Injective r ∧ ∀ x y, r x < r y ↔ f x < f y := by
  let S := fun y => Finset.univ.filter fun x => f x < f y
  let r := fun y => (S y).card
  have lt : ∀ x y, f x < f y → r x < r y := by
    intro x y e
    apply Finset.card_lt_card
    refine ⟨fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans (Finset.mem_filter.mp h).2 e⟩,?_⟩
    intro opp
    have u : x ∈ S x := opp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    exact (lt_irrefl (f x)) (Finset.mem_filter.mp u).2
  refine ⟨r,?_,fun x y => ⟨?_,lt x y⟩⟩
  · intro x y eq
    apply hf
    rcases lt_trichotomy (f x) (f y) with z|z|z
    · exact ((lt _ _ z).ne eq).elim
    · exact z
    exact ((lt _ _ z).ne eq.symm).elim
  · intro e
    rcases lt_trichotomy (f x) (f y) with z|z|z
    · exact z
    · exact (e.ne (congrArg r (hf z))).elim
    exact (e.asymm (lt _ _ z)).elim

end Guard
namespace Amplify.Instance
open scoped Classical
variable {P Q : Type} {c : ℕ} {D : Instance P Q}

def StrongTree (D : Instance P Q) (c k : ℕ) : Prop :=
  ∃ F, Binary Set.univ F ∧ ∀ A ∈ F, ∀ (I : Type) [Fintype I] (a b : I → Vertex P Q c),
    D.Strong A a b → Fintype.card I ≤ k

theorem strong_tree {k} (t : Guard.Tree (D.graph c) k Set.univ) : D.StrongTree c k := by
  obtain ⟨F,u,h⟩ := t
  exact ⟨F,u,fun A ha I _ a b r =>
    h A ha I a b ⟨r.left,r.right,r.linked,r.cross⟩⟩

variable [Fintype P] [Fintype Q]
theorem strong_exists (D : Instance P Q) (c : ℕ) : ∃ k, D.StrongTree c k :=
  ⟨_,strong_tree (Guard.mim_tree _)⟩

noncomputable def sim (D : Instance P Q) (c : ℕ) := Nat.find (strong_exists D c)

theorem yes_bound (hc : 2 ≤ c) (h : ∃ r, D.Ordered r) :
    Guard.lmim (D.graph c) ≤ c ∧ Guard.mim (D.graph c) ≤ c := by
  obtain ⟨f,inj,w,_⟩ := (D.gap hc).1 h
  obtain ⟨r,hr,lt⟩ := Guard.rank_nat f inj
  have line : Guard.Line (D.graph c) c := by
    refine ⟨r,hr,?_⟩
    intro A p I _ a b m
    have cut : Prefix f A := fun x y u v => (lt x y).mp (p x y u v)
    exact w A cut a b ⟨m.left,m.right,m.edge,m.absent⟩
  exact ⟨Guard.lmim_min line,Guard.mim_min
    (Guard.line_to_tree (by omega) line Finset.univ Finset.mem_univ)⟩

theorem no_bound (hc : 2 ≤ c) (no : ¬D.QuartetTree) :
    2*c ≤ D.sim c ∧ D.sim c ≤ Guard.mim (D.graph c) ∧ 2*c ≤ Guard.lmim (D.graph c) := by
  have z : ∀ k, D.StrongTree c k → 2*c ≤ k := by
    rintro k ⟨F,t,h⟩
    obtain ⟨A,ha,a,b,m⟩ := force_strong hc no t
    rw [←wire_card]
    exact h A ha _ a b m
  refine ⟨z _ (Nat.find_spec (strong_exists D c)),
    Nat.find_min' (strong_exists D c) (strong_tree (Guard.mim_tree _)),?_⟩
  have r := Guard.lmim_line (D.graph c)
  have r' : Guard.Line (D.graph c) (max 1 (Guard.lmim (D.graph c))) := by
    obtain ⟨rank,h,w⟩ := r
    exact ⟨rank,h,fun a p => (w a p).mono (le_max_right _ _)⟩
  have lo := z _ (strong_tree (Guard.line_to_tree (le_max_left _ _) r'
    Finset.univ Finset.mem_univ))
  omega

end Amplify.Instance
