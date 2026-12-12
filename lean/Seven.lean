import OrdinaryUp

/-! Lifting any nonempty crossing matching with one spare original on each
side via two available copies. Singletons of absent majorities may use
either orientation: at least two copies must be present on each shore. -/
namespace Guard
open scoped Classical
variable {X I : Type} {G : SimpleGraph X} {k : ℕ} {S : Set X}
  {A B : Set (Guarded X)} {a b : I → X}

noncomputable def stock (A : Set (Guarded X)) (x : X) : Finset (Fin 7) :=
  Finset.univ.filter (fun j => ((x,j),false) ∈ A)

noncomputable def num (A : Set (Guarded X)) (x : X) := (stock A x).card
def maj (A : Set (Guarded X)) : Set X := {x | 4 ≤ num A x}

theorem mem_stock {x : X} {j : Fin 7} : j ∈ stock A x ↔ ((x,j),false) ∈ A :=
  by simp [stock]

theorem num_compl (A : Set (Guarded X)) (x : X) : num A x + num Aᶜ x = 7 := by
  have r : stock Aᶜ x = Finset.univ.filter (fun j : Fin 7 => ((x,j),false) ∉ A) := by
    ext i
    simp [mem_stock]
  unfold num
  rw [r]
  unfold stock
  rw [Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]

theorem num_join (s : Disjoint A B) (x : X) : num A x + num B x = num (A ∪ B) x := by
  have u : stock (A ∪ B) x = stock A x ∪ stock B x := by ext; simp [mem_stock]
  have d : Disjoint (stock A x) (stock B x) := Finset.disjoint_left.mpr
    fun _ ha hb => Set.disjoint_left.mp s (mem_stock.mp ha) (mem_stock.mp hb)
  unfold num
  rw [u,Finset.card_union_of_disjoint d]

theorem maj_empty (s : A.Subsingleton) : maj A = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have t : num A x ≤ 1 := Finset.card_le_one.mpr fun _ hi _ hj =>
    (Prod.mk.inj (Prod.mk.inj (s (mem_stock.mp hi) (mem_stock.mp hj))).1).2
  change 4 ≤ num A x at hx
  omega

theorem maj_univ : maj (Set.univ : Set (Guarded X)) = Set.univ := by
  ext x
  simp [maj,num,stock]

theorem reps (inj : Function.Injective a) (w : I)
    (big : ∀ i, 2 ≤ num A (a i)) :
    ∃ u : I → Clone X, (∀ i, (u i).1 = a i) ∧ (∀ i, u i ∈ base A) ∧ Free A u := by
  choose j lj l el ne using fun i => Finset.one_lt_card.mp (show 1 < (stock A (a i)).card from big i)
  refine ⟨fun i => (a i,j i),fun i => rfl,fun i => mem_stock.mp (lj i),
    (a w,l w),mem_stock.mp (el w),?_⟩
  intro i eq
  have z := inj (Prod.mk.inj eq).1
  subst i
  exact ne _ (Prod.mk.inj eq).2.symm

theorem lift_bound [Fintype I] (h : Below (cover (twins G)) A (k+1))
    (m : Cross G S a b) (w : I)
    (la : ∀ i, 2 ≤ num A (a i)) (rb : ∀ i, 2 ≤ num Aᶜ (b i)) : Fintype.card I ≤ k := by
  obtain ⟨u,hu,lu,su⟩ := reps m.inj w la
  obtain ⟨v,hv,rv,sv⟩ := reps m.flip.inj w rb
  apply strip h _ su sv
  refine ⟨lu,rv,?_,?_⟩
  · intro i
    change G.Adj (u i).1 (v i).1
    rw [hu,hv]
    exact m.edge i
  · intro i j ne
    change ¬G.Adj (u i).1 (v j).1
    rw [hu,hv]
    exact m.absent i j ne

theorem cut_bound (h : Below (cover (twins G)) A (k+1))
    (sub : maj A ⊆ S) (inside : ∀ x ∈ S, 2 ≤ num A x) : Below G S k := by
  intro I _ a b m
  by_cases pos : 0 < Fintype.card I
  · obtain ⟨w⟩ := Fintype.card_pos_iff.mp pos
    apply lift_bound h m w (fun i => inside _ (m.left i))
    intro i
    have t : ¬4 ≤ num A (b i) := fun hb => m.right i (sub hb)
    have := num_compl A (b i)
    omega
  omega

theorem single_bound (h : Below (cover (twins G)) A (k+1)) {x : X}
    (hx : 2 ≤ num A x) (hy : 2 ≤ num Aᶜ x) : Below G {x} k := by
  intro I _ a b m
  by_cases pos : 0 < Fintype.card I
  · obtain ⟨w⟩ := Fintype.card_pos_iff.mp pos
    have eq : ∀ i, a i = x := m.left
    have uniq : ∀ i, i = w := fun i => m.inj ((eq i).trans (eq w).symm)
    by_cases p : 2 ≤ num Aᶜ (b w)
    · exact lift_bound h m w (fun i => by rw [eq]; exact hx)
        (fun i => by rw [uniq i]; exact p)
    apply lift_bound h.flip m w (fun i => by rw [eq]; exact hy)
    intro i
    rw [compl_compl,uniq i]
    have := num_compl A (b w)
    omega
  omega

end Guard
