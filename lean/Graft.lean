import Seven

/-! Project an arbitrary decomposition by four-of-seven majorities.
Each waiting point can be grafted onto a child holding two of its copies.
The old child cut pays both for the new singleton and every intermediate cut. -/
namespace Guard
open scoped Classical
variable {X : Type} {G : SimpleGraph X} {k : ℕ}
  {A B : Set (Guarded X)} {S : Set X}

theorem maj_bound (h : Below (cover (twins G)) A (k+1)) : Below G (maj A) k :=
  cut_bound h Set.Subset.rfl fun _ hx => Nat.le_trans (by decide : 2 ≤ 4) hx

theorem attach_list (h : Below (cover (twins G)) A (k+1)) (t : Tree G k (maj A))
    (U : Finset X) (rich : ∀ x ∈ U, 2 ≤ num A x ∧ num A x < 4) :
    Tree G k (maj A ∪ (U : Set X)) := by
  induction U using Finset.induction_on with
  | empty => simpa using t
  | @insert x U fresh ih =>
    have sub : ∀ y ∈ U, 2 ≤ num A y ∧ num A y < 4 :=
      fun y hy => rich y (Finset.mem_insert_of_mem hy)
    have z := rich x (Finset.mem_insert_self _ _)
    have c : 2 ≤ num Aᶜ x := by have := num_compl A x; omega
    have leaf := Tree.leaf Set.subsingleton_singleton (single_bound h z.1 c)
    have sep : Disjoint (maj A ∪ (U : Set X)) {x} := by
      apply Set.disjoint_left.mpr
      rintro y hy (rfl : y = x)
      rcases hy with hy|hy
      · exact z.2.not_ge hy
      · exact fresh hy
    have eq : maj A ∪ (↑(insert x U : Finset X) : Set X) =
        (maj A ∪ (U : Set X)) ∪ {x} := by
      ext y
      simp only [Set.mem_union,Finset.mem_coe,Finset.mem_insert,Set.mem_singleton_iff]
      tauto
    rw [eq]
    apply Tree.join (ih sub) leaf sep
    apply cut_bound h (Set.subset_union_left.trans Set.subset_union_left)
    rintro y ((hy|hy)|hy)
    · exact Nat.le_trans (by decide : 2 ≤ 4) hy
    · exact (sub y hy).1
    · exact (show y = x from hy).symm ▸ z.1

theorem attach [Fintype X] (h : Below (cover (twins G)) A (k+1))
    (t : Tree G k (maj A)) (sub : maj A ⊆ S) (rich : ∀ x ∈ S, 2 ≤ num A x) :
    Tree G k S := by
  let U := (S \ maj A).toFinset
  have eq : maj A ∪ (U : Set X) = S := by
    simp only [U,Set.coe_toFinset]
    exact Set.union_sdiff_cancel sub
  rw [← eq]
  apply attach_list h t
  intro x hx
  have r : x ∈ S \ maj A := Set.mem_toFinset.mp hx
  exact ⟨rich _ r.1,Nat.lt_of_not_ge r.2⟩

theorem assign (sep : Disjoint A B) :
    ∃ L R : Set X, Disjoint L R ∧ L ∪ R = maj (A ∪ B) ∧ maj A ⊆ L ∧
    maj B ⊆ R ∧ (∀ x ∈ L, 2 ≤ num A x) ∧ (∀ x ∈ R, 2 ≤ num B x) := by
  let L := {x | 4 ≤ num A x ∨ (4 ≤ num (A ∪ B) x ∧ num B x < 4 ∧ 2 ≤ num A x)}
  let R := maj (A ∪ B) \ L
  have sub : L ⊆ maj (A ∪ B) := by
    intro x hx
    have := num_join sep x
    simp only [maj,L,Set.mem_ofPred_eq] at hx ⊢
    omega
  refine ⟨L,R,Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx),
    Set.union_sdiff_cancel sub,?_,?_,?_,?_⟩
  · exact fun _ hx => Or.inl hx
  · intro x hx
    have := num_join sep x
    have := num_compl (A ∪ B) x
    simp only [maj,L,R,Set.mem_ofPred_eq,Set.mem_sdiff] at hx ⊢
    omega
  · intro x hx
    simp only [L,Set.mem_ofPred_eq] at hx
    omega
  · intro x hx
    have := num_join sep x
    simp only [maj,L,R,Set.mem_ofPred_eq,Set.mem_sdiff] at hx
    omega

theorem project_tree [Fintype X] (t : Tree (cover (twins G)) (k+1) A) :
    Tree G k (maj A) := by
  obtain ⟨F,u,h⟩ := t
  induction u with
  | leaf T hs =>
    apply Tree.leaf _ (maj_bound (h _ (by simp)))
    rw [maj_empty hs]
    exact Set.subsingleton_empty
  | @fork A B H J sep l r il ir =>
    have ha : ∀ U ∈ H, Below (cover (twins G)) U (k+1) :=
      fun _ z => h _ (Set.mem_insert_of_mem _ (Or.inl z))
    have hb : ∀ U ∈ J, Below (cover (twins G)) U (k+1) :=
      fun _ z => h _ (Set.mem_insert_of_mem _ (Or.inr z))
    have top := maj_bound (h _ (Set.mem_insert _ _))
    obtain ⟨L,R,s,eq,la,rb,cl,cr⟩ := assign sep
    rw [← eq] at top ⊢
    exact Tree.join (attach (ha _ l.root) (il ha) la cl)
      (attach (hb _ r.root) (ir hb) rb cr) s top

theorem ordinary [Fintype X] [Nonempty X] (G : SimpleGraph X) :
    mim (cover (twins G)) = mim G + 1 := by
  have lo := mimLo (twins G)
  have hi := ordinary_upper G
  have h := mim_tree (cover (twins G))
  generalize mim (cover (twins G)) = t at *
  cases t with
  | zero => omega
  | succ t =>
    have tree := project_tree h
    rw [maj_univ] at tree
    have bound := mim_min tree
    omega

end Guard
