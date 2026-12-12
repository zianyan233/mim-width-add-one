import Majority

/-! Root a ternary leaf tree by subdividing an edge. Each node gives its
descendant clade. Empty leaves are allowed: deleting them and suppressing
unary nodes does not change a displayed quartet or any nonempty proper cut. -/
namespace Amplify
open scoped Classical
variable {X P Q : Type} {c : ℕ}

inductive Binary {X : Type} : Set X → Set (Set X) → Prop
  | leaf (A : Set X) (h : A.Subsingleton) : Binary A {A}
  | fork {A B : Set X} {F G : Set (Set X)}
    (sep : Disjoint A B) (l : Binary A F) (r : Binary B G) :
    Binary (A ∪ B) (insert (A ∪ B) (F ∪ G))

theorem Binary.root {A : Set X} {F} (t : Binary A F) : A ∈ F := by
  cases t <;> simp

theorem Binary.finite_tree (L : Finset X) : ∃ F, Binary (L : Set X) F := by
  induction L using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty]
    exact ⟨_,.leaf ∅ Set.subsingleton_empty⟩
  | @insert x L hx ih =>
    obtain ⟨F,t⟩ := ih
    have sep : Disjoint ({x} : Set X) (L : Set X) := by simp [hx]
    rw [Finset.coe_insert, ← Set.singleton_union]
    exact ⟨_,.fork sep (.leaf {x} (Set.subsingleton_singleton)) t⟩

theorem Binary.any [Fintype X] (A : Set X) : ∃ F, Binary A F := by
  simpa using Binary.finite_tree A.toFinset

theorem Binary.attach [Fintype X] {A B : Set X} {F}
    (t : Binary A F) (h : A ⊆ B) : ∃ G, Binary B G ∧ F ⊆ G := by
  obtain ⟨T,u⟩ := Binary.any (B \ A)
  have sep : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁
  have split : A ∪ (B \ A) = B := Set.union_sdiff_cancel h
  have y := Binary.fork sep t u
  rw [split] at y
  exact ⟨_,y,fun _ m => Set.mem_insert_of_mem _ (Or.inl m)⟩

theorem Binary.projection [Fintype P] {A : Set (Vertex P Q c)} {F} (hc : 2 ≤ c)
    (t : Binary A F) : ∃ G, Binary (project A) G ∧ ∀ B ∈ F, project B ∈ G := by
  induction t with
  | leaf A _ =>
    obtain ⟨G,h⟩ := Binary.any (project A)
    refine ⟨_,h,?_⟩
    intro B hb
    exact (Set.mem_singleton_iff.mp hb).symm ▸ h.root
  | @fork A B F G sep _ _ ih₁ ih₂ =>
    obtain ⟨T,u,tu⟩ := ih₁
    obtain ⟨W,v,wv⟩ := ih₂
    have sub : project A ∪ project B ⊆ project (A ∪ B) :=
      Set.union_subset (project_mono Set.subset_union_left) (project_mono Set.subset_union_right)
    obtain ⟨H,s,inc⟩ := (Binary.fork (project_disjoint hc sep) u v).attach sub
    refine ⟨H,s,?_⟩
    rintro C (rfl|h|h)
    · exact s.root
    · exact inc (Set.mem_insert_of_mem _ (Or.inl (tu _ h)))
    · exact inc (Set.mem_insert_of_mem _ (Or.inr (wv _ h)))

namespace Instance
variable {D : Instance P Q} {q : Q}
variable {A : Set (Vertex P Q c)} {F : Set (Set (Vertex P Q c))}

theorem locate (hc : 2 ≤ c) (t : Binary A F)
    (quiet : ∀ B ∈ F, D.Quiet B) (h : D.Packed A q) :
    ∃ B ∈ F, D.Separates (project B) q := by
  induction t with
  | leaf A hs =>
    exfalso
    obtain ⟨i,u⟩ := h
    have m : 2*c-1 ≤ mass A (D.atPoint q (i,true)) := u true
    have le : mass A (D.atPoint q (i,true)) ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      exact (Prod.mk.inj (Sum.inl.inj (hs (mem_copies.mp hx) (mem_copies.mp hy)))).2
    omega
  | @fork A B F G sep l r ih₁ ih₂ =>
    have qA : ∀ C ∈ F, D.Quiet C :=
      fun C hC => quiet C (Set.mem_insert_of_mem _ (Or.inl hC))
    have qB : ∀ C ∈ G, D.Quiet C :=
      fun C hC => quiet C (Set.mem_insert_of_mem _ (Or.inr hC))
    have qE := (quiet _ (Set.mem_insert _ _)).flip
    rcases arm_cover hc (mass_join sep) (qA _ l.root) (qB _ r.root) qE q with m|m|m
    · obtain ⟨C,hC,g⟩ := ih₁ qA m
      exact ⟨C,Set.mem_insert_of_mem _ (Or.inl hC),g⟩
    · obtain ⟨C,hC,g⟩ := ih₂ qB m
      exact ⟨C,Set.mem_insert_of_mem _ (Or.inr hC),g⟩
    · exact ⟨_,Set.mem_insert _ _,opposite hc h m⟩

def QuartetTree (D : Instance P Q) : Prop :=
  ∃ G, Binary Set.univ G ∧ ∀ q : Q, ∃ S ∈ G, D.Separates S q

theorem recover [Fintype P] (hc : 2 ≤ c) (t : Binary Set.univ F)
    (quiet : ∀ A ∈ F, D.Quiet A) : D.QuartetTree := by
  obtain ⟨G,u,f⟩ := t.projection hc
  rw [project_all hc] at u
  refine ⟨_,u,fun q => ?_⟩
  have p : D.Packed (Set.univ : Set (Vertex P Q c)) q := by
    unfold Packed
    rw [project_all hc]
    exact ⟨false,fun _ => trivial⟩
  obtain ⟨B,hB,s⟩ := locate hc t quiet p
  exact ⟨_, f _ hB,s⟩

theorem force_strong [Fintype P] (hc : 2 ≤ c) (no : ¬D.QuartetTree)
    (t : Binary Set.univ F) :
    ∃ A ∈ F, ∃ a b : Wire c → Vertex P Q c, D.Strong A a b := by
  by_contra! none
  exact no (recover hc t (fun B m ⟨a,b,k⟩ => none B m a b k))

end Instance
end Amplify
