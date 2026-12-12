import Spare

/-! Seven false twins per input vertex. First expand each leaf to its cloud;
then replace each new leaf by a cherry with its own private shadow. -/
namespace Guard
open Amplify
open scoped Classical
variable {X : Type} {G : SimpleGraph X} {k : ℕ} {S : Set X}

abbrev Clone (X : Type) := X × Fin 7
abbrev Guarded (X : Type) := Clone X × Bool

def twins (G : SimpleGraph X) : SimpleGraph (Clone X) where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun _ e => e.ne rfl⟩

def cloud (S : Set X) : Set (Clone X) := {x | x.1 ∈ S}

theorem cloud_bound (h : Below G S k) : Below (twins G) (cloud S) k := by
  intro I _ a b m
  exact h I (fun i => (a i).1) (fun i => (b i).1)
    ⟨m.left,m.right,m.edge,m.absent⟩

theorem cloud_leaf [Fintype X] (hs : S.Subsingleton) (h : Below G S k) :
    Tree (twins G) k (cloud S) := by
  apply Tree.any
  intro U sub I _ a b m
  have l : ∀ i, (a i).1 ∈ S := fun i => sub (m.left i)
  have r : ∀ i, (b i).1 ∉ S := fun i hb =>
    (show G.Adj (a i).1 (b i).1 from m.edge i).ne (hs (l i) hb)
  exact h I (fun i => (a i).1) (fun i => (b i).1)
    ⟨l,r,m.edge,m.absent⟩

theorem tree_twins [Fintype X] (r : Tree G k S) : Tree (twins G) k (cloud S) := by
  obtain ⟨F,t,f⟩ := r
  induction t with
  | leaf T h => exact cloud_leaf h (f _ (by simp))
  | @fork A B H J sep _ _ u v =>
    have pp : Disjoint (cloud A) (cloud B) :=
      Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp sep ha hb
    exact Tree.join (u (fun _ h => f _ (Set.mem_insert_of_mem _ (Or.inl h))))
      (v (fun _ h => f _ (Set.mem_insert_of_mem _ (Or.inr h)))) pp
      (cloud_bound (f _ (Set.mem_insert _ _)))

theorem pair_leaf (hs : S.Subsingleton) (h : Below G S k) :
    Tree (cover G) (k+1) (pairs S) := by
  let A : Set (X × Bool) := {x | x.1 ∈ S ∧ x.2 = false}
  let B : Set (X × Bool) := {x | x.1 ∈ S ∧ x.2 = true}
  have a : A.Subsingleton := fun _ p _ q => Prod.ext (hs p.1 q.1) (p.2.trans q.2.symm)
  have b : B.Subsingleton := fun _ p _ q => Prod.ext (hs p.1 q.1) (p.2.trans q.2.symm)
  have du : Disjoint A B := Set.disjoint_left.mpr
    fun _ p q => Bool.false_ne_true (p.2.symm.trans q.2)
  have eq : pairs S = A ∪ B := by
    ext ⟨x,b⟩
    cases b <;> simp [pairs,A,B]
  have w := upper (G:=G) (k:=k) (pairs_aligned S) h
  rw [eq] at w ⊢
  exact Tree.join (.leaf a ((Below.one a _).mono (by omega)))
    (.leaf b ((Below.one b _).mono (by omega))) du w

theorem tree_cover (r : Tree G k S) : Tree (cover G) (k+1) (pairs S) := by
  obtain ⟨F,t,f⟩ := r
  induction t with
  | leaf T h => exact pair_leaf h (f _ (by simp))
  | @fork A B H J sep _ _ u v =>
    have pp : Disjoint (pairs A) (pairs B) :=
      Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp sep ha hb
    exact Tree.join (u (fun _ h => f _ (Set.mem_insert_of_mem _ (Or.inl h))))
      (v (fun _ h => f _ (Set.mem_insert_of_mem _ (Or.inr h)))) pp
      (upper (pairs_aligned (A ∪ B)) (f _ (Set.mem_insert _ _)))

theorem ordinary_upper [Fintype X] (G : SimpleGraph X) :
    mim (cover (twins G)) ≤ mim G + 1 :=
  mim_min (tree_cover (tree_twins (mim_tree G)))

end Guard
