import Paths

/-! In a cut splitting at most one clone block, any crossing induced matching
of size at least three uses a single gadget. Each wire is used at most once. -/
namespace Amplify
open Finset
open scoped Classical
variable {P Q I : Type} {c : ℕ}

theorem third [Fintype I] (h : 2 < Fintype.card I) (i j : I) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  have sm : ({i,j} : Finset I).card < (univ : Finset I).card := by
    rw [card_univ]
    exact lt_of_le_of_lt (by simpa using card_insert_le i ({j} : Finset I)) h
  obtain ⟨k,_,hne⟩ := exists_mem_notMem_of_card_lt_card sm
  exact ⟨k,by simpa using hne⟩

namespace Instance
variable {D : Instance P Q} {A : Set (Vertex P Q c)} {a b : I → Vertex P Q c}
variable {i j : I} {u : I → Port Q c} {g : Gadget Q c}

def Split (D : Instance P Q) (A : Set (Vertex P Q c)) (z : Clone P c) :=
  ∃ x y, x ∈ A ∧ y ∉ A ∧ D.owner x = z ∧ D.owner y = z

def Loose (D : Instance P Q) (A : Set (Vertex P Q c)) :=
  ∀ z w, D.Split A z → D.Split A w → z = w

theorem Split.rev {z : Clone P c} (h : D.Split Aᶜ z) : D.Split A z := by
  obtain ⟨x,y,hx,hy,ex,ey⟩ := h
  exact ⟨y,x,by simpa using hy,hx,ey,ex⟩

theorem Loose.flip (h : D.Loose A) : D.Loose Aᶜ :=
  fun x y s t => h x y s.rev t.rev

theorem CutMatching.terminal {z : Clone P c} (m : D.CutMatching A a b)
    (hi : a i = .inl z) : D.Split A z := by
  refine ⟨_,_,m.left i,m.right i,by rw [hi]; rfl,?_⟩
  have v := m.linked i
  rw [hi] at v
  rcases e : b i with (w|w)
  · rw [e] at v
    exact False.elim v
  · rw [e] at v
    exact Eq.symm v

theorem CutMatching.right_terminal {z : Clone P c} (m : D.CutMatching A a b)
    (hi : b i = .inl z) : D.Split A z :=
  (m.flip.terminal hi).rev

theorem CutMatching.orient (m : D.CutMatching A a b) (h : D.Loose A) :
    (∀ i, ∃ p, a i = .inr p) ∨ (∀ i, ∃ p, b i = .inr p) := by
  by_cases t : ∀ i, ∃ p, a i = .inr p
  · exact Or.inl t
  push Not at t
  obtain ⟨i,hi⟩ := t
  right
  intro j
  rcases e : a i with (z|p)
  · rcases f : b j with (w|p)
    · have eq := h z w (m.terminal e) (m.right_terminal f)
      have clash : a i = b j := by rw [e,f,eq]
      exact (m.right j (clash ▸ m.left i)).elim
    · exact ⟨_,rfl⟩
  · exact (hi _ e).elim

theorem CutMatching.only_one {z w : Clone P c} (m : D.CutMatching A a b)
    (h : D.Loose A) (hi : b i = .inl z) (hj : b j = .inl w) : i = j := by
  apply m.flip.inj
  rw [hi,hj,h z w (m.right_terminal hi) (m.right_terminal hj)]

theorem CutMatching.another [Fintype I] (m : D.CutMatching A a b)
    (h : D.Loose A) (big : 2 < Fintype.card I) (i : I) :
    ∃ j, j ≠ i ∧ ∃ p, b j = .inr p := by
  obtain ⟨j,ji,_⟩ := third big i i
  rcases e : b j with (z|p)
  · obtain ⟨k,ki,kj⟩ := third big i j
    rcases f : b k with (w|r)
    · exact (kj (m.only_one h f e)).elim
    · exact ⟨k,ki,_,f⟩
  · exact ⟨j,ji,_,e⟩

theorem CutMatching.monoport (m : D.CutMatching A a b) (hu : ∀ i, a i = .inr (u i))
    {v : Port Q c} (hv : b j = .inr v) (ne : i ≠ j) : (u i).1 = v.1 := by
  by_contra diff
  apply m.cross i j ne
  rw [hu,hv]
  exact Or.inl diff

theorem CutMatching.unique [Fintype I] (m : D.CutMatching A a b)
    (h : D.Loose A) (big : 2 < Fintype.card I) (hu : ∀ i, a i = .inr (u i)) :
    ∃ g, (∀ i, (u i).1 = g) ∧ ∀ j (v : Port Q c), b j = .inr v → v.1 = g := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨j,_,p,ej⟩ := m.another h big i
  have r : ∀ k (v : Port Q c), b k = .inr v → v.1 = p.1 := by
    intro k v ev
    obtain ⟨w,wi,wj⟩ := third big k j
    exact (m.monoport hu ev wi).symm.trans (m.monoport hu ej wj)
  refine ⟨p.1,fun k => ?_,r⟩
  obtain ⟨t,nt,v,ev⟩ := m.another h big k
  exact (m.monoport hu ev nt.symm).trans (r _ _ ev)

theorem CutMatching.used (m : D.CutMatching A a b)
    (hu : ∀ i, a i = .inr (u i)) (hg : ∀ i, (u i).1 = g)
    (hv : ∀ j (v : Port Q c), b j = .inr v → v.1 = g) (i : I) :
    D.OnWire g (u i).2.1 (a i) ∧ D.OnWire g (u i).2.1 (b i) := by
  constructor
  · rw [hu]
    exact ⟨hg i,rfl⟩
  have w := m.linked i
  rw [hu] at w
  rcases e : b i with (z|v)
  · rw [e] at w
    refine ⟨(u i).2.2,?_⟩
    rw [← hg i]
    exact w
  · rw [e] at w
    exact ⟨hv i v e,((w.resolve_left (not_not.mpr ((hg i).trans (hv i v e).symm))).1).symm⟩

theorem CutMatching.parallel (m : D.CutMatching A a b)
    (hu : ∀ i, a i = .inr (u i)) (hg : ∀ i, (u i).1 = g) (ne : i ≠ j)
    (same : (u i).2.1 = (u j).2.1) {v : Port Q c} (ev : b i = .inr v) :
    False := by
  have side : (u j).1 = v.1 := m.monoport hu ev ne.symm
  have connected := m.linked i
  rw [hu,ev] at connected
  have incompatible := m.cross j i ne.symm
  rw [hu,ev] at incompatible
  have port : u j ≠ v := by
    intro eq
    have k := m.left j
    rw [hu,eq,← ev] at k
    exact m.right i k
  have unique : (u i).1 = v.1 := by
    exact ((hg i).trans (hg j).symm).trans side
  have wire : (u i).2.1 = v.2.1 := (connected.resolve_left (not_not.mpr unique)).1
  have bit : (u j).2.2 = v.2.2 := by
    by_contra diff
    exact incompatible (Or.inr ⟨same.symm.trans wire,diff⟩)
  exact port (Prod.ext side (Prod.ext (same.symm.trans wire) bit))

theorem CutMatching.wires (m : D.CutMatching A a b) (h : D.Loose A)
    (hu : ∀ i, a i = .inr (u i)) (hg : ∀ i, (u i).1 = g) :
    Function.Injective (fun i => (u i).2.1) := by
  intro i j e
  by_contra ne
  rcases fi : b i with (z|v)
  · rcases fj : b j with (w|k)
    · exact ne (m.only_one h fi fj)
    · exact m.parallel hu hg (Ne.symm ne) e.symm fj
  · exact m.parallel hu hg ne e fi

end Instance
end Amplify
