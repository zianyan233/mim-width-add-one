import Paths

/-! Projection by strict majority. At a branching vertex, if no arm
carries a whole heavy pair, each pair must cross richly in two arms. -/
namespace Amplify
open Finset
open scoped Classical
variable {P Q : Type} {c : ℕ}

def project (A : Set (Vertex P Q c)) : Set P := {p | 2*c-1 ≤ mass A p}

theorem projected_compl (hc : 2 ≤ c) (A : Set (Vertex P Q c)) :
    project Aᶜ = (project A)ᶜ := by
  ext p
  change (2*c-1 ≤ mass Aᶜ p) ↔ ¬ (2*c-1 ≤ mass A p)
  have := mass_sum A p
  omega

theorem project_mono {A B : Set (Vertex P Q c)} (h : A ⊆ B) :
    project A ⊆ project B := by
  intro p hp
  have sub : copies A p ⊆ copies B p := fun _ hz => mem_copies.mpr (h (mem_copies.mp hz))
  exact Nat.le_trans hp (card_le_card sub)

theorem project_disjoint {A B : Set (Vertex P Q c)} (hc : 2 ≤ c) (h : Disjoint A B) :
    Disjoint (project A) (project B) := by
  have sub : A ⊆ Bᶜ := fun _ ha hb => Set.disjoint_left.mp h ha hb
  have r := project_mono sub
  rw [projected_compl hc] at r
  exact Set.disjoint_left.mpr fun _ ha hb => r ha hb

theorem mass_join {A B : Set (Vertex P Q c)} (h : Disjoint A B) (p : P) :
    mass A p + mass B p + mass (A ∪ B)ᶜ p = 4*c-3 := by
  have ee : copies (A ∪ B) p = copies A p ∪ copies B p := by
    ext x
    simp [mem_copies]
  have dd : Disjoint (copies A p) (copies B p) :=
    Finset.disjoint_left.mpr fun _ ha hb =>
      Set.disjoint_left.mp h (mem_copies.mp ha) (mem_copies.mp hb)
  have z := mass_sum (A ∪ B) p
  unfold mass at *
  rw [ee,card_union_of_disjoint dd] at z
  exact z

theorem mass_one (x : Vertex P Q c) (p : P) : mass {x} p ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have e : Sum.inl (p,a) = x := mem_copies.mp ha
  have f : Sum.inl (p,b) = x := mem_copies.mp hb
  exact (Prod.mk.inj (Sum.inl.inj (e.trans f.symm))).2

theorem project_all (hc : 2 ≤ c) : project (Set.univ : Set (Vertex P Q c)) = Set.univ := by
  ext p
  simp [project,mass,copies]
  omega

namespace Instance
variable {D : Instance P Q} {q : Q} {A B E : Set (Vertex P Q c)}

def Pair (D : Instance P Q) (S : Set P) (q : Q) (i : Bool) :=
  ∀ b, D.atPoint q (i,b) ∈ S

def Packed (D : Instance P Q) (A : Set (Vertex P Q c)) (q : Q) :=
  ∃ i, D.Pair (project A) q i

def Separates (D : Instance P Q) (S : Set P) (q : Q) :=
  ∃ i : Bool, D.Pair S q i ∧ D.Pair Sᶜ q (!i)

theorem opposite (hc : 2 ≤ c) (h : D.Packed A q) (k : D.Packed Aᶜ q) :
    D.Separates (project A) q := by
  obtain ⟨i,u⟩ := h
  obtain ⟨j,v⟩ := k
  rw [projected_compl hc] at v
  have ne : i ≠ j := by
    rintro rfl
    exact v false (u false)
  have b : j = !i := by cases i <;> cases j <;> simp_all
  exact ⟨i,u,b ▸ v⟩

theorem no_large_endpoint (hc : 2 ≤ c) (hp : ¬D.Packed A q) {j : Bool}
    (h : ¬D.Rich A q j) (b : Bool) : mass A (D.atPoint q (j,b)) < c := by
  by_contra! big
  let x := D.atPoint q (j,b)
  let y := D.atPoint q (j,!b)
  change c ≤ mass A x at big
  have ry : mass Aᶜ y < c := Nat.lt_of_not_ge fun k => h ⟨b,big,k⟩
  have mx := mass_sum A x
  have my := mass_sum A y
  have ty : 2*c-1 ≤ mass A y := by omega
  have tx : mass A x < 2*c-1 := by
    apply Nat.lt_of_not_ge
    intro k
    apply hp
    refine ⟨j,fun z => ?_⟩
    have e : z = b ∨ z = !b := by cases b <;> cases z <;> decide
    rcases e with rfl|rfl
    · exact k
    · exact ty
  refine h ⟨!b,by change c ≤ mass A y; omega,?_⟩
  rw [Bool.not_not]
  change c ≤ mass Aᶜ x
  omega

theorem two_bad_arms (hc : 2 ≤ c)
    (tot : ∀ p, mass A p + mass B p + mass E p = 4*c-3)
    (ha : ¬D.Packed A q) (hb : ¬D.Packed B q)
    {j : Bool} (x : ¬D.Rich A q j) (y : ¬D.Rich B q j) :
    D.Packed E q := by
  refine ⟨j,fun b => ?_⟩
  have t := tot (D.atPoint q (j,b))
  have u := no_large_endpoint hc ha x b
  have v := no_large_endpoint hc hb y b
  change 2*c-1 ≤ mass E (D.atPoint q (j,b))
  omega

theorem quiet_weak (h : D.Quiet A) (q : Q) : ∃ j, ¬D.Rich A q j := by
  by_contra! k
  exact rich_forces k h

theorem arm_cover (hc : 2 ≤ c)
    (tot : ∀ p, mass A p + mass B p + mass E p = 4*c-3)
    (x : D.Quiet A) (y : D.Quiet B) (z : D.Quiet E) (q : Q) :
    D.Packed A q ∨ D.Packed B q ∨ D.Packed E q := by
  by_contra! bad
  obtain ⟨i,hi⟩ := quiet_weak x q
  obtain ⟨j,hj⟩ := quiet_weak y q
  obtain ⟨k,hk⟩ := quiet_weak z q
  have tri : i = j ∨ j = k ∨ k = i := by cases i <;> cases j <;> cases k <;> decide
  rcases tri with rfl|rfl|rfl
  · exact bad.2.2 (two_bad_arms hc tot bad.1 bad.2.1 hi hj)
  · have r : ∀ p, mass B p + mass E p + mass A p = 4*c-3 := by
      intro p; have := tot p; omega
    exact bad.1 (two_bad_arms hc r bad.2.1 bad.2.2 hj hk)
  · have r : ∀ p, mass E p + mass A p + mass B p = 4*c-3 := by
      intro p; have := tot p; omega
    exact bad.2.1 (two_bad_arms hc r bad.2.2 bad.1 hk hi)

end Instance
end Amplify
