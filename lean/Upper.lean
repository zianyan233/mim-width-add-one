import Concentration
import Mathlib.Data.Fintype.EquivFin

/-! The layout for a satisfying point order. Sort by point, then cloud
copy, then a distinct arbitrary tie index. All split clone blocks, including
the one containing the boundary terminal itself, are covered by this proof. -/
namespace Amplify.Instance
open scoped Classical
variable {P Q I : Type} {c : ℕ}
variable {D : Instance P Q} {A : Set (Vertex P Q c)} {a b : I → Vertex P Q c}
variable {e f : Wire c} {g : Gadget Q c}

def Active (D : Instance P Q) (A : Set (Vertex P Q c)) (g : Gadget Q c) (e : Wire c) :=
  ∃ x y, x ∈ A ∧ y ∉ A ∧ D.OnWire g e x ∧ D.OnWire g e y

def Focused (D : Instance P Q) (A : Set (Vertex P Q c)) :=
  ∀ g e f, D.Active A g e → D.Active A g f → e.1 = f.1

theorem Active.rev (h : D.Active Aᶜ g e) : D.Active A g e := by
  obtain ⟨x,y,l,r,u,v⟩ := h
  exact ⟨y,x,by simpa using r,l,v,u⟩

theorem Focused.flip (h : D.Focused A) : D.Focused Aᶜ :=
  fun g e f u v => h g e f u.rev v.rev

theorem CutMatching.bound [Fintype I] (m : D.CutMatching A a b)
    (h : D.Loose A) (big : 2 < Fintype.card I) (focus : D.Focused A)
    {u : I → Port Q c} (hu : ∀ i, a i = .inr (u i)) : Fintype.card I ≤ c := by
  obtain ⟨k,hk,hv⟩ := m.unique h big hu
  have hit : ∀ i, D.Active A k (u i).2.1 := fun i =>
    ⟨_,_,m.left i,m.right i,m.used hu hk hv i⟩
  have inj : Function.Injective (fun i => (u i).2.1.2) := by
    intro i j eq
    exact m.wires h hu hk (Prod.ext (focus _ _ _ (hit i) (hit j)) eq)
  simpa using Fintype.card_le_of_injective _ inj

theorem small_of_two (hc : 2 ≤ c) (h : D.Loose A) (foc : D.Focused A) :
    D.Small A := by
  intro I _ a b m
  by_cases big : 2 < Fintype.card I
  · rcases m.orient h with z|z
    · choose u hu using z
      exact m.bound h big foc hu
    · choose u hu using z
      exact m.flip.bound h.flip big foc.flip hu
  omega

theorem singleton (hc : 2 ≤ c) (v : Vertex P Q c) :
    D.Small {v} := by
  intro I _ a b m
  by_contra! diff
  obtain ⟨i,_,j,_,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset I).card by rw [Finset.card_univ]; omega)
  exact ne (m.inj ((Set.mem_singleton_iff.mp (m.left i)).trans
    (Set.mem_singleton_iff.mp (m.left j)).symm))

def Ordered (D : Instance P Q) (r : P → ℕ) :=
  Function.Injective r ∧ ∀ q, ∃ i, ∀ b d, r (D.atPoint q (i,b)) < r (D.atPoint q (!i,d))

def key (r : P → ℕ) (x : Clone P c) : ℕ ×ₗ Cloud c := toLex (r x.1,x.2)

theorem key_inj {r : P → ℕ} (hr : Function.Injective r) :
    Function.Injective (key (c:=c) r) := by
  intro x y eq
  have p := Prod.mk.inj (toLex.injective eq)
  exact Prod.ext (hr p.1) p.2

def Respects (D : Instance P Q) (A : Set (Vertex P Q c)) (r : P → ℕ) :=
  ∀ x y, x ∈ A → y ∉ A → key r (D.owner x) ≤ key r (D.owner y)

variable {r : P → ℕ}

theorem Respects.loose (h : D.Respects A r) (hr : Function.Injective r) : D.Loose A := by
  rintro z w ⟨x,y,l,m,n,p⟩ ⟨u,v,i,j,k,t⟩
  have a := h x v l j
  have b := h u y i m
  rw [n,t] at a
  rw [k,p] at b
  exact key_inj hr (le_antisymm a b)

theorem Respects.sep (h : D.Respects A r) (a : D.Active A g e) (b : D.Active A g f) :
    ∃ z w, r (D.atPoint g.1 (e.1,z)) ≤ r (D.atPoint g.1 (f.1,w)) := by
  obtain ⟨x,_,hx,_,ux,_⟩ := a
  obtain ⟨_,y,_,hy,_,uy⟩ := b
  obtain ⟨z,hz⟩ := ux.owner
  obtain ⟨w,hw⟩ := uy.owner
  have t := h x y hx hy
  rw [hz,hw] at t
  exact ⟨z,w,(Prod.Lex.le_iff'.mp t).1⟩

theorem Respects.focused (h : D.Respects A r) (hr : D.Ordered r) : D.Focused A := by
  intro g e f a b
  by_contra ne
  obtain ⟨i,cmp⟩ := hr.2 g.1
  have tr : (e.1 = i ∧ f.1 = !i) ∨ (f.1 = i ∧ e.1 = !i) := by
    generalize e.1 = s, f.1 = t at ne ⊢
    cases s <;> cases t <;> cases i <;> simp_all
  rcases tr with ⟨l,m⟩ | ⟨l,m⟩
  · obtain ⟨z,w,le⟩ := h.sep b a
    rw [m,l] at le
    exact (cmp w z).not_ge le
  · obtain ⟨z,w,le⟩ := h.sep a b
    rw [m,l] at le
    exact (cmp w z).not_ge le

def Prefix {V R : Type} [LinearOrder R] (s : V → R) (A : Set V) :=
  ∀ x y, x ∈ A → y ∉ A → s x < s y

def layout (D : Instance P Q) (r : P → ℕ) (tie : Vertex P Q c → ℕ)
    (x : Vertex P Q c) : (ℕ ×ₗ Cloud c) ×ₗ ℕ :=
  toLex (key r (D.owner x),tie x)

theorem layout_inj {tie : Vertex P Q c → ℕ} (ht : Function.Injective tie) :
    Function.Injective (D.layout r tie) := by
  intro x y h
  exact ht (Prod.mk.inj (toLex.injective h)).2

theorem layout_bound (hc : 2 ≤ c) (hr : D.Ordered r)
    {tie : Vertex P Q c → ℕ} (cut : Prefix (D.layout r tie) A) : D.Small A := by
  have h : D.Respects A r := fun x y hx hy =>
    (Prod.Lex.le_iff'.mp (cut x y hx hy).le).1
  intro J _ f g mat
  exact small_of_two hc (h.loose hr.1) (h.focused hr) f g mat

def LinearLow (D : Instance P Q) (c : ℕ) :=
  ∃ f : Vertex P Q c → (ℕ ×ₗ Cloud c) ×ₗ ℕ, Function.Injective f ∧
    (∀ A, Prefix f A → D.Small A) ∧ (∀ v : Vertex P Q c, D.Small {v})

theorem forward [Fintype P] [Fintype Q] (hc : 2 ≤ c) (hr : D.Ordered r) :
    D.LinearLow c := by
  let tie := Fintype.equivFin (Vertex P Q c)
  exact ⟨D.layout r (fun x => (tie x).val),layout_inj
    (fun _ _ e => tie.injective (Fin.ext e)),fun _ cut => layout_bound hc hr cut,
    fun v => singleton hc v⟩

end Amplify.Instance
