import Frame

/-! Clique of private shadows. At fully paired cuts and at prefixes
through a single pair, the shadows cost at most one. -/
namespace Guard
open scoped Classical
variable {X I : Type} {G : SimpleGraph X} {k : ℕ}

/-- False means an original vertex, true its private shadow. -/
def coveredAdj (G : SimpleGraph X) : X × Bool → X × Bool → Prop
  | (x,false),(y,false) => G.Adj x y
  | (x,true),(y,true) => x ≠ y
  | (x,_),(y,_) => x = y

def cover (G : SimpleGraph X) : SimpleGraph (X × Bool) where
  Adj := coveredAdj G
  symm := ⟨by
    rintro ⟨x,(_|_)⟩ ⟨y,(_|_)⟩ h
    · exact G.symm.symm _ _ h
    · exact Eq.symm h
    · exact Eq.symm h
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro ⟨x,(_|_)⟩
    · exact G.loopless.irrefl x
    · exact fun f => f rfl⟩

def base (A : Set (X × Bool)) : Set X := {x | (x,false) ∈ A}
def pairs (U : Set X) : Set (X × Bool) := {x | x.1 ∈ U}

structure Aligned (A : Set (X × Bool)) : Prop where
  forward : ∀ x, (x,true) ∈ A → (x,false) ∈ A
  split : ∀ x y, (x,false) ∈ A → (y,false) ∈ A → (x,true) ∉ A → (y,true) ∉ A → x = y

theorem pairs_aligned (U : Set X) : Aligned (pairs U) :=
  ⟨fun _ h => h,fun _ _ h _ k _ => (k h).elim⟩

variable {A : Set (X × Bool)} {a b : I → X × Bool}

theorem Cohere (h : Aligned A) {x y : X × Bool}
    (l : x ∈ A) (r : y ∉ A) (e : (cover G).Adj x y) (z : y.2 = false) :
    x.2 = false := by
  rcases x with ⟨s,(_|_)⟩
  · rfl
  rcases y with ⟨t,(_|_)⟩
  · have e' : s = t := e
    subst t
    exact (r (h.forward _ l)).elim
  · contradiction

theorem forbidLeft (m : Cross (cover G) A a b) {i j : I} (ne : i ≠ j)
    (hj : (b j).2 ≠ false) : (a i).2 = false := by
  by_contra hi
  apply m.absent _ _ ne
  have l := m.left i
  have r := m.right j
  generalize a i = x at l hi ⊢
  generalize b j = y at r hj ⊢
  rcases x with ⟨s,(_|_)⟩ <;> rcases y with ⟨t,(_|_)⟩ <;> try contradiction
  change s ≠ t
  rintro rfl
  exact r l

theorem split_orig (m : Cross (cover G) A a b) {i : I} (e : (a i).2 = false)
    (h : (b i).2 ≠ false) : (a i).1 = (b i).1 ∧
    ((a i).1,false) ∈ A ∧ ((a i).1,true) ∉ A := by
  have l := m.left i
  have r := m.right i
  have p := m.edge i
  generalize a i = x at l e p ⊢
  generalize b i = y at r h p ⊢
  rcases x with ⟨s,(_|_)⟩ <;> rcases y with ⟨t,(_|_)⟩ <;> try contradiction
  have eq : s = t := p
  subst t
  exact ⟨rfl,l,r⟩

theorem one_shadow (h : Aligned A) (m : Cross (cover G) A a b)
    {i j : I} (hi : (b i).2 ≠ false) (hj : (b j).2 ≠ false) : i = j := by
  by_contra ne
  have l := forbidLeft m ne hj
  have r := forbidLeft m (Ne.symm ne) hi
  obtain ⟨_,a₁,a₂⟩ := split_orig m l hi
  obtain ⟨_,b₁,b₂⟩ := split_orig m r hj
  exact ne (m.inj (Prod.ext (h.split _ _ a₁ b₁ a₂ b₂) (l.trans r.symm)))

theorem base_cross (h : Aligned A) (m : Cross (cover G) A a b) :
    Cross G (base A) (fun i : {i // (b i).2 = false} => (a i.val).1)
      (fun i => (b i.val).1) := by
  have ha : ∀ i : {i // (b i).2 = false}, a i.val = ((a i.val).1,false) :=
    fun i => Prod.ext rfl (Cohere h (m.left i.val) (m.right i.val) (m.edge i.val) i.prop)
  have hb : ∀ i : {i // (b i).2 = false}, b i.val = ((b i.val).1,false) :=
    fun i => Prod.ext rfl i.prop
  constructor
  · intro i
    have e := m.left i.val
    rw [ha i] at e
    exact e
  · intro i
    have e := m.right i.val
    rw [hb i] at e
    exact e
  · intro i
    have e := m.edge i.val
    rw [ha i,hb i] at e
    exact e
  · intro i j ne
    have e := m.absent i.val j.val (fun eq => ne (Subtype.ext eq))
    rw [ha i,hb j] at e
    exact e

theorem upper (h : Aligned A) (r : Below G (base A) k) : Below (cover G) A (k+1) := by
  intro I _ a b m
  let T := fun i => (b i).2 = false
  have fst : Fintype.card {i // T i} ≤ k := r _ _ _ (base_cross h m)
  have snd : Fintype.card {i // ¬T i} ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun i j => Subtype.ext (one_shadow h m i.prop j.prop)
  rw [Fintype.card_subtype_compl] at snd
  omega

end Guard
