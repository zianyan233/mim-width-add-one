import Spare

/-! Linear upper bound. The base graph is a disjoint union of three
copies. Interleave the originals with their shadows only after ordering
the copies consecutively. -/
namespace Guard
open scoped Classical
variable {X : Type} {G : SimpleGraph X} {k : ℕ}

def weave (r : X → ℕ) (p : X × Bool) := 2 * r p.1 + p.2.toNat

theorem weave_inj {r : X → ℕ} (hr : Function.Injective r) :
    Function.Injective (weave r) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  suffices r x = r y ∧ s = t from Prod.ext (hr this.1) this.2
  cases s <;> cases t <;> simp [weave] at h ⊢ <;> omega

theorem weave_cut {r : X → ℕ} (hr : Function.Injective r) {A : Set (X × Bool)}
    (h : Prefix (weave r) A) : Aligned A ∧ Prefix r (base A) := by
  constructor
  · constructor
    · intro x hx
      by_contra z
      have t := h _ _ hx z
      simp [weave] at t
      omega
    · intro x y l r' u v
      have a := h _ _ l v
      have b := h _ _ r' u
      simp [weave] at a b
      apply hr; omega
  · intro x y hx hy
    have z := h (x,false) (y,false) hx hy
    simpa [weave] using z

theorem line_cover (h : Line G k) : Line (cover G) (k+1) := by
  obtain ⟨r,hr,f⟩ := h
  refine ⟨weave r, weave_inj hr,fun A hA => ?_⟩
  obtain ⟨z,u⟩ := weave_cut hr hA
  exact upper z (f _ u)

abbrev Triple (X : Type) := X × Fin 3

def copies (G : SimpleGraph X) : SimpleGraph (Triple X) where
  Adj a b := a.2 = b.2 ∧ G.Adj a.1 b.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def stack (r : X → ℕ) (B : ℕ) (p : Triple X) := p.2.val * B + r p.1

theorem stack_lt {r : X → ℕ} {B : ℕ} (s : ∀ x, r x < B) (x y : Triple X)
    (e : x.2 < y.2) : stack r B x < stack r B y := by
  have z := Nat.mul_le_mul_right B (show x.2.val + 1 ≤ y.2.val from e)
  rw [Nat.add_mul,one_mul] at z
  have := s x.1
  unfold stack
  omega

theorem stack_inj {r : X → ℕ} {B : ℕ} (s : ∀ x, r x < B) (hr : Function.Injective r) :
    Function.Injective (stack r B) := by
  intro x y h
  rcases lt_trichotomy x.2 y.2 with l|l|l
  · exact ((stack_lt s _ _ l).ne h).elim
  · apply Prod.ext _ l
    unfold stack at h
    rw [l] at h
    exact hr (Nat.add_left_cancel h)
  · exact ((stack_lt s _ _ l).ne h.symm).elim

theorem stack_cut {r : X → ℕ} {B : ℕ} (s : ∀ x, r x < B)
    (f : ∀ A, Prefix r A → Below G A k) {A : Set (Triple X)}
    (h : Prefix (stack r B) A) : Below (copies G) A k := by
  intro I _ a b m
  by_cases p : 0 < Fintype.card I
  · obtain ⟨w⟩ := Fintype.card_pos_iff.mp p
    have same : ∀ i j, (a i).2 ≤ (b j).2 := by
      intro i j
      by_contra! rev
      exact (h _ _ (m.left i) (m.right j)).not_ge (stack_lt s _ _ rev).le
    have eq : ∀ i, (a i).2 = (b i).2 := fun i => (m.edge i).1
    have all : ∀ i, (a i).2 = (a w).2 :=
      fun i => le_antisymm ((same i w).trans_eq (eq w).symm)
        ((same w i).trans_eq (eq i).symm)
    let U : Set X := {x | (x,(a w).2) ∈ A}
    have pu : Prefix r U := by
      intro x y hx hy
      have z := h (x,(a w).2) (y,(a w).2) hx hy
      simpa [stack] using z
    apply f U pu I (fun i => (a i).1) (fun i => (b i).1)
    constructor
    · intro i
      change ((a i).1,(a w).2) ∈ A
      rw [← all i]
      exact m.left i
    · intro i
      change ((b i).1,(a w).2) ∉ A
      rw [← all i,eq i]
      exact m.right i
    · exact fun i => (m.edge i).2
    · intro i j ne e
      exact m.absent i j ne ⟨(all i).trans ((all j).symm.trans (eq j)),e⟩
  omega

theorem line_copies [Fintype X] (h : Line G k) : Line (copies G) k := by
  obtain ⟨r,hr,f⟩ := h
  let B := Finset.univ.sup r + 1
  have s : ∀ x, r x < B :=
    fun x => Nat.lt_succ_of_le (Finset.le_sup (f:=r) (Finset.mem_univ x))
  exact ⟨stack r B,stack_inj s hr,fun _ p => stack_cut s f p⟩

end Guard
