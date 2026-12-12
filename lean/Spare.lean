import GuardCut

/-! An extra unused original on either side lets the original cut recover
a unit of lost width, regardless of where the shadows have been placed. -/
namespace Guard
open scoped Classical
variable {X I : Type} {G : SimpleGraph X} {k : ℕ} {A : Set (X × Bool)}
variable {a b : I → X}

def Free (A : Set (X × Bool)) (a : I → X) := ∃ x ∈ base A, ∀ i, x ≠ a i

def Intact (A : Set (X × Bool)) := ∃ x, (x,false) ∈ A ∧ (x,true) ∈ A

def addOne (a : I → X) (x : X) : Option I → X
  | none => x
  | some i => a i

theorem more {x : X} (h : Function.Injective a) (e : ∀ i, x ≠ a i) :
    Function.Injective (addOne a x) := by
  rintro (_|i) (_|j) eq
  · rfl
  · exact (e _ eq).elim
  · exact (e _ (Eq.symm eq)).elim
  · exact congrArg some (h eq)

theorem private_bound [Fintype I] (h : Below (cover G) A (k+1))
    (m : Cross G (base A) a b) (sp : Free A a) (bad : ¬Intact A) :
    Fintype.card I ≤ k := by
  obtain ⟨x,hx,e⟩ := sp
  let u := addOne a x
  have side : ∀ i, (u i,false) ∈ A := by
    rintro (_|i)
    · exact hx
    · exact m.left i
  have match' : Cross (cover G) A (fun i => (u i,false)) (fun i => (u i,true)) :=
    ⟨side,fun i ht => bad ⟨u i,side i,ht⟩,fun _ => rfl,
      fun i j ne eq => ne (more m.inj e eq)⟩
  simpa using h _ _ _ match'

def extra (a : I → X) (x : X) : Option I → X × Bool
  | none => (x,true)
  | some i => (a i,false)

theorem intact_bound [Fintype I] (h : Below (cover G) A (k+1))
    (m : Cross G (base A) a b) (la : Intact A) (rb : Intact Aᶜ) :
    Fintype.card I ≤ k := by
  obtain ⟨x,hx,sx⟩ := la
  obtain ⟨y,hy,sy⟩ := rb
  have match' : Cross (cover G) A (extra a x) (extra b y) := by
    constructor
    · rintro (_|i)
      · exact sx
      · exact m.left i
    · rintro (_|i)
      · exact sy
      · exact m.right i
    · rintro (_|i)
      · change x ≠ y
        rintro rfl
        exact hy hx
      · exact m.edge i
    · rintro (_|i) (_|j) ne e
      · exact ne rfl
      · change x = b j at e
        exact m.right j (show (b j,false) ∈ A from e ▸ hx)
      · change a i = y at e
        exact hy (show (y,false) ∈ A from e ▸ (show (a i,false) ∈ A from m.left i))
      · exact m.absent i j (fun v => ne (congrArg some v)) e
  simpa using h _ _ _ match'

theorem strip [Fintype I] (h : Below (cover G) A (k+1))
    (m : Cross G (base A) a b) (p : Free A a) (q : Free Aᶜ b) :
    Fintype.card I ≤ k := by
  by_cases x : Intact A
  · by_cases y : Intact Aᶜ
    · exact intact_bound h m x y
    · exact private_bound h.flip m.flip q y
  · exact private_bound h m p x

theorem mimLo [Fintype X] [Nonempty X] (G : SimpleGraph X) : 1 ≤ mim (cover G) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact mim_pos (x:=(x,false)) (y:=(x,true)) rfl

theorem lmimLo [Fintype X] [Nonempty X] (G : SimpleGraph X) : 1 ≤ lmim (cover G) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact lmim_pos (x:=(x,false)) (y:=(x,true)) rfl

end Guard
