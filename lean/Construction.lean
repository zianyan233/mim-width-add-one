import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Prod.Lex
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! A quartet consists of roles (side, end). The copies selected for each
role in one gadget are a c-element subset, in increasing order. -/
namespace Amplify
abbrev Role := Bool × Bool

structure Instance (P Q : Type) where
  atPoint : Q → Role → P
  distinct : ∀ q, Function.Injective (atPoint q)

abbrev Cloud (c : ℕ) := Fin (4*c-3)
abbrev Choice (c : ℕ) := {s : Finset (Cloud c) // s.card = c}
abbrev Clone (P : Type) (c : ℕ) := P × Cloud c
abbrev Wire (c : ℕ) := Bool × Fin c
abbrev Gadget (Q : Type) (c : ℕ) := Q × (Role → Choice c)
abbrev Port (Q : Type) (c : ℕ) := Gadget Q c × Wire c × Bool
abbrev Vertex (P Q : Type) (c : ℕ) := Clone P c ⊕ Port Q c

variable {P Q I : Type} {c : ℕ}

def pick (s : Choice c) (i : Fin c) : Cloud c := s.1.orderEmbOfFin s.2 i

theorem pick_mem (s : Choice c) (i : Fin c) : pick s i ∈ s.1 :=
  s.1.orderEmbOfFin_mem s.2 i

theorem pick_inj (s : Choice c) : Function.Injective (pick s) :=
  (s.1.orderEmbOfFin s.2).injective

namespace Instance
variable (D : Instance P Q)

def terminal (g : Gadget Q c) (e : Wire c) (b : Bool) : Clone P c :=
  (D.atPoint g.1 (e.1,b), pick (g.2 (e.1,b)) e.2)

theorem terminal_inj {g : Gadget Q c} {e f : Wire c} {b d : Bool}
    (h : D.terminal g e b = D.terminal g f d) : e = f ∧ b = d := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  obtain ⟨hs,hz⟩ := Prod.mk.inj (D.distinct _ ha)
  subst d
  apply And.intro _ rfl
  apply Prod.ext hs
  rw [hs] at hb
  exact pick_inj _ hb

def owner : Vertex P Q c → Clone P c
  | .inl a => a
  | .inr (g,e,b) => D.terminal g e b

def Adj : Vertex P Q c → Vertex P Q c → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr (g,e,b) => a = D.terminal g e b
  | .inr (g,e,b), .inl a => a = D.terminal g e b
  | .inr (g,e,b), .inr (h,f,d) => g ≠ h ∨ (e = f ∧ b ≠ d)

theorem adj_symm {x y : Vertex P Q c} (h : D.Adj x y) : D.Adj y x := by
  cases x <;> cases y <;> try exact h
  exact h.imp Ne.symm (fun z => ⟨z.1.symm,Ne.symm z.2⟩)

theorem adj_irrefl (x : Vertex P Q c) : ¬D.Adj x x := by
  rcases x with (x|⟨g,e,b⟩) <;> simp [Adj]

def graph (c : ℕ) : SimpleGraph (Vertex P Q c) where
  Adj := D.Adj
  symm := ⟨fun _ _ => D.adj_symm⟩
  loopless := ⟨D.adj_irrefl⟩

/-- A crossing induced matching. The four predicates force each endpoint
map to be injective. Edges inside either shore are ignored here. -/
structure CutMatching (A : Set (Vertex P Q c)) (a b : I → Vertex P Q c) : Prop where
  left : ∀ i, a i ∈ A
  right : ∀ i, b i ∉ A
  linked : ∀ i, D.Adj (a i) (b i)
  cross : ∀ i j, i ≠ j → ¬D.Adj (a i) (b j)

variable {D} {A : Set (Vertex P Q c)} {a b : I → Vertex P Q c}

theorem CutMatching.flip (h : D.CutMatching A a b) : D.CutMatching Aᶜ b a :=
  ⟨h.right,fun i hn => hn (h.left i),fun i => D.adj_symm (h.linked i),
    fun i j ne z => h.cross j i ne.symm (D.adj_symm z)⟩

theorem CutMatching.inj (h : D.CutMatching A a b) : Function.Injective a := by
  intro i j eq
  by_contra ne
  exact h.cross i j ne (eq.symm ▸ h.linked j)

/-- A crossing matching that is induced even before the cut. -/
structure Strong (D : Instance P Q) (A : Set (Vertex P Q c))
    (a b : I → Vertex P Q c) : Prop extends D.CutMatching A a b where
  sameLeft : ∀ i j, i ≠ j → ¬D.Adj (a i) (a j)
  sameRight : ∀ i j, i ≠ j → ¬D.Adj (b i) (b j)

theorem Strong.flip (h : D.Strong A a b) : D.Strong Aᶜ b a :=
  ⟨h.toCutMatching.flip,h.sameRight,h.sameLeft⟩

def Small (D : Instance P Q) (A : Set (Vertex P Q c)) :=
  ∀ {I : Type} [Fintype I] (a b : I → Vertex P Q c), D.CutMatching A a b → Fintype.card I ≤ c

def Quiet (D : Instance P Q) (A : Set (Vertex P Q c)) :=
  ¬ ∃ a b : Wire c → Vertex P Q c, D.Strong A a b

theorem Quiet.flip (h : D.Quiet A) : D.Quiet Aᶜ := by
  rintro ⟨a,b,m⟩
  exact h ⟨b,a,by simpa using m.flip⟩

end Instance
end Amplify
