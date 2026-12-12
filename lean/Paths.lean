import Construction

/-! A quartet whose two sides both split richly gives an induced matching
of size twice the threshold, including the non-crossing-edge test. -/
namespace Amplify
open Finset
open scoped Classical

variable {P Q : Type} {c : ℕ}

noncomputable def copies (A : Set (Vertex P Q c)) (p : P) : Finset (Cloud c) :=
  univ.filter (fun x => Sum.inl (p,x) ∈ A)

noncomputable def mass (A : Set (Vertex P Q c)) (p : P) := (copies A p).card

theorem mem_copies {A : Set (Vertex P Q c)} {p : P} {x : Cloud c} :
    x ∈ copies A p ↔ Sum.inl (p,x) ∈ A := by simp [copies]

theorem mass_sum (A : Set (Vertex P Q c)) (p : P) :
    mass A p + mass Aᶜ p = 4*c-3 := by
  have r : copies Aᶜ p = (univ : Finset (Cloud c)).filter (fun x => Sum.inl (p,x) ∉ A) := by
    ext x
    simp [mem_copies]
  unfold mass
  rw [r]
  unfold copies
  rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem enough {A : Set (Vertex P Q c)} {p : P} (h : c ≤ mass A p) :
    ∃ s : Choice c, ∀ i : Fin c, Sum.inl (p,pick s i) ∈ A := by
  obtain ⟨t,st,ht⟩ := exists_subset_card_eq (s:=copies A p) h
  exact ⟨⟨t,ht⟩, fun i => mem_copies.mp (st (pick_mem _ i))⟩

namespace Instance
variable {D : Instance P Q} {A : Set (Vertex P Q c)} {q : Q}
variable {g : Gadget Q c} {e f : Wire c} {x y : Vertex P Q c}

/-- The four vertices on a private wire inside a specified gadget. -/
def OnWire (D : Instance P Q) (g : Gadget Q c) (e : Wire c) : Vertex P Q c → Prop
  | .inl z => ∃ b, z = D.terminal g e b
  | .inr (h,f,_) => h = g ∧ f = e

theorem OnWire.owner (h : D.OnWire g e x) :
    ∃ b, D.owner x = D.terminal g e b := by
  rcases x with (z|⟨k,w,b⟩)
  · exact h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨b,rfl⟩

theorem OnWire.noedge (hx : D.OnWire g e x) (hy : D.OnWire g f y)
    (ne : e ≠ f) : ¬D.Adj x y := by
  rcases x with (z|⟨k,w,b⟩) <;> rcases y with (u|⟨l,r,d⟩)
  · exact id
  · obtain ⟨b,rfl⟩ := hx
    obtain ⟨rfl,rfl⟩ := hy
    intro h
    exact ne (D.terminal_inj h).1
  · obtain ⟨d,rfl⟩ := hy
    obtain ⟨rfl,rfl⟩ := hx
    intro h
    exact ne (D.terminal_inj h).1.symm
  · obtain ⟨rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl⟩ := hy
    simp [Adj,ne]

theorem wire_hit {b d : Bool} (ne : b ≠ d)
    (hx : Sum.inl (D.terminal g e b) ∈ A)
    (hy : Sum.inl (D.terminal g e d) ∉ A) :
    ∃ x y, x ∈ A ∧ y ∉ A ∧ D.Adj x y ∧ D.OnWire g e x ∧ D.OnWire g e y := by
  by_cases h : Sum.inr (g,e,b) ∈ A
  · by_cases k : Sum.inr (g,e,d) ∈ A
    · exact ⟨_,_,k,hy,rfl,⟨rfl,rfl⟩,⟨d,rfl⟩⟩
    · exact ⟨_,_,h,k,Or.inr ⟨rfl,ne⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  · exact ⟨_,_,hx,h,rfl,⟨b,rfl⟩,⟨rfl,rfl⟩⟩

def Rich (D : Instance P Q) (A : Set (Vertex P Q c)) (q : Q) (j : Bool) :=
  ∃ b : Bool, c ≤ mass A (D.atPoint q (j,b)) ∧ c ≤ mass Aᶜ (D.atPoint q (j,!b))

theorem rich_gadget (h : ∀ j, D.Rich A q j) :
    ∃ g : Gadget Q c, ∀ e : Wire c,
      ∃ x y, x ∈ A ∧ y ∉ A ∧ D.Adj x y ∧ D.OnWire g e x ∧ D.OnWire g e y := by
  choose b hb₁ hb₂ using h
  choose L hL using fun j => enough (hb₁ j)
  choose R hR using fun j => enough (hb₂ j)
  let g : Gadget Q c := (q,fun u => if u.2 = b u.1 then L u.1 else R u.1)
  refine ⟨g,fun e => wire_hit (b:=b e.1) (d:=!(b e.1)) (by simp) ?_ ?_⟩
  · simpa [terminal,g] using hL e.1 e.2
  · change Sum.inl (D.terminal g e (!(b e.1))) ∈ Aᶜ
    simpa [terminal,g] using hR e.1 e.2

theorem rich_forces (h : ∀ j, D.Rich A q j) : ¬D.Quiet A := by
  obtain ⟨g,k⟩ := rich_gadget h
  choose a b ha hb hit wa wb using k
  intro small
  exact small ⟨a,b,⟨⟨ha,hb,hit,fun i j => (wa i).noedge (wb j)⟩,
    fun i j => (wa i).noedge (wa j), fun i j => (wb i).noedge (wb j)⟩⟩

end Instance
end Amplify
