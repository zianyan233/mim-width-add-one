import LinearUp

/-! Choose a copy containing neither extreme original. Every nontrivial
prefix within that copy lifts with a spare original on each side. -/
namespace Guard
open scoped Classical
variable {X : Type} {G : SimpleGraph X} {k : ℕ}

def member (d : Fin 3) (u : X) : Triple X × Bool := ((u,d),false)

theorem spare_layer (p q : Fin 3) : ∃ j : Fin 3, p ≠ j ∧ q ≠ j := by
  have h : ∀ u v : Fin 3, ∃ j : Fin 3, u ≠ j ∧ v ≠ j := by decide
  exact h p q

theorem lower_line [Fintype X] [Nonempty X]
    (h : Line (cover (copies G)) (k+1)) : Line G k := by
  obtain ⟨r,hr,check⟩ := h
  let points : Triple X → ℕ := fun x => r (x,false)
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ points Finset.univ_nonempty
  obtain ⟨q,_,hq⟩ := Finset.exists_max_image Finset.univ points Finset.univ_nonempty
  obtain ⟨d,pd,qd⟩ := spare_layer p.2 q.2
  let t : X → ℕ := fun x => r (member d x)
  have ht : Function.Injective t := by
    intro x y e
    exact (Prod.mk.inj (Prod.mk.inj (show member d x = member d y from hr e)).1).1
  refine ⟨t,ht,?_⟩
  intro S pre I _ a b m
  by_cases pos : 0 < Fintype.card I
  · obtain ⟨w⟩ := Fintype.card_pos_iff.mp pos
    let A : Set (Triple X × Bool) := {v | ∃ x ∈ S, r v ≤ t x}
    have cut : Prefix r A := by
      rintro x y ⟨u,su,le⟩ out
      exact lt_of_le_of_lt le (lt_of_not_ge (fun z => out ⟨u,su,z⟩))
    have l : ∀ i, (a i,d) ∈ base A := fun i => ⟨a i,m.left i,le_refl (t (a i))⟩
    have v : ∀ i, (b i,d) ∉ base A := by
      rintro i ⟨u,su,ge⟩
      exact (pre _ _ su (m.right i)).not_ge ge
    have mm : Cross (copies G) (base A) (fun i => (a i,d)) (fun i => (b i,d)) :=
      ⟨l,v,fun i => ⟨rfl,m.edge i⟩,fun i j ne e => m.absent i j ne e.2⟩
    have extra₁ : Free A (fun i => (a i,d)) :=
      ⟨p,⟨a w,m.left w,hp (a w,d) (Finset.mem_univ _)⟩,
        fun _ eq => pd (congrArg Prod.snd eq)⟩
    have extra₂ : Free Aᶜ (fun i => (b i,d)) := by
      refine ⟨q,?_,fun _ eq => qd (congrArg Prod.snd eq)⟩
      rintro ⟨u,su,ge⟩
      exact (pre _ _ su (m.right w)).not_ge
        ((hq (b w,d) (Finset.mem_univ _)).trans ge)
    exact strip (check _ cut) mm extra₁ extra₂
  omega

theorem linear [Fintype X] [Nonempty X] (G : SimpleGraph X) :
    lmim (cover (copies G)) = lmim G + 1 := by
  have lo := lmimLo (copies G)
  have hi := lmim_min (line_cover (line_copies (lmim_line G)))
  have h := lmim_line (cover (copies G))
  generalize lmim (cover (copies G)) = t at *
  cases t with
  | zero => omega
  | succ t =>
    have bound := lmim_min (lower_line h)
    omega

end Guard
