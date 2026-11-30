module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Clique

def ramseyProperty (r s n : ℕ) : Prop :=
  ∀ m ≥ n,
    ∀ l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2),
      ¬ (l.labelGraph 0).CliqueFree r
      ∨ ¬ (l.labelGraph 1).CliqueFree s

theorem ramsey_prop_inductivity (r s n m : ℕ) (h : ramseyProperty r s n) (hm : n ≤ m) : ramseyProperty r s m := by
  intro m' hm' l
  have hm' : n ≤ m' := Nat.le_trans hm hm'
  exact h m' hm' l

theorem ramsey_exists (r s : ℕ) :
    ∃ n, ramseyProperty r s n := by
  sorry

noncomputable def ramseyNumber (r s : ℕ) : ℕ := by
  classical
  exact Nat.find (ramsey_exists r s)


lemma labelGraph_swap_zero {m : ℕ}
    (l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2)) :
    (l.compRight (Equiv.swap (0 : Fin 2) 1)).labelGraph 0 =
      l.labelGraph 1 := by
  ext x y
  simp only [
    SimpleGraph.TopEdgeLabeling.labelGraph_adj,
    SimpleGraph.EdgeLabeling.compRight_get,
    Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_left
  ]

lemma labelGraph_swap_one {m : ℕ}
    (l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2)) :
    (l.compRight (Equiv.swap (0 : Fin 2) 1)).labelGraph 1 =
      l.labelGraph 0 := by
  ext x y
  simp only [
    SimpleGraph.TopEdgeLabeling.labelGraph_adj,
    SimpleGraph.EdgeLabeling.compRight_get,
    Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_right
  ]

theorem ramseyProperty_symm (r s n : ℕ) :
    ramseyProperty r s n ↔ ramseyProperty s r n := by
  constructor
  · intro h m hm l
    have h' := h m hm
      (l.compRight (Equiv.swap (0 : Fin 2) 1))
    rw [labelGraph_swap_zero, labelGraph_swap_one] at h'
    exact Or.symm h'
  · intro h m hm l
    have h' := h m hm
      (l.compRight (Equiv.swap (0 : Fin 2) 1))
    rw [labelGraph_swap_zero, labelGraph_swap_one] at h'
    exact Or.symm h'



theorem ramseyNumber_is_first_ramseyProperty {r s n : ℕ} (hn : 0 < n)
    (not_ramsey_prev : ¬ ramseyProperty r s (n - 1)) (ramsey_cur : ramseyProperty r s n) :
    ramseyNumber r s = n := by
  classical
  unfold ramseyNumber
  rw[Nat.find_eq_iff]
  constructor
  · assumption
  · intro m hm
    by_contra ramsey_m
    rw [Nat.lt_iff_le_pred hn] at hm
    have ramsey_prev : ramseyProperty r s (n-1) := by
      apply ramsey_prop_inductivity r s m (n-1) ramsey_m hm
    contradiction

theorem ramseyNumber_0 {s : ℕ} : ramseyNumber 0 s = 0 := by
  classical
  unfold ramseyNumber
  rw[Nat.find_eq_iff]
  simp only [ramseyProperty, not_lt_zero, IsEmpty.forall_iff, implies_true, and_true, ge_iff_le,
    zero_le, Fin.isValue, SimpleGraph.not_cliqueFree_zero, not_false_eq_true, true_or, implies_true]

theorem ramseyNumber_1 {s : ℕ} (hs : 0 < s) : ramseyNumber 1 s = 1 := by
  classical
  unfold ramseyNumber
  rw[Nat.find_eq_iff]
  simp only [Order.lt_one_iff, forall_eq]
  constructor
  · unfold ramseyProperty
    intro m hm l
    left
    simp only [Fin.isValue, SimpleGraph.cliqueFree_one, not_isEmpty_iff]
    rwa [← Fin.pos_iff_nonempty]
  · unfold ramseyProperty
    push Not
    use 0
    constructor
    · rfl
    · simp only [Fin.isValue, SimpleGraph.cliqueFree_one, exists_and_left]
      constructor
      · exact Fin.isEmpty
      · use (⊥ : SimpleGraph (Fin 0)).toTopEdgeLabeling
        intro t ht
        simp only [Fin.isValue, SimpleGraph.toTopEdgeLabeling_labelGraph,
          SimpleGraph.isNClique_bot_iff] at ht
        obtain ⟨_, ht_card⟩  := ht
        have h2 : t = ∅ := Finset.eq_empty_of_isEmpty t
        rw[h2] at ht_card
        simp at ht_card
        omega
