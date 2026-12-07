module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public meta import Mathlib.Combinatorics.SimpleGraph.Circulant
public meta import Mathlib.Combinatorics.SimpleGraph.Basic
public meta import Mathlib.Algebra.Group.Fin.Basic


#click_suggestions

def ramseyProperty (r s n : ℕ) : Prop :=
  ∀ m ≥ n,
    ∀ l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2),
      ¬ (l.labelGraph 0).CliqueFree r
      ∨ ¬ (l.labelGraph 1).CliqueFree s

theorem ramsey_prop_inductivity (r s n m : ℕ) (h : ramseyProperty r s n) (hm : n ≤ m) : ramseyProperty r s m := by
  intro m' hm' l
  have hm' : n ≤ m' := Nat.le_trans hm hm'
  exact h m' hm' l

theorem not_ramsey_prop_inductivity (r s n m : ℕ) (h : ¬ ramseyProperty r s n) (hm : m ≤ n) : ¬ ramseyProperty r s m := by
  by_contra hrm
  apply h
  apply ramsey_prop_inductivity r s m
  · assumption
  · assumption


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

lemma not_ramseyProperty_of_graph {r s n : ℕ} (G : SimpleGraph (Fin n)) (hr : Gᶜ.CliqueFree r)
  (hs : G.CliqueFree s) :
    ¬ ramseyProperty r s n := by
  classical
  unfold ramseyProperty
  push Not
  use n
  constructor
  · rfl
  · use G.toTopEdgeLabeling
    simp only [Fin.isValue, SimpleGraph.toTopEdgeLabeling_labelGraph_compl, hr,
      SimpleGraph.toTopEdgeLabeling_labelGraph, hs, and_self]


theorem ramseyNumber_0 {s : ℕ} : ramseyNumber 0 s = 0 := by
  classical
  unfold ramseyNumber
  rw[Nat.find_eq_iff]
  simp only [ramseyProperty, not_lt_zero, IsEmpty.forall_iff, implies_true, and_true, ge_iff_le,
    zero_le, Fin.isValue, SimpleGraph.not_cliqueFree_zero, not_false_eq_true, true_or, implies_true]

instance {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α] [DecidableRel G.Adj]
     (n : ℕ) : Decidable (G.CliqueFree n) :=
  decidable_of_iff _ SimpleGraph.cliqueFinset_eq_empty_iff

theorem ramseyNumber_1 {s : ℕ} (hs : 0 < s) : ramseyNumber 1 s = 1 := by
  apply ramseyNumber_is_first_ramseyProperty
  · exact Nat.one_pos
  · change ¬ ramseyProperty 1 s 0
    apply not_ramseyProperty_of_graph (⊥ : SimpleGraph (Fin 0))
    · decide
    · apply SimpleGraph.cliqueFree_of_card_lt
      simpa only [Fintype.card_eq_zero]
  · intro m hm l
    left
    simp only [Fin.isValue, SimpleGraph.cliqueFree_one, not_isEmpty_iff]
    rwa [← Fin.pos_iff_nonempty]


--create embedding for ramseyProperty r s m where m > n
lemma ramseyProperty_to_fin {r s n : ℕ}
    (h : ∀ l : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
      ¬ (l.labelGraph 0).CliqueFree r ∨ ¬ (l.labelGraph 1).CliqueFree s) :
    ramseyProperty r s n := by
  sorry

--maybe benefitial
lemma labelGraph_zero_eq_compl {m : ℕ}
    (l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2)) :
    l.labelGraph 0 = (l.labelGraph 1)ᶜ := by sorry

--decide can't solve this
theorem ramseyNumber_3_3 : ramseyNumber 3 3 = 6 := by
  apply ramseyNumber_is_first_ramseyProperty
  · simp
  · change ¬ ramseyProperty 3 3 5
    apply not_ramseyProperty_of_graph (SimpleGraph.cycleGraph 5)
    · decide
    · decide
  · apply ramseyProperty_to_fin
    sorry



--decide can solve this boundary
theorem ramseyNumber_3_4_ge_9 : ramseyNumber 3 4 ≥ 9 := by
  classical
  by_contra h
  have h : ramseyNumber 3 4 < 9 := Nat.lt_of_not_le h
  have h1 : ¬ ramseyProperty 3 4 8 := by
    apply not_ramseyProperty_of_graph (SimpleGraph.circulantGraph ({1, 4} : Set (Fin 8)))ᶜ
    · decide
    · decide
  have h2 : ∀ n ≤ 8, ¬ ramseyProperty 3 4 n := by
    intro n hn
    apply not_ramsey_prop_inductivity 3 4 8
    · assumption
    · assumption
  unfold ramseyNumber at h
  rw[Nat.find_lt_iff] at h
  obtain ⟨m, hm, hrm⟩ := h
  specialize h2 m (Nat.le_of_lt_succ hm)
  contradiction


--decide isn't strong enough here. Only as example for presentation
theorem ramseyNumber_3_5_ge_14 : ramseyNumber 3 5 ≥ 14 := by
  classical
  by_contra h
  have h : ramseyNumber 3 5 < 14 := Nat.lt_of_not_le h
  have h1 : ¬ ramseyProperty 3 5 13 := by
    apply not_ramseyProperty_of_graph (SimpleGraph.circulantGraph ({1, 5} : Set (Fin 13)))ᶜ
    · sorry
    · sorry
  have h2 : ∀ n ≤ 13, ¬ ramseyProperty 3 5 n := by
    intro n hn
    apply not_ramsey_prop_inductivity 3 5 13
    · assumption
    · assumption
  unfold ramseyNumber at h
  rw[Nat.find_lt_iff] at h
  obtain ⟨m, hm, hrm⟩ := h
  specialize h2 m (Nat.le_of_lt_succ hm)
  contradiction
