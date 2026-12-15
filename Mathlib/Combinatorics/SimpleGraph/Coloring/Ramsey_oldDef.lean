module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Clique

#click_suggestions

noncomputable def ramseyNumber (r : ℕ) (s : ℕ)
(h : ∃ n, ∀ m ≥ n, ∀ l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2),
¬ (l.labelGraph 0).CliqueFree r ∨ ¬ (l.labelGraph 1).CliqueFree s) : ℕ
 := by
  classical
  exact Nat.find h
