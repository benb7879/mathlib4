module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Finset.Sort
public meta import Mathlib.Combinatorics.SimpleGraph.Circulant
public meta import Mathlib.Combinatorics.SimpleGraph.Basic
public meta import Mathlib.Algebra.Group.Fin.Basic


#click_suggestions

def ramseyProperty (r s n : ℕ) : Prop :=
  ∀ l : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
    ¬ (l.labelGraph 0).CliqueFree r
    ∨ ¬ (l.labelGraph 1).CliqueFree s

lemma labelGraph_pullback_eq_comap {n m : ℕ} (f : Fin n ↪ Fin m)
    (l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2)) (k : Fin 2) :
    (l.pullback f).labelGraph k = (l.labelGraph k).comap f := by
  ext x y
  simp only [SimpleGraph.TopEdgeLabeling.labelGraph_adj, SimpleGraph.comap_adj]
  exact ⟨fun ⟨hne, hk⟩ => ⟨f.injective.ne hne, hk⟩, fun ⟨hne, hk⟩ => ⟨ne_of_apply_ne f hne, hk⟩⟩

open SimpleGraph in
lemma labelGraph_pullback_isContained {n m : ℕ} (f : Fin n ↪ Fin m)
    (l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2)) (k : Fin 2) :
    (l.pullback f).labelGraph k ⊑ l.labelGraph k :=
  SimpleGraph.isContained_iff_exists_le_comap.2 ⟨f, (labelGraph_pullback_eq_comap f l k).le⟩


lemma isNClique_map_of_pullback {n m k : ℕ} (f : Fin n ↪ Fin m)
    (l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2)) (c : Fin 2) {t : Finset (Fin n)}
    (ht : ((l.pullback f).labelGraph c).IsNClique k t) :
    (l.labelGraph c).IsNClique k (t.map f) :=
  ht.map.mono (SimpleGraph.map_le_iff_le_comap.2 (labelGraph_pullback_eq_comap f l c).le)


theorem ramsey_prop_inductivity (r s n m : ℕ) (h : ramseyProperty r s n) (hm : n ≤ m) :
    ramseyProperty r s m := by
  intro l
  rcases h (l.pullback (Fin.castLEEmb hm)) with h0 | h1
  · left
    exact fun hfree => h0 (hfree.comap (labelGraph_pullback_isContained _ l 0))
  · right
    exact fun hfree => h1 (hfree.comap (labelGraph_pullback_isContained _ l 1))


theorem not_ramsey_prop_inductivity (r s n m : ℕ) (h : ¬ ramseyProperty r s n) (hm : m ≤ n) :
    ¬ ramseyProperty r s m := by
  by_contra hrm
  apply h
  apply ramsey_prop_inductivity r s m
  · assumption
  · assumption

lemma labelGraph_zero_eq_compl {m : ℕ}
    (l : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2)) :
    l.labelGraph 0 = (l.labelGraph 1)ᶜ := by
  ext x y
  simp only [SimpleGraph.TopEdgeLabeling.labelGraph_adj, SimpleGraph.compl_adj]
  grind


theorem ramseyProperty_step {r s a b : ℕ} (hab : 0 < a + b)
    (ha : ramseyProperty r (s + 1) a) (hb : ramseyProperty (r + 1) s b) :
    ramseyProperty (r+1) (s+1) (a + b) := by
  classical
  intro l
  -- Choose any vertex `v`. Divide the rest into two "connected to `v` via a 0/1 edge" sets.
  let v : Fin (a + b) := ⟨0, hab⟩
  let R := (Finset.univ.erase v).filter (fun w => (l.labelGraph 0).Adj v w)
  let S := (Finset.univ.erase v).filter (fun w => ¬ (l.labelGraph 0).Adj v w)
  have hcard : R.card + S.card = a + b - 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have hR : ∀ w ∈ R, (l.labelGraph 0).Adj v w := fun w hw => (Finset.mem_filter.1 hw).2
  have hS : ∀ w ∈ S, (l.labelGraph 1).Adj v w := by
    intro w hw
    rw [Finset.mem_filter, Finset.mem_erase] at hw
    rw [labelGraph_zero_eq_compl, SimpleGraph.compl_adj] at hw
    by_contra h
    exact hw.2 ⟨hw.1.1.symm, h⟩
  -- by the pigeonhole principle `a ≤ |R| ∨ b ≤ |S|`
  rcases (by omega : a ≤ R.card ∨ b ≤ S.card) with hRa | hSb
  · -- `a ≤ |R|` -> now we can use `ha`
    obtain ⟨R', hR'R, hR'card⟩ := Finset.exists_subset_card_eq hRa
    let f : Fin a ↪ Fin (a + b) := (R'.orderEmbOfFin hR'card).toEmbedding
    have hf : ∀ i, f i ∈ R := fun i => hR'R (R'.orderEmbOfFin_mem hR'card i)
    rcases ha (l.pullback f) with h0 | h1
    · left
      simp only [SimpleGraph.CliqueFree, not_forall, not_not] at h0 ⊢
      obtain ⟨t, ht⟩ := h0
      refine ⟨insert v (t.map f), (isNClique_map_of_pullback f l 0 ht).insert ?_⟩
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hw
      exact hR _ (hf i)
    · right
      exact fun hfree => h1 (hfree.comap (labelGraph_pullback_isContained f l 1))
  · -- `b ≤ |S|` -> now we can use `hb`
    obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hSb
    let f : Fin b ↪ Fin (a + b) := (S'.orderEmbOfFin hS'card).toEmbedding
    have hf : ∀ i, f i ∈ S := fun i => hS'S (S'.orderEmbOfFin_mem hS'card i)
    rcases hb (l.pullback f) with h0 | h1
    · left
      exact fun hfree => h0 (hfree.comap (labelGraph_pullback_isContained f l 0))
    · right
      simp only [SimpleGraph.CliqueFree, not_forall, not_not] at h1 ⊢
      obtain ⟨t, ht⟩ := h1
      refine ⟨insert v (t.map f), (isNClique_map_of_pullback f l 1 ht).insert ?_⟩
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hw
      exact hS _ (hf i)



theorem ramsey_exists (r s : ℕ) :
    ∃ n, ramseyProperty r s n := by
  induction r generalizing s with
  | zero => exact ⟨0, fun _ => Or.inl SimpleGraph.not_cliqueFree_zero⟩
  | succ r ihr =>
    induction s with
    | zero => exact ⟨0, fun _ => Or.inr SimpleGraph.not_cliqueFree_zero⟩
    | succ s ihs =>
      obtain ⟨a, ha⟩ := ihr (s + 1)
      obtain ⟨b, hb⟩ := ihs
      -- bump a to a+1 with ramsey_prop_inductivity to get 0 < a+1+b
      have ha' : ramseyProperty r (s + 1) (a + 1) :=
        ramsey_prop_inductivity r (s + 1) a (a + 1) ha (Nat.le_succ a)
      use a + 1 + b
      exact ramseyProperty_step (by omega) ha' hb


noncomputable def ramseyNumber (r s : ℕ) : ℕ := by
  classical
  exact Nat.find (ramsey_exists r s)


theorem ramseyProperty_symm {r s n : ℕ} :
    ramseyProperty r s n ↔ ramseyProperty s r n := by
  classical
  -- `(l.labelGraph 0).toTopEdgeLabeling` is `l` with the two colours swapped
  have key : ∀ r s, ramseyProperty r s n → ramseyProperty s r n := by
    intro r s h l
    have hc : (l.labelGraph 0)ᶜ = l.labelGraph 1 := by
      rw [labelGraph_zero_eq_compl, compl_compl]
    have h' := h (l.labelGraph 0).toTopEdgeLabeling
    rw [SimpleGraph.toTopEdgeLabeling_labelGraph_compl, SimpleGraph.toTopEdgeLabeling_labelGraph,
      hc] at h'
    exact Or.symm h'
  exact ⟨key r s, key s r⟩

theorem get_ramseyProperty_from_ramseyNumber {r s n : ℕ} (h : ramseyNumber r s = n) :
  ramseyProperty r s n := by
  classical
  unfold ramseyNumber at h
  rw [Nat.find_eq_iff] at h
  exact h.1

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
  use G.toTopEdgeLabeling
  simp only [Fin.isValue, SimpleGraph.toTopEdgeLabeling_labelGraph_compl, hr,
    SimpleGraph.toTopEdgeLabeling_labelGraph, hs, and_self]


theorem ramseyNumber_0 {s : ℕ} : ramseyNumber 0 s = 0 := by
  classical
  unfold ramseyNumber
  rw[Nat.find_eq_iff]
  simp only [ramseyProperty, not_lt_zero, IsEmpty.forall_iff, implies_true, and_true, Fin.isValue,
    SimpleGraph.not_cliqueFree_zero, not_false_eq_true, true_or, implies_true]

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
  · intro l
    left
    simp only [Fin.isValue, SimpleGraph.cliqueFree_one, not_isEmpty_iff]
    exact ⟨0⟩

theorem ramseyNumber_2 {s : ℕ} (hs : 0 < s) : ramseyNumber 2 s = s := by
  apply ramseyNumber_is_first_ramseyProperty
  · exact hs
  · apply not_ramseyProperty_of_graph (⊤ : SimpleGraph (Fin (s-1)))
    · simp only [compl_top, SimpleGraph.emptyGraph_eq_bot, SimpleGraph.cliqueFree_two]
    · apply SimpleGraph.cliqueFree_of_card_lt
      simpa only [Fintype.card_fin, tsub_lt_self_iff, Order.lt_one_iff, and_true]
  · intro l
    by_cases h : 0 < (SimpleGraph.EdgeLabeling.labelGraph l 0).edgeFinset.card
    · left
      rw [Finset.card_pos, SimpleGraph.edgeFinset_nonempty] at h
      by_contra
      rw [SimpleGraph.cliqueFree_two] at this
      contradiction
    · right
      rw [show
          (SimpleGraph.EdgeLabeling.labelGraph l 1).CliqueFree s =
            ∀ (t : Finset (Fin s)), ¬(SimpleGraph.EdgeLabeling.labelGraph l 1).IsNClique s t
          from rfl]
      push Not
      apply Nat.eq_zero_of_not_pos at h
      use ⊤
      apply SimpleGraph.IsNClique.mk
      · simpa only [Fin.isValue, Finset.top_eq_univ, Finset.coe_univ, SimpleGraph.isClique_univ,
        ← compl_eq_bot, ← labelGraph_zero_eq_compl, ← SimpleGraph.edgeFinset_eq_empty, ←
          Finset.card_eq_zero]
      · simp only [Finset.top_eq_univ, Finset.card_univ, Fintype.card_fin]

--decide can't solve this
theorem ramseyNumber_3_3 : ramseyNumber 3 3 = 6 := by
  apply ramseyNumber_is_first_ramseyProperty
  · simp
  · change ¬ ramseyProperty 3 3 5
    apply not_ramseyProperty_of_graph (SimpleGraph.cycleGraph 5)
    · decide
    · decide
  · have h_2_3 : ramseyProperty 2 3 3 := by
      apply get_ramseyProperty_from_ramseyNumber
      apply ramseyNumber_2 ?_
      exact Fin.pos'
    have h_3_2 : ramseyProperty 3 2 3 := ramseyProperty_symm.mpr h_2_3
    apply ramseyProperty_step ?_ h_2_3 h_3_2
    exact Fin.pos'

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
    · sorry --decide would work but times out
    · sorry --decide would work but times out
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
