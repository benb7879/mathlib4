# Ramsey Numbers in Lean 4

This is a Mathlib formalisation of **two-color Ramsey numbers** $R(r,s)$.

The code is in **`Ramsey.lean`**. We are building on Mathlib's edge-labeling and the clique API from an open pull request:
`Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling`, `…SimpleGraph.Clique`, `…SimpleGraph.CycleGraph` and `…SimpleGraph.Circulant`.

## 1. Mathematical context

Let $K_m$ be a complete graph with its edges colored in red or blue. The **Ramsey number** $R(r,s)$ is the smallest $n$ such that every such edge coloring of $K_n$ contains:

* a red clique on $r$ vertices (a red complete subgraph), or
* a blue clique on $s$ vertices (a blue complete subgraph).

A few values are already known exactly: $R(1,s)=1$, $R(2,s)=s$, $R(3,3)=6$, $R(3,4)=9$ and $R(3,5)=14$.

## 2. Definitions

### Colorings
`SimpleGraph.TopEdgeLabeling (Fin m) (Fin 2)` is the definition for a 2-coloring of a complete graph with $m$ vertices. `Fin 2` represents the two colors on every edge of the graph and `Fin m` its vertices. The resulting labels are `0` and `1` ("red" and "blue"). The subgraph made up of all edges with label `i` is `l.labelGraph i`.

`¬ (G.CliqueFree r)` means the graph $G$ contains a clique of size $r$

### `ramseyProperty`

```lean
def ramseyProperty (r s n : ℕ) : Prop :=
    ∀ l : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
      ¬ (l.labelGraph 0).CliqueFree r
      ∨ ¬ (l.labelGraph 1).CliqueFree s
```

`ramseyProperty r s n` says that: *every 2-coloring of the complete graph with $n$ vertices has a color-0 clique of size r or a color-1 clique of size s.*

### `ramseyNumber`

```lean
noncomputable def ramseyNumber (r s : ℕ) : ℕ := by
  classical
  exact Nat.find (ramsey_exists r s)
```

The Ramsey number is the smallest `n` that fulfills `ramseyProperty r s n`. This needs the lemma `ramsey_exists`.

---

## 3. What we already implemented

### 3.1 General API
#### 3.1.1 Helpers

`ramsey_prop_inductivity`: if the `ramseyProperty` holds for $n$ than it holds for $m \ge n$ as well.

`labelGraph_pullback_eq_comap`: a very technical helper lemma that says that restricting a coloring `l` along an embedding `f : Fin n ↪ Fin m` (`l.pullback f`) gives color-$k$ graphs that are identical to the ones of the original color-$k$ graph pulled back along `f`.

`labelGraph_pullback_isContained`: aka a subgraph's color-$k$ graphs classes are contained in the original graphs color-$k$ graphs.

`isNClique_map_of_pullback`: a subgraph's color clique is part of the original graph.

#### 3.1.2 More important properties

`ramsey_exists`: For all $r$ and $s$ there exists $n$ such that `ramseyProperty r s n` holds.

`ramseyProperty_step`: if `ramseyProperty r (s+1) a` and `ramseyProperty (r+1) s b` hold and $a+b>0$, then `ramseyProperty (r+1) (s+1) (a+b)` holds. This is the classical bound $R(r,s) \le R(r-1,s)+R(r,s-1)$: pick a vertex $v$, split the remaining $a+b-1$ vertices by the color of their edge to $v$, one side has at least $a$ (resp. $b$) vertices, and a clique found there either already has the right size or can be extended by $v$

`not_ramsey_prop_inductivity`: if the `ramseyProperty` is disproven for $n$ than it is also false for all $m \le n$

`labelGraph_zero_eq_compl`: in a 2-coloring, `labelGraph 0` is the complement of `labelGraph 1` (used to show symmetry and in `ramseyProperty_step`)

`ramseyProperty_symm`: lemma proving $R(s,r)=R(r,s)$

`ramseyNumber_is_first_ramseyProperty`: if $n>0$, the `ramseyProperty` for $n-1$ is false and the `ramseyProperty` for $n$ is true, than `ramseyNumber` equals $n$

`not_ramseyProperty_of_graph`: if for a given  simple graph of size $n$, the graph doesn't have a clique of size $s$ and its complement doesn't have a clique of size $r$ either, than this is an example disproving `ramseyProperty r s n` (used to show lower bounds)

`instance : Decidable (G.CliqueFree n)`: lets `decide` check clique-freeness on concrete finite graphs (only fast enough for small graphs)

---

### 3.2 Concrete Ramsey numbers and bounds

`ramseyNumber_0`: $R(0,s)=0$ for all $s$. Trivial since the empty set is a 0-clique.

`ramseyNumber_1`: $R(1,s)=1$ for all $s>0$. Any single vertex is a 1-clique.

`ramseyNumber_3_4_ge_9`: $R(3,4) \ge 9$. Uses a circulant graph with jumps $\{1,4\}$ on 8 vertices. (implemented in `SimpleGraph.Circulant`)

## 4. Not yet implemented

### 4.1 Concrete Ramsey numbers and bounds

`ramseyNumber_2`: $R(2,s)=s$ for all $s>0$. Lower bound: complete graph on $s-1$ vertices. Upper bound (not yet implemented)

`ramseyNumber_3_3`: $R(3,3)=6$. Lower bound: Cycle graph on $5$ vertices (implemented in `SimpleGraph.cycleGraph`). Upper bound (not yet implemented)

`ramseyNumber_3_5_ge_14` $R(3,5)\ge14$. Uses a circulant graph with jumps $\{1,5\}$ on 13 vertices. (`decide` times-out)
