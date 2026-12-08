import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Sigma

open scoped BigOperators

/-- Add k pairwise adjacent vertices, each adjacent to every old vertex. -/
def sikoraCliqueJoin {V : Type} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl v, .inl w => G.Adj v w
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j
  symm.symm := by
    intro v w h
    cases v <;> cases w
    · exact G.adj_symm h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless.irrefl := by
    intro v
    cases v with
    | inl v => exact G.irrefl
    | inr i => exact fun h => h rfl

/-- Orient every edge using an enumeration of the finite vertex type. -/
@[instance_reducible] noncomputable def sikoraVertexOrder (V : Type)
    [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

/-- The Alon–Tarsi number is the least strict bound on the exponents of a
monomial with nonzero integer coefficient in the graph polynomial. -/
def sikoraHasAlonTarsiNumber {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop := by
  classical
  letI := sikoraVertexOrder V
  let edges := Finset.univ.filter fun p : V × V => p.1 < p.2 ∧ G.Adj p.1 p.2
  let P : MvPolynomial V ℤ := ∏ p ∈ edges, (MvPolynomial.X p.1 - MvPolynomial.X p.2)
  exact IsLeast {t : ℕ | ∃ a : V →₀ ℕ, (∀ v, a v < t) ∧ P.coeff a ≠ 0} d

/-- Success means that the Alon–Tarsi number of the join equals χ(G) + k. -/
def sikoraJoinSuccess {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ d : ℕ, (d : ℕ∞) = G.chromaticNumber + k ∧
    sikoraHasAlonTarsiNumber (sikoraCliqueJoin G k) d

/-- The least successful clique size is f(G). -/
def sikoraHasThreshold {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsLeast {j : ℕ | sikoraJoinSuccess G j} k

/-- All threshold values of simple graphs with n vertices. -/
def sikoraThresholdValues (n : ℕ) : Set ℕ :=
  {k | ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ sikoraHasThreshold G k}

/-- The parts have floor(n/2) and ceil(n/2) vertices, respectively. -/
def sikoraPartSize (n : ℕ) (i : Fin 2) : ℕ :=
  if i = 0 then n / 2 else (n + 1) / 2

abbrev sikoraBalancedVertices (n : ℕ) := (i : Fin 2) × Fin (sikoraPartSize n i)

abbrev sikoraBalancedGraph (n : ℕ) : SimpleGraph (sikoraBalancedVertices n) :=
  SimpleGraph.completeMultipartiteGraph (fun i => Fin (sikoraPartSize n i))

/-- Sikora, arXiv:2611.37757v1, Question 9.3.
The maximum F(n) is attained by the balanced complete bipartite graph. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Fintype.card (sikoraBalancedVertices n) = n ∧
    ∃ k : ℕ, IsGreatest (sikoraThresholdValues n) k ∧ sikoraHasThreshold (sikoraBalancedGraph n) k
