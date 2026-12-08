-- trureturing-ref: 6a8f937d37846efcc7c664305f7b5038f5239c57
import Target
import D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal

open D5.S3.Combinatorics.Graph.Coloring.SikoraGraphPolynomial
open D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal

private theorem sikoraJoinSuccess_iff {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) : sikoraJoinSuccess G k ↔ Success G k := by
  let : LinearOrder (V ⊕ Fin k) := sikoraVertexOrder (V ⊕ Fin k)
  let H := sikoraCliqueJoin G k
  have least := isLeast_alonTarsiNumber H
  change (∃ d : ℕ, (d : ℕ∞) = G.chromaticNumber + k ∧
    IsLeast {t : ℕ | HasCoefficientBelow H t} d) ↔ Success G k
  rw [success_iff_alonTarsiNumber_eq G k]
  constructor
  · rintro ⟨d, hd, hleast⟩
    change (alonTarsiNumber H : ℕ∞) = G.chromaticNumber + k
    rw [least.unique hleast]
    exact hd
  · intro h
    exact ⟨alonTarsiNumber H, h, least⟩

private theorem sikoraHasThreshold_iff {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    sikoraHasThreshold G k ↔ IsLeast {j : ℕ | Success G j} k := by
  unfold sikoraHasThreshold
  have hs : {j : ℕ | sikoraJoinSuccess G j} = {j : ℕ | Success G j} :=
    Set.ext fun j => sikoraJoinSuccess_iff G j
  rw [hs]

/-- The exact greatest threshold and the value of the balanced witness. -/
theorem sikoraExactMaximum (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (sikoraBalancedVertices n) = n ∧
    IsGreatest (sikoraThresholdValues n) ((n - 2) ^ 2 / 8) ∧
    sikoraHasThreshold (sikoraBalancedGraph n) ((n - 2) ^ 2 / 8) := by
  obtain ⟨upper, hcard, hbalanced⟩ := sikora_question_9_3 n hn
  change Fintype.card (sikoraBalancedVertices n) = n at hcard
  let : Nonempty (sikoraBalancedVertices n) :=
    Fintype.card_pos_iff.mp (hcard.symm ▸ hn)
  have hB : sikoraHasThreshold (sikoraBalancedGraph n) ((n - 2) ^ 2 / 8) :=
    (sikoraHasThreshold_iff _ _).mpr hbalanced
  refine ⟨hcard, ⟨⟨_, _, sikoraBalancedGraph n, hcard, hB⟩, ?_⟩, hB⟩
  rintro j ⟨V, inst, G, hV, hj⟩
  let : Nonempty V := Fintype.card_pos_iff.mp (hV.symm ▸ hn)
  obtain ⟨k, hk, hbound⟩ := upper V G hV
  have hleast := (sikoraHasThreshold_iff G j).mp hj
  exact (hleast.unique hk).symm ▸ hbound

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨hcard, hmax, hbalanced⟩ := sikoraExactMaximum n hn
  exact ⟨hcard, (n - 2) ^ 2 / 8, hmax, hbalanced⟩
