module

public import P.LogNodeProduct_M06087

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ExponentialEstimates_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem sum_analytic_index_reindex (M : ℕ) (f : ℕ → Fin k → ℝ) :
    ∑ c : Fin k, ∑ n : Fin M, f n (F.analytic_independence_of_injective_derivative c n) = ∑ w, ∑ n : Fin M, f n w :=
  calc ∑ c : Fin k, ∑ n : Fin M, f n (F.analytic_independence_of_injective_derivative c n) = ∑ n : Fin M, ∑ c : Fin k, f n (F.analytic_independence_of_injective_derivative c n) :=
        Finset.sum_comm
    _ = ∑ n : Fin M, ∑ w, f n w := Finset.sum_congr rfl fun n _ => sum_reindex_derivative F (fun w => f n w) n
    _ = ∑ w, ∑ n : Fin M, f n w := Finset.sum_comm

theorem sum_compatible_embedding_identity (a : ℕ) :
    ∑ w, ∑ n : Fin (k * (2 * F.local_pair_relation)), polynomial_row_weight F a n w =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.local_pair_relation)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)) +
        (∑ w, F.CompatibleLieEmbedding w) * (∑ n : Fin (k * (2 * F.local_pair_relation)), (((n : ℕ) : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)) -
        ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n := by
  have e : ∑ w, ∑ n : Fin (k * (2 * F.local_pair_relation)), polynomial_row_weight F a n w =
      ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.local_pair_relation)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * Real.log a +
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.local_pair_relation)),
          (((n : ℕ) : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * F.CompatibleLieEmbedding w -
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.local_pair_relation)), ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            F.exists_integral_lift_of_integer v n := by
    simp only [polynomial_row_weight, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.local_pair_relation)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * Real.log a =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.local_pair_relation)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.local_pair_relation)),
      (((n : ℕ) : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * F.CompatibleLieEmbedding w =
      (∑ w, F.CompatibleLieEmbedding w) * ∑ n : Fin (k * (2 * F.local_pair_relation)), (((n : ℕ) : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun n _ => by ring
  have h3 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.local_pair_relation)), ∑ v ∈ Finset.univ.erase w,
      (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        F.exists_integral_lift_of_integer v n =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n := by
    calc _ = ∑ w : Fin k, ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n :=
          Finset.sum_congr rfl fun w _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin k, ∑ w ∈ Finset.univ.erase v,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n :=
          Finset.sum_comm' fun w v => by simp [Finset.mem_erase, ne_comm]
      _ = _ := Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  rw [e, h1, h2, h3]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ExponentialEstimates_1
