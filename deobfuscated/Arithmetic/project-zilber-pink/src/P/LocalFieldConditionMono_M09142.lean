import P.ExistsCommonAlgebraicGermScaling_M80438
import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ValuationPowDegreeLeOfTotalDegreeLe_M56452
import P.PeriodGrowthBounds_M84981

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index Matrix

theorem local_field_condition_mono {F G : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (c2 : finite_scale_index.F.card_common_zeros_le_of_not_dvd) (complex_of_rooted_direction_system : theta_ratio_dependence F S) (nm : finite_pair_index_1 F S) (hG : ∀ R, F R ≤ G R) : parametrization_local_field_condition G S := by
  intro D c M R s l cm k σ h
  have exi_119 : Ari_100 3 R := ⟨by norm_num, dvd_rfl, le_trans (by norm_num) s.1⟩
  have fix : ∀ a : ℂ, is_dependent_over_set (F R) a → σ a = a := fun a ha => h a (valuation_interval_bound (hG R) (dependence_mono ha))
  obtain ⟨u, m, transfer_of_algebraic_independent_images⟩ := finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds.exists_conjugate_period_lattice_2 l.1 l.2.1 (fix _ (nm D (S.C D) R rfl s M l).ζ) cm.1
    fun i j => fix _ (complex_of_rooted_direction_system D M R c s l cm k i j)
  refine ⟨fix _ (nm D (S.C D) R rfl s 3 exi_119).ζ, ⟨u, m⟩, fun u' m' => finite_scale_index.fib_100.conjugate_period_lattice_trans ?_ transfer_of_algebraic_independent_images⟩
  obtain ⟨β, a, b, e⟩ := finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds.exists_action_and_conjugate_lattices m m'
  simpa [finite_scale_index.analytic_matrix_data.PolynomialMatrixReduction.exists_embedding_transcendental_image c2 a cm.1 b.symm] using e M l.1

theorem local_field_condition_of_common_zero_bound {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (c2 : finite_scale_index.F.card_common_zeros_le_of_not_dvd) (complex_of_rooted_direction_system : theta_ratio_dependence F S) (nm : finite_pair_index_1 F S) : parametrization_local_field_condition F S :=
  local_field_condition_mono c2 complex_of_rooted_direction_system nm fun _ => le_rfl

theorem local_field_condition_of_finite_pair {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (c2 : finite_scale_index.F.card_common_zeros_le_of_not_dvd) (complex_of_rooted_direction_system : theta_ratio_dependence F S) (nm : finite_pair_index_1 F S) : parametrization_local_field_condition (mem_succ_of_bounded_iteration F) S :=
  local_field_condition_mono c2 complex_of_rooted_direction_system nm fun R => g.homogeneous_relation_matrix 1

end PolynomialMethods.M
