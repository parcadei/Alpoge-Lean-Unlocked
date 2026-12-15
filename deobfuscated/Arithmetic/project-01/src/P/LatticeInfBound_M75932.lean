import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878
import P.IntegralFactorOfCommutingTransform_M78307

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

private theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ Con_101.is_term_conditional_prod a b + Con_101.is_term_conditional_prod a' b' := by
  have right := Con_101.join_contraction a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [Con_101.symm_rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), Con_101.join_contraction a b a']

private theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ Con_101.is_term_conditional_prod a b + Con_101.is_term_conditional_prod a' b' := by
  have right := Con_101.controlled_product_inf_le_1 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [Con_101.symm_rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), Con_101.controlled_product_inf_le_1 a b a']

private theorem scaled_error_le_mu {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : BlockMatrixModel d n} (hK : K.ScaleSeparationBounds_1) {c c' : ℕ}
    (hcc : c + c' ≤ K.Q ^ 9) : 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_loc_15872 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.base_constant_pos
  have hμ := hK.first_scale_nonneg
  have hq := hK.prime_pow_pos 60
  have h_loc_102 := hK.mul_pow_le_of_mul_le (i := 9) (j := 20) (by norm_num)
  have h_loc_20732 := (hK.prime_pow_pos 9).le
  have e1 : K.S.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right hK.tr.2 hμ
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 (hK.prime_density_constant.2.2.trans e1)
  have spe_100 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    calc 2 * (((c : ℝ) + c') * K.D₀) = (2 * ((c : ℝ) + c')) * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 20 * K.D₀ := mul_le_mul_of_nonneg_right (by linarith) hD.le
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right spe_100 hq.le).trans e2

theorem core_extension_holds : core_extension_2 := by
  intro logarithmic_bound_data A d n ι _ _ K dep τ a hK _ T T' U U' ϱ h_loc_11591 c c' hT
  obtain ⟨-, -, -, -, -, -, -, mono, both, -, -, -, h_arg_1185, -⟩ := logarithmic_bound_data.exists_uniform_growth_constants
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := logarithmic_bound_data.steps
  obtain ⟨h_loc_22979, polynomial_bound_transform, affine_combination_mem_target⟩ := hT
  have hD := hK.base_constant_pos
  have hμ := hK.first_scale_nonneg
  refine ⟨fun h_loc_1054 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    refine ⟨h_loc_22979, polynomial_bound_transform.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      mono K.S _ _ _ _ affine_combination_mem_target (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h_loc_1054⟩⟩
  obtain ⟨h_arg_5538, h_arg_12564, h_arg_1416⟩ := hT'
  obtain ⟨-, hi, hsup, hinf⟩ := hI A d T T' h_loc_22979 h_arg_5538
  have hsum : ∀ s : Finset Nat.Primes, ∑ P ∈ s, A.prime_local_discrepancy P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le := (Ari_102.FinitePrimeBounds_1.summable_log_prime_discrepancy d h_loc_22979 h_arg_5538).sum_le_tsum s
      fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold ArithmeticHypotheses.subspace_pair_measure at hi
    calc ∑ P ∈ s, A.prime_local_discrepancy P T T' * Real.log (P : ℕ) = ∑ P ∈ s, Real.log (P : ℕ) * A.prime_local_discrepancy P T T' :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ 4 - d.deg T - d.deg T' := le.trans hi
      _ ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have power_series_ideal_1 := h_arg_1185 K.S (fun P => A.prime_local_discrepancy P T T') (((c : ℝ) + c') * K.D₀) (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := hK.prime_pow_pos 60; positivity) hsum
  have h_loc_43 := both K.S _ _ _ _ (both K.S _ _ _ _ affine_combination_mem_target h_arg_1416) power_series_ideal_1
  have h_loc_18314 := scaled_error_le_mu hK hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith
  refine ⟨⟨DenseRationalPlaceSystem.generated_sublattice_sup h_loc_22979 h_arg_5538, ?_, mono K.S _ _ _ _ h_loc_43 count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨DenseRationalPlaceSystem.generated_sublattice_inf h_loc_22979 h_arg_5538, ?_, mono K.S _ _ _ _ h_loc_43 count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · have r := (hR A d P T T' h_loc_22979 h_arg_5538).1
    have s := controlled_product_bound (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [Con_101.symm_rel_triangle (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · have r := (hR A d P T T' h_loc_22979 h_arg_5538).2
    have s := lattice_inf_bound (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [Con_101.symm_rel_triangle (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

end w_arith.E.RationalUltrascale
