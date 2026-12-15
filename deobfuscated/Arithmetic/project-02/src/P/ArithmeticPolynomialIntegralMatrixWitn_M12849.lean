import P.IntegralMatrixWitness_M46906
import P.IntegerInvariantNonneg_M52837
import P.NumberFieldPolynomialBoundHolds_M93010

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open NumberField Module w_arith.V.is_adapted_family w_arith.V.is_adapted_family.dedekind_ideal_condition_11 w_arith.V.EffectiveForm_1.FiniteIndexData
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

private theorem le_monotone_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem le_iterate_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_monotone_majorant hG _)

private theorem generator_step_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact le_iterate_majorant hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

private theorem pairing_log_height_bound (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      lie_hom_of_commutator y ≤ derivation_finset_prod m + (2 * (d : ℝ) * (primitiveElementConstant_1 d : ℝ) + d) * number_field_log_bound F := by
  have exists_bihomogeneous_coordinates := number_field_polynomial_bound_holds_6
  obtain ⟨θ, f, Δ, co, hT⟩ := number_field_polynomial_hypothesis_holds_1 F d hd
  have hD : 1 ≤ number_field_log_bound F := one_le_number_field_log_bound_1 exists_bihomogeneous_coordinates
  have hK : lie_hom_of_commutator θ ≤ (primitiveElementConstant_1 d : ℝ) * number_field_log_bound F := hT.hθ
  have hΔ : derivation_finset_prod Δ ≤ (primitiveElementConstant_1 d : ℝ) * number_field_log_bound F := hT.derivation_prod_le_log_bound
  have h_ne_zero_1160 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have h_ne_zero_829 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := commutator_bound_of_mul exists_bihomogeneous_coordinates y h_ne_zero_829
  rw [hd, log_height_int_cast exists_bihomogeneous_coordinates] at h1
  have h_loc_5629 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      lie_hom_of_commutator ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ derivation_finset_prod Δ + derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    intro a _
    have r1 := modular_norm_add exists_bihomogeneous_coordinates (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : derivation_finset_prod (co x a % (Δ * m)) ≤ derivation_finset_prod (Δ * m) := by
      apply integer_product_bound_mono
      have hn := Int.emod_nonneg (co x a) h_ne_zero_1160
      have hl := Int.emod_lt (co x a) h_ne_zero_1160
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have add_le_mul_add_div := integer_height_mul_le Δ m
    have mul_pow_add_sq_le := height_pow_le_mul exists_bihomogeneous_coordinates θ a
    have polynomial_comparison : (a : ℝ) * lie_hom_of_commutator θ ≤ d * lie_hom_of_commutator θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (integer_invariant_nonneg exists_bihomogeneous_coordinates θ)
    linarith
  have hB : 0 ≤ derivation_finset_prod Δ + derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    have := arithmetic_product_nonneg Δ; have := arithmetic_product_nonneg m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (integer_invariant_nonneg exists_bihomogeneous_coordinates θ)
    linarith
  have h2 := height_sum_le_add_card exists_bihomogeneous_coordinates Finset.univ _ hB h_loc_5629
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have exists_normalized_moment_derivative : ((d : ℝ) - 1) * derivation_finset_prod Δ ≤ d * derivation_finset_prod Δ := by nlinarith [arithmetic_product_nonneg Δ]
  have h_loc_1026 : (d : ℝ) * derivation_finset_prod Δ ≤ d * ((primitiveElementConstant_1 d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_loc_16294 : (d : ℝ) * lie_hom_of_commutator θ ≤ d * ((primitiveElementConstant_1 d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_loc_20489 : (d : ℝ) ≤ d * number_field_log_bound F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem pairing_degree_quartic_bound (d : ℕ) :
    2 * (d : ℝ) * (primitiveElementConstant_1 d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 := by
  simp only [primitiveElementConstant_1]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

theorem IntegralMatrixEstimates.arithmetic_polynomial_integral_matrix_witness_1 : IntegralMatrixWitness invariant_family_polynomial_hypothesis := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := pairing_log_height_bound _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ number_field_log_bound F := zero_le_one.trans (one_le_number_field_log_bound_1 number_field_polynomial_bound_holds_6)
  have h1 := pairing_degree_quartic_bound (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast generator_step_lower_bound h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end w_arith.V.CoprimeSumHypotheses
