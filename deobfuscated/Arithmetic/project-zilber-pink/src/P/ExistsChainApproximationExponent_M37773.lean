module
public import P.AuxiliarySizeBounds_M77306
public import P.GaloisNumberFieldCondition_M71675
public import P.UniformizationOfLt_M24775
public import P.OneLeCardDomain_M79890
public import P.UniformCompInjective_M71061

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

def insert_pivot_index (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def chain_weight_family {g : FiniteSetWithZeroAndFinset} {n : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : ProjectiveKobayashiChain g n G.n τ₀ τ₁ ϑ) (k : ℕ) :
    Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => (C.S (G.n - G.insert_pivot_index k i.1) i.2).concatenate_intervals

def left_split_coordinates (k : ℕ) (v : characteristic_locus → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → characteristic_locus → 𝓞 L :=
  fun α => α.elim v fun β => G.integral_coordinate_family k (G.insert_pivot_index k (some β))

def right_split_coordinates (c₀ : ℤ) (k : ℕ) (v : characteristic_locus → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → characteristic_locus → 𝓞 L :=
  fun α => α.elim v fun β => G.integral_prime_coordinate c₀ k (G.insert_pivot_index k (some β))

theorem exists_chain_approximation_exponent (hR : com_125.Field.Quantitative_1.galois_number_field_condition_4 L) : ∃ c : ℕ, ∀ (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (p₀ : PadicComplexValuation L)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset)
    (C : ProjectiveKobayashiChain g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ → ∀ k < G.n,
    (∀ x x' : w.W.M.F, w.galois_approximation_condition sc (G.chain_weight_family C k) (G.left_split_coordinates k (w.conjugate_integer_family 1 (G.X k))) x →
      w.galois_approximation_condition sc (G.chain_weight_family C k) (G.left_split_coordinates k (G.exi_138 k)) x' →
      dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.W.M.F, w.galois_approximation_condition sc (G.chain_weight_family C k) (G.right_split_coordinates c' k (w.conjugate_integer_family 1 (G.X k))) x →
      w.galois_approximation_condition sc (G.chain_weight_family C k) (G.right_split_coordinates c' k (G.small (G.witt_root_polynomial_bounds c') k)) x' →
      dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk => ?_⟩
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have lie_adjoint_matrix : G.n - G.insert_pivot_index k none = G.n - 1 - k + 1 := by simp only [insert_pivot_index]; omega
  have h_loc_17283 : G.n - G.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants)) = G.n - 1 - k := by simp only [insert_pivot_index, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.base_prime_eq]
  have h_le_7061 : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.modulus_le_two_mul_pow
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.insert_pivot_index k none) (galois_word G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants))) (galois_word G.n τ₀ τ₁ (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [lie_adjoint_matrix, h_loc_17283, C.siegel_generator_step_pow _ hr i, if_pos ⟨h1, h2⟩]
  have exists_norm_reduction : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.insert_pivot_index k none) (galois_word G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants))) (galois_word G.n τ₀ τ₁ (G.n - 1 - k))).f i := by
    intro i h
    rw [lie_adjoint_matrix, h_loc_17283, C.siegel_generator_step_pow _ hr i, if_neg (by omega), add_zero]
  have h_mem_156 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.weight_sequence_bounds _ hr
  have h_mem_592 : ∀ τ', τ' ≠ galois_word G.n τ₀ τ₁ (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.insert_pivot_index k none) τ').f i = (C.S (G.n - G.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants))) τ').f i := by
    intro τ' hτ' i
    rw [lie_adjoint_matrix, h_loc_17283, C.integer_data_eq_1 _ hr τ' hτ']
  have h_loc_22390 : p₀.1.ι (galois_word G.n τ₀ τ₁ (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have h_loc_24386 : ∀ Y : characteristic_locus → 𝓞 L, thi_100 (fun o => w.conjugate_integer_family 1 (G.X k) o ≠ w.conjugate_integer_family 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [FiniteMeasureModels.measure_eq_zero_of_forall_not fun o h => h (by simp)]
    linarith [sc.tau_pos]
  have h_loc_3155 : Loc (w.conjugate_integer_family 1 (G.X k)) :=
    (ArithmeticGaloisAction_1.uniformization_extend_coordinate G hk).1.comp (fun t => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) t.1)
  have h_loc_1905 := ArithmeticGaloisAction_1.uniformization_extend_coordinate G hk
  have h_loc_21911 : p₀.1.ι (galois_word G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : galois_word G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (galois_word G.n τ₀ τ₁ (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (prime_field_alg_closure p₀.1.P) (p₀.1.P : ℕ), hF.base_prime_eq]
    exact dvd_pow_self _ (by have := G.one_le_exponent; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have h_loc_7888 : ∀ v : characteristic_locus → 𝓞 L, G.left_split_coordinates k v = fun α => α.elim v fun γ => w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_residue_coordinates G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ArithmeticGaloisAction_1.integral_coordinate_skip_index G hk (.inl a)).symm
      · exact (ArithmeticGaloisAction_1.integral_coordinate_skip_index G hk (.inr j)).symm
    have h_loc_16806 : Loc (G.exi_138 k) := by
      rw [← G.reconstruct_basis_coordinates_mod hk.le]
      exact (G.uniform_basis_coordinates hk.le).1.comp (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1))
    have h_loc_14750 : thi_100 (fun o => G.exi_138 k o ≠ w.conjugate_integer_family 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_residue_coordinates G k (.inr eventually_eq_of_equal_invariants)) o) ≤ sc.τ / 4 := by
      have e : w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_residue_coordinates G k (.inr eventually_eq_of_equal_invariants)) = G.exi_138 (k + 1) := by
        show (fun ω => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (ArithmeticGaloisAction_1.split_residue_coordinates G k (.inr eventually_eq_of_equal_invariants) ω)) = _
        rw [ArithmeticGaloisAction_1.integral_coordinate_skip_index G hk]
        simp only [ArithmeticGaloisAction_1.exists_common_coordinate_indexing, Sum.elim_inr, hj0, add_zero, IntegralBasisPrimeParameters.integral_coordinate_family]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.minor_average_bound hk).trans (ArithmeticGaloisAction_1.card_div_scale_le_quarter hF)
    rw [h_loc_7888] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.log_terms_le_fractional_powers p₀ h_le_7061 (Fin k) (Fin (G.n - k)) eventually_eq_of_equal_invariants hcard (galois_word G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.insert_pivot_index k i.1) i.2) (fun _ _ => C.residue_field_map_factorization_1 _ _ _) (fun _ _ => C.valuation_eval_le_one _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 exists_norm_reduction h_mem_156 h_mem_592
      (G.MonotoneOrbitBounds k) (ArithmeticGaloisAction_1.split_index_type G k) (ArithmeticGaloisAction_1.split_fiber_type G k) (G.X k) (ArithmeticGaloisAction_1.low G k) (ArithmeticGaloisAction_1.high G k)
      (ArithmeticGaloisAction_1.card_split_index_le_exp hF k) (ArithmeticGaloisAction_1.card_split_fiber_le_exp hF k) h_loc_1905
      (ArithmeticGaloisAction_1.split_coordinate_depth G k) (ArithmeticGaloisAction_1.split_residue_coordinates G k) (ArithmeticGaloisAction_1.split_residue_uniformization G hk) (ArithmeticGaloisAction_1.split_inl_related_low G hk)
      (ArithmeticGaloisAction_1.split_inr_related_high G hk) (fun γ => ⟨ArithmeticGaloisAction_1.split_coordinate_depth_lower_bound hF hk γ, ArithmeticGaloisAction_1.card_mul_log_split_coordinate_depth_le hF hk γ⟩)
      (fun P hP => ArithmeticGaloisAction_1.exists_prime_power_approximation hF hk hP) (ArithmeticGaloisAction_1.first_right_depth_scaled_le hF hk eventually_eq_of_equal_invariants hj0) (ArithmeticGaloisAction_1.card_mul_log_orbit_le hF k)
      0 ((G.s : ℕ) : 𝓞 L) h_loc_22390 h_loc_21911 (ArithmeticGaloisAction_1.log_one_add_house_zero_le hF) (ArithmeticGaloisAction_1.log_house_scalar_le hF hk)
      (w.conjugate_integer_family 1 (G.X k)) (G.exi_138 k) h_loc_3155 h_loc_16806 (h_loc_24386 _) h_loc_14750 x x' hx hx'
  · have vS : ∀ v : characteristic_locus → 𝓞 L, G.right_split_coordinates c' k v =
        fun α => α.elim v fun γ => w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ArithmeticGaloisAction_1.prime_coordinate_skip_index G hc' hk (.inl a)).symm
      · exact (ArithmeticGaloisAction_1.prime_coordinate_skip_index G hc' hk (.inr j)).symm
    have h_loc_20002 : Loc (G.small (G.witt_root_polynomial_bounds c') k) := by
      rw [← G.small_set_preimage hc' hk]
      exact (G.small_basis_coordinates_mod hc' hk).1.comp (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1))
    have h_loc_24088 : p₀.1.ι (galois_word G.n τ₀ τ₁ (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.galois_compatibility_2 k hk
      · rw [smul_mul', map_mul, hF.galois_compatibility_2 k hk, zero_mul]
    have h_loc_14960 : thi_100 (fun o => G.small (G.witt_root_polynomial_bounds c') k o ≠ w.conjugate_integer_family 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k (.inr eventually_eq_of_equal_invariants)) o) ≤
        sc.τ / 4 := by
      have e : w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k (.inr eventually_eq_of_equal_invariants)) = G.integral_prime_coordinate c' k (k + 1) := by
        show (fun ω => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k (.inr eventually_eq_of_equal_invariants) ω)) = _
        rw [ArithmeticGaloisAction_1.prime_coordinate_skip_index G hc' hk]
        simp only [ArithmeticGaloisAction_1.exists_common_coordinate_indexing, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (ResidueSums.event_functional_mono fun o h => ?_) ((G.adjoint_residual_sum_le_inv hc' hk).trans (ArithmeticGaloisAction_1.inv_auxiliary_parameter_le hF))
      by_cases h1 : k + 1 < G.n
      · simp only [IntegralBasisPrimeParameters.integral_prime_coordinate, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [IntegralBasisPrimeParameters.integral_prime_coordinate,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.witt_root_polynomial_bounds c') (k + 1) o = (c' : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (G.R o) := by
          simp only [IntegralBasisPrimeParameters.small, show G.n - (k + 1) = 0 by omega, IntegralBasisPrimeParameters.backward_lift, IntegralBasisPrimeParameters.witt_root_polynomial_bounds]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [vS] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.log_terms_le_fractional_powers p₀ h_le_7061 (Fin k) (Fin (G.n - k)) eventually_eq_of_equal_invariants hcard (galois_word G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.insert_pivot_index k i.1) i.2) (fun _ _ => C.residue_field_map_factorization_1 _ _ _) (fun _ _ => C.valuation_eval_le_one _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 exists_norm_reduction h_mem_156 h_mem_592
      (G.MonotoneOrbitBounds k) (ArithmeticGaloisAction_1.split_index_type G k) (ArithmeticGaloisAction_1.split_fiber_type G k) (G.X k) (ArithmeticGaloisAction_1.low G k) (ArithmeticGaloisAction_1.high G k)
      (ArithmeticGaloisAction_1.card_split_index_le_exp hF k) (ArithmeticGaloisAction_1.card_split_fiber_le_exp hF k) h_loc_1905
      (ArithmeticGaloisAction_1.split_index G k) (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k) (ArithmeticGaloisAction_1.shifted_split_residue_uniformization G hc' hk) (ArithmeticGaloisAction_1.shifted_split_inl_related_low G c' hk)
      (ArithmeticGaloisAction_1.shifted_split_inr_related_high G c' hk)
      (fun γ => ⟨ArithmeticGaloisAction_1.split_index_lower_bound hF hk γ, ArithmeticGaloisAction_1.card_mul_log_split_index_le hF hk γ⟩)
      (fun P hP => ArithmeticGaloisAction_1.exists_galois_prime_power_approximation hF hc' hk hP) (ArithmeticGaloisAction_1.first_right_index_scaled_le hF hk eventually_eq_of_equal_invariants hj0) (ArithmeticGaloisAction_1.card_mul_log_orbit_le hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) h_loc_22390 h_loc_24088 (ArithmeticGaloisAction_1.log_one_add_house_zero_le hF)
      (ArithmeticGaloisAction_1.log_house_adjusted_factor_le hF hk hc')
      (w.conjugate_integer_family 1 (G.X k)) (G.small (G.witt_root_polynomial_bounds c') k) h_loc_3155 h_loc_20002 (h_loc_24386 _) h_loc_14960 x x' hx hx'

end com_125.Field.IntegralBasisPrimeParameters
