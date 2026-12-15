module
public import P.SumSqNormInnerMatrixMulVecEq_M43688
public import P.DistLeOfApproxMinimizers_M43750
public import P.FiniteUnionLeSum_M19182
public import P.UniformBasisCoordinates_M00621

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : FiniteSetWithZeroAndFinset} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem projection_finset_sum_eq_zero {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) : (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).mul_volume_ball_le_lintegral_of_circle_average = 0
      rw [← MetricCone.nnreal_zero_smul (0 : w.W.M.F), Mri_100.residue_weight_eq_succ]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [Mri_100.filtration_sum_projection, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem card_galois_eq_card_index (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_eq_finrank_1]
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem truncated_orbit_approximation (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {sc : RationalUltrascale} (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset)
    (C : ProjectiveKobayashiChain g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : PadicComplexValuation L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (ExtendedLieSubalgebraData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.MonotoneOrbitBounds k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, characteristic_locus → mem_of_coordinate_extension w.D (G.MonotoneOrbitBounds k)) (int_109 : ∀ k < G.n, siegel_uniformization_1 (Z k)) (V : Fin G.n → characteristic_locus → 𝓞 L)
    (hV : ∀ k : Fin G.n, V k = w.conjugate_integer_family 1 (Z k)) :
    w.galois_approximation_condition sc (fun i : Fin G.n × (L ≃ₐ[ℚ] L) => (C.S (G.n - i.1) i.2).concatenate_intervals) V
      (prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 => (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y (Z h_arg_3102.1)) := by
  classical
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((ExtendedLieSubalgebraData (G.n - 0) 0 1).names (Z 0) (int_109 0 hnpos))
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have h_loc_15738 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).concatenate_intervals
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun h_arg_3102 => (if h : h_arg_3102.1 < G.n then ⟨h_arg_3102.1, h⟩ else ⟨0, hnpos⟩, h_arg_3102.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω (e i).2 (G.MonotoneOrbitBounds i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => ExtendedLieSubalgebraData (G.n - ((e i).1 : ℕ)) i.1 i.2
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i.1)) =
      prime_power_fiber_scaling_finset_sum s fun h_arg_3102 => (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y (Z h_arg_3102.1) := by
    refine finset_sum_character_congr_1 fun i hi => ?_
    obtain ⟨k, τ'⟩ := i
    show (ExtendedLieSubalgebraData (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (Z k) = _
    rw [he k (hmem _ hi) τ']
  have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
    rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
    rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
    rw [hij.1, hij.2]
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
    rintro ⟨k, τ'⟩ hα
    refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
    rw [he k k.2]
  have ha : ∀ α, nonnegative_function_family_bound sc.n (a α) := fun α => C.chain_intervals_nonnegative_family _ _
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, card_galois_eq_card_index w]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.basis_card_pos.ne')
  have hZ' : ∀ i ∈ s, siegel_uniformization_1 (Z i.1) := fun i hi => int_109 i.1 (hmem i hi)
  have hV' : ∀ i ∈ s, V (e i).1 = w.conjugate_integer_family 1 (Z i.1) := by
    rintro ⟨k, τ'⟩ hi
    rw [he k (hmem _ hi)]
    exact hV ⟨k, hmem _ hi⟩
  have h_le_1129 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.residue_condition_2]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [h_le_1129, h_loc_15738, has_matrix_derivative_at_ratio]
  have h4 : 50 * w.extension_set_of_finset * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.prime_power_condition]
  have key := w.injective_profile_estimate (sc := sc) (q := fun i => G.MonotoneOrbitBounds i.1) s hcard hN1 e hinj a ha0 ha J
    hF.log_terms_le_fractional_powers.2.2.1.2.1 hε₀ (fun i => Z i.1) hZ' V hV' hF.parameter_pos_2 h1 h2 hF.one_le_power hF.prime_residue_compatibility_2 h3 h4
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at key
  exact key

theorem equivariant_approximation_truncation (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {sc : RationalUltrascale} (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset)
    (C : ProjectiveKobayashiChain g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : PadicComplexValuation L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (ExtendedLieSubalgebraData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.MonotoneOrbitBounds k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (γ γ₀ : residue_coordinate_space)
    (hγ : ∀ k < G.n, prime_power_lift_condition_reindex γ (G.X k) = w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * w.conjugate_integer_family 1 G.R o)
    (h_loc_18427 : ∀ k < G.n, thi_100 (fun o => w.conjugate_integer_family 1 (prime_power_lift_condition_reindex γ₀ (w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * w.conjugate_integer_family 1 G.R o)) o ≠
      G.small (w.conjugate_integer_family 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) :
    dist (prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 => (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X h_arg_3102.1))))
      (prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 =>
        (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds h_arg_3102.1) (G.small (G.witt_root_polynomial_bounds 1) h_arg_3102.1 o)) ≤
      20 * sc.e := by
  classical
  have hω : w.GeneratedFunctionAlgebra sc.ω := hF.log_terms_le_fractional_powers.2.2.1.2.1
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_domain
  have extension_size_le : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans w.card_domain_le_bound
  have hc : w.extension_set_of_finset ≤ sc.T := by
    have hlo_156 : w.extension_set_of_finset ^ 10 ≤ sc.T := hF.log_terms_le_fractional_powers.2.2.2
    have : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 10 := le_self_pow₀ extension_size_le (by norm_num)
    linarith
  have h_loc_8640 : G.witt_root_polynomial_bounds 1 = w.conjugate_integer_family 1 G.R := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have trdeg_of_surjective_eval_with_relation := truncated_orbit_approximation w G C hF hnpos ExtendedLieSubalgebraData (fun k => prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X k)))
    (fun k hk => ((G.siegel_uniformization_coordinate_2 hk).prime_power_lift_condition_reindex γ).prime_power_lift_condition_reindex γ₀) (fun α => w.conjugate_integer_family 1 (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X α)))) (fun α => rfl)
  have trdeg_quotient_ker_of_independent_vars := truncated_orbit_approximation w G C hF hnpos ExtendedLieSubalgebraData (fun k o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small (G.witt_root_polynomial_bounds 1) k o))
    (fun k hk => G.small_basis_coordinates_mod (Or.inr rfl) hk) (fun α => G.small (G.witt_root_polynomial_bounds 1) α)
    (fun α => (G.small_set_preimage (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have h_loc_1979 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.residue_condition
  have hτ1 : sc.τ ≤ 1 := by
    have hT : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
    have h_loc_6344 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT]
      have : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.hundred_le_thirtieth_power]
      linarith [sc.hundred_le_thirtieth_power]
    exact sc.tau_eq_1.trans (pow_le_one₀ (div_nonneg sc.ramification_index_pos.le hT.le) h_loc_6344)
  refine com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_approximation_condition.dist_le_of_approx_minimizers w trdeg_of_surjective_eval_with_relation trdeg_quotient_ker_of_independent_vars hω hc (fun α => ?_) (fun P hP => ?_)
  · have h := h_loc_18427 α α.2
    rw [← hγ α α.2, ← h_loc_8640] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    nlinarith
  · have h_loc_14536 : P ∈ w.GermExpressionBound := hω hP
    have hQR : (0 : ℝ) < (G.is_conjugate_at_level : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.is_conjugate_at_level)
    have h_loc_12156 : (G.is_conjugate_at_level : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.scaled_prime_power_le
      have h4 : (1 : ℝ) ≤ w.extension_set_of_finset ^ 4 * G.prime_weight_2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ extension_size_le) G.one_le_value
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.is_conjugate_at_level : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.exists_uniform_witt_lifts P hP
    have h_mem_1963 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.is_conjugate_at_level : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.is_conjugate_at_level : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.is_conjugate_at_level : ℝ)) := by ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.is_conjugate_at_level : ℝ) := by positivity
      have form_nonneg_of_mem : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      nlinarith
    have h_loc_24806 : (P : ℕ) ^ sc.n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ (G.is_conjugate_at_level : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 32 * G.is_conjugate_at_level := (div_le_iff₀ hQR).1 hX
        nlinarith
      exact_mod_cast this.trans h_loc_12156
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.MonotoneOrbitBounds α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    have h_loc_10274 : siegel_uniformization_1 fun o (α : Fin G.n) => G.X α o := by
      have h0 := G.eventually_norm_sub_fderiv_le_second_variable.comp (prime_condition_of_surjective (AddMonoidHom.fst _ _) Prod.fst_surjective)
      exact h0
    obtain ⟨E, hE⟩ := w.large_modulus_coordinate_estimate h_loc_14536 sc.n (q := fun α : Fin G.n => G.MonotoneOrbitBounds α) G.B₀ h_loc_24806 hBN
      (fun α => prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X α))) ((h_loc_10274.prime_power_lift_condition_reindex γ).prime_power_lift_condition_reindex γ₀)
    have hlo_101 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤ sc.τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le h_loc_12156
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.is_conjugate_at_level : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR h_loc_12156
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.tau_pos]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans hlo_101⟩

end com_125.Field.IntegralBasisPrimeParameters
