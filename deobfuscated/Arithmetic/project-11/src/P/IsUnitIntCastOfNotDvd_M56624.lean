import P.UniformizationUpdateAddMul_M34718
import P.FiniteLogEstimate_M70770
import P.FiniteResidueCriterion_M14673
import P.UniformizationCoord_M98738
import P.AbsCoordinateLe_M64786
import P.DistNormalizedEqAbsShift_M98400
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.FiniteWeights_6

open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExplicitBounds_1.meromorphic_valuation_condition_2

def residue_class_condition_8 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → residue_measure} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ConfigurationTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ}
        (S : PrimeCutoffData d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.type_a_weight_parity_condition y → prime_cutoff_bound S Z a y e p m →
    weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.scale_power_ceiling ∧
        2 * H < S.scale_power_ceiling → F.BoundedAdjointLattice s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n S.κ (fun j => a (γ, j)) + S.prime_sum_term k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.prime_cutoff_weight S / S.η + 2 * (k + 1) * T
    prime_cutoff_bound S (residue_pair_transform Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.finsum_eq_finsum_fibers s) (δ / k + √(2 * μ /
        k))
        (p - π') m' ∧
      ∀ m'', SmoothHomogeneousFamily S Z (p - π') m'' → m' + m'' < S.finite_place_sum_bound.card →
        k * prime_cutoff_pairing S a 0 ^ 2 - μ - δ * prime_cutoff_pairing S a 0 ≤ isi_100 (F.finsum_eq_finsum_fibers s).exists_maximal_ideal_of_valuation * prime_cutoff_pairing S a 0 ∧
            isi_100 (F.finsum_eq_finsum_fibers s).exists_maximal_ideal_of_valuation ≤ k * prime_cutoff_pairing S a 0 + δ

private theorem is_unit_int_cast_of_not_dvd (P : Nat.Primes) (n : ℕ) {b : ℤ}
    (h : ¬ ((P : ℕ) : ℤ) ∣ b) : IsUnit (b : ZMod ((P : ℕ) ^ n)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp P.2).coprime_iff_not_dvd.2 h).pow_left

private theorem prime_cutoff_coordinate_estimate {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → residue_measure} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
    (F : ConfigurationTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) {P : Nat.Primes} (hP : P ∈ S.finite_place_sum_bound) (hn : 0 < n) (hαγ : α ≠ γ)
    (hk : 0 < k) (h_loc_4741 : 2 * k + 8 ≤ S.scale_power_ceiling)
    (hint : weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)))
    (h_loc_10707 : ∀ (g : configuration_permutation_subgroup) E, modular_event_bound ((P : ℕ) ^ n) (permute_configuration_1 g Z) E p →
      dist (A.map_105 P (g • y)) (S.exists_nonsingular_derivative_matrix P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective fun v => (N v : ZMod P))
    (h_loc_10644 : dist (A.map_105 P (F.finsum_eq_finsum_fibers s)) (perfect_field_interpolant (K := AlgebraicClosure (ZMod P)) P
      (fun v => residue_point_over_closure (N v : ZMod P)) (fun v => A.map_105 P (F.integral_tuple_of_filtration.z v))
        (residue_point_over_closure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : modular_event_bound ((P : ℕ) ^ n) Z E (p - π')) :
    let adjoin_complex_parameters := Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := isi_100 (S.exists_nonsingular_derivative_matrix P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n S.κ (fun j => a (γ, j)) +
      S.prime_sum_term k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ matrix_family_bilinear_form (A.map_105 P (F.finsum_eq_finsum_fibers s)) (S.exists_nonsingular_derivative_matrix P adjoin_complex_parameters a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.map_105 P (F.finsum_eq_finsum_fibers s)) (S.exists_nonsingular_derivative_matrix P adjoin_complex_parameters a) ≤ δ / k + √(2 * μ / k) ∧
      isi_100 (A.map_105 P (F.finsum_eq_finsum_fibers s)) ≤ k * r + δ := by
  refine prime_residue_estimate_12 (P : ℕ) (A.res P) n (S.exists_nonsingular_derivative_matrix P) S.κ S.κ₁ S.lam α γ a k _ e _ E N s.1 s.2
    _ _ (S.local_bound P hP) (S.stable_lift_of_fibre_and_high P hP α γ a k hαγ hint h_loc_4741) hn hαγ hk hE.1 hinj hnd
    (fun v => ?_) h_loc_10644
  have h_loc_6955 := finite_residue_principle _ Z E (p - π') α γ 1 (N v) hE hαγ
      (by rw [Int.cast_one]; exact isUnit_one)
  have h_cont_63 := residue_measure_formula _ _ _ _ _ π' h_loc_6955 (residue_family_comparison_symm _ _ _ (F.uniform_polynomial_criterion_of_ne v))
  rw [sub_add_cancel] at h_cont_63
  simpa only [Int.cast_one, one_mul, F.point_eq_translation_smul] using h_loc_10707 (F.translation v) _ h_cont_63

theorem finite_residue_index_condition : residue_class_condition_8 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ h_loc_20694 _ hrep hint hk projection_intertwines_matrix hadm hT
    δ μ m'
  obtain ⟨h_loc_4741, h_loc_530⟩ := projection_intertwines_matrix
  obtain ⟨B, hB, hlo_168⟩ := prime_cutoff_condition_holds S _ _ _ _
    (prime_residue_fiber_condition_holds S Z _ y e p m hrep (finite_prime_measure_estimate S a).1 h_loc_20694)
    (finite_log_estimate_2 F S s T hadm h_loc_530 hT)
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP h_loc_24806 E' hle_121 => ?_⟩, fun m'' extended_function_family hcard => ?_⟩
  · obtain ⟨h_loc_10707, hnd, hinj, -, h_loc_10644⟩ := hlo_168 P hP h_loc_24806
    obtain ⟨E, hE, rfl⟩ :=
      residue_measure_criterion _ Z E' (p - π') α γ s.2 s.1 hαγ (is_unit_int_cast_of_not_dvd P n
          hnd) hle_121
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2]
    exact (prime_cutoff_coordinate_estimate F S s a e p hP hn hαγ hk h_loc_4741 hint h_loc_10707 hnd hinj h_loc_10644 E hE).2.1
  · obtain ⟨P, hP, ⟨h_loc_10707, hnd, hinj, -, h_loc_10644⟩, E, hE⟩ :=
      prime_number_bound S _ _ (prime_cutoff_condition_holds S _ _ _ _ ⟨B, hB', hlo_168⟩ extended_function_family) hcard
    obtain ⟨hei_109, -, height_linear_forms_le⟩ :=
      prime_cutoff_coordinate_estimate F S s a e p hP hn hαγ hk h_loc_4741 hint h_loc_10707 hnd hinj h_loc_10644 E hE
    have h_mem_2178 := (finite_residue_principle _ Z E (p - π') α γ s.2 s.1 hE hαγ
      (is_unit_int_cast_of_not_dvd P n hnd)).1
    generalize Function.update E α (fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω +
      (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω) = adjoin_complex_parameters at hei_109 h_mem_2178
    rw [(prime_measure_uniformity_holds S P E a a hP hE.1).2.1] at hei_109 height_linear_forms_le
    refine ⟨hei_109.trans ?_, (Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.mass _).trans
      ((DenseRationalPlaceSystem.integrality_test_map_residue P _).symm.trans_le height_linear_forms_le)⟩
    rw [← (prime_measure_uniformity_holds S P adjoin_complex_parameters a a hP h_mem_2178).2.1, ← DenseRationalPlaceSystem.integrality_test_map_residue P, PrimeLocalAnalysis.Lift.map_residue_centered]
    have hip := Mri_100.bilinear_form_centered (L := (A.res P).M.Sub Unit) (A.res P).mass
      (A.map_105 P (F.finsum_eq_finsum_fibers s)) (S.exists_nonsingular_derivative_matrix P adjoin_complex_parameters a)
    rw [(S.local_bound P hP).mean _ a h_mem_2178, mul_zero, sub_zero] at hip
    rw [← hip]
    exact (le_abs_self _).trans ((abs_bilinear_form_le_1 _ _).trans
      (mul_le_mul_of_nonneg_left
        (Mri_100.size_le_of_bounded_filtration (L := (A.res P).M.Sub Unit) (A.res P).mass _) (matrix_norm_nonneg _)))

end ExplicitBounds_1.FiniteWeights_6
