import P.PlaceBoundConstMul_M30367
import P.AdicLiftingMul_M30466

noncomputable section
namespace w_arith.EffectiveForm_1.FiniteSupportSpan
open IntermediateFieldIndependence_2 IdealGenerators_1
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : Bou_101)
include L

theorem theta_translate_mono {E E' : CartierDivisor k K} (h : ∀ P, E P ≤ E' P) : galois_double_theta_translate k E ≤ galois_double_theta_translate k E' := by
  intro f hf
  rw [L.algebraic_extension_condition_1 k K] at hf ⊢
  exact fun P => place_order_antitone L (hf P) (by linarith [h P])

theorem section_finrank_mono {E E' : CartierDivisor k K} (h : galois_double_theta_translate k E ≤ galois_double_theta_translate k E') :
    Module.finrank k (galois_double_theta_translate k E) ≤ Module.finrank k (galois_double_theta_translate k E') := by
  haveI := L.field_algebra_condition_18 k K E'
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

theorem sections_zero_eq_span_one : galois_double_theta_translate k (0 : CartierDivisor k K) = Submodule.span k {1} := by
  ext f
  rw [L.algebraic_extension_condition_1 k K, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := L.field_algebra_condition_20 k K f fun P => by simpa using h P
    exact ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩ P
    rw [← Algebra.algebraMap_eq_smul_one]
    simpa using constant_regular_at_place L P c

theorem finrank_zero_divisor_space : Module.finrank k (galois_double_theta_translate k (0 : CartierDivisor k K)) = 1 := by
  rw [sections_zero_eq_span_one L]; exact finrank_span_singleton one_ne_zero

theorem exists_padic_frame : Nonempty (Frame k K) := by
  obtain ⟨x, hx, _⟩ := (inferInstance : IsCurveFunctionField k K).group_scheme_of_fiber_conditions
  have not_countable_image_ball : ∀ c : k, x ≠ algebraMap k K c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.continuous_polynomial_eq k K x not_countable_image_ball
  exact ⟨⟨x, D, hD⟩⟩

theorem finrank_frame_eq_genus (X : Frame k K) : Module.finrank k (X.R 1 0) = prime_matrix_condition_of_siegel_geometry k K := by
  have h := L.chart_compatibility k K X X.K
  rw [sub_self, finrank_zero_divisor_space L, L.algebraic_extension_condition_2 k K X] at h
  show Module.finrank k (galois_double_theta_translate k ((1 : ℤ) • X.K + 0)) = prime_matrix_condition_of_siegel_geometry k K
  rw [one_smul, add_zero]
  omega

theorem frame_ext (X Y : Frame k K) (h : X.x = Y.x) : X = Y := by
  have hD := L.field_algebra_condition_10 k K X.D Y.D X.x X.hD
  rw [h, Y.hD, one_smul] at hD
  obtain ⟨x1, D1, h1⟩ := X
  obtain ⟨deformed_anticommutator, D2, h2⟩ := Y
  simp only at h hD
  subst h; subst hD; rfl

theorem exists_function_with_unique_zero_place (P : Place_1 k K) :
    ∃ f : K, frobenius_filtration_independence_bound k f ≤ prime_matrix_condition_of_siegel_geometry k K + 1 ∧ ∀ Q : Place_1 k K, Q.finrank_le_sum_local_contributions 1 f ↔ Q = P := by
  obtain ⟨X⟩ := exists_padic_frame (k := k) (K := K) L
  let E : CartierDivisor k K := Finsupp.single P ((prime_matrix_condition_of_siegel_geometry k K : ℤ) + 1)
  have exists_weighted_homogeneous_monic_relation : E.finrank_adjoin_le_card_of_galois_labels = (prime_matrix_condition_of_siegel_geometry k K : ℤ) + 1 := by
    simp only [E, CartierDivisor.finrank_adjoin_le_card_of_galois_labels]; rw [Finsupp.sum_single_index rfl]
  have h_loc_4634 := L.chart_compatibility k K X E
  rw [exists_weighted_homogeneous_monic_relation] at h_loc_4634
  have hnot : ¬ galois_double_theta_translate k E ≤ Submodule.span k {1} := by
    intro hle
    have h1 := section_finrank_mono (k := k) (K := K) L (E := E) (E' := 0)
      (by rwa [sections_zero_eq_span_one (k := k) (K := K) L])
    rw [finrank_zero_divisor_space (k := k) (K := K) L] at h1
    omega
  obtain ⟨h, hh, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have log_height_linear_family : h ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have hreg : ∀ Q, Q ≠ P → 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le h := by
    intro Q hQ
    have := (L.algebraic_extension_condition_1 k K E h).mp hh Q
    rcases this with h1 | h1
    · exact absurd h1 log_height_linear_family
    simpa [E, Finsupp.single_apply, hQ, Ne.symm hQ] using h1
  have h_loc_23654 : P.valuation_pow_degree_le_of_total_degree_le h < 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨c, hc'⟩ := L.field_algebra_condition_20 k K h fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]; exact Or.inr hc
      · exact Or.inr (hreg Q hQ)
    apply hn
    rw [hc', Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  refine ⟨h⁻¹, ?_, fun Q => ?_⟩
  · rw [filtration_bound_inv L]
    refine (pole_degree_le_iff_exists_effective_divisor L h (prime_matrix_condition_of_siegel_geometry k K + 1)).mpr ⟨E, ?_, ?_, hh⟩
    · rw [Finsupp.le_def]; intro Q
      simp only [E, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    · rw [exists_weighted_homogeneous_monic_relation]; push_cast; exact le_refl _
  · rw [order_bound_iff_le_order L (inv_ne_zero log_height_linear_family), valuation_exponent_inv_3 L log_height_linear_family]
    constructor
    · intro h1
      by_contra hQ
      have := hreg Q hQ
      omega
    · rintro rfl; omega

theorem exists_bounded_uniformizer (P : Place_1 k K) : ∃ u : K, frobenius_filtration_independence_bound k u ≤ 2 * prime_matrix_condition_of_siegel_geometry k K + 1 ∧ P.valuation_pow_degree_le_of_total_degree_le u = 1 := by
  haveI : Infinite (Place_1 k K) := L.algebraic_field_condition_1 k K
  obtain ⟨Q, hQ⟩ := exists_ne P
  let E' : CartierDivisor k K := Finsupp.single Q (2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) + 1)
  let E : CartierDivisor k K := E' - Finsupp.single P 1
  have h_loc_5202 : E P = -1 := by simp [E, E', Finsupp.single_apply, hQ]
  have h_loc_18923 : ∀ R, E R ≤ E' R := by
    intro R
    have : 0 ≤ Finsupp.single P (1 : ℤ) R := by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    simp only [E, Finsupp.sub_apply]; linarith
  have h_le_2070 : E'.finrank_adjoin_le_card_of_galois_labels = 2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) + 1 := by
    simp only [E', CartierDivisor.finrank_adjoin_le_card_of_galois_labels]; rw [Finsupp.sum_single_index rfl]
  have exists_weighted_homogeneous_monic_relation : E.finrank_adjoin_le_card_of_galois_labels = 2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) := by
    simp only [E, CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring
  have hnb := L.finsupp_condition k K E P (by rw [exists_weighted_homogeneous_monic_relation])
  have hnot : ¬ galois_double_theta_translate k E ≤ galois_double_theta_translate k (E - Finsupp.single P 1) := by
    intro hle; have := section_finrank_mono L hle; omega
  obtain ⟨u, hu, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have hu0 : u ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have h1 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le u := by
    rcases (L.algebraic_extension_condition_1 k K E u).mp hu P with h | h
    · exact absurd h hu0
    rw [h_loc_5202] at h; omega
  have h2 : P.valuation_pow_degree_le_of_total_degree_le u < 2 := by
    by_contra hc
    push_neg at hc
    apply hn
    rw [L.algebraic_extension_condition_1 k K]
    intro R
    by_cases hR : R = P
    · rw [hR]; right
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_pos rfl, h_loc_5202]; omega
    · have := (L.algebraic_extension_condition_1 k K E u).mp hu R
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hR), sub_zero]
      exact this
  refine ⟨u, ?_, by omega⟩
  refine (pole_degree_le_iff_exists_effective_divisor L u _).mpr ⟨E', ?_, ?_, theta_translate_mono L h_loc_18923 hu⟩
  · rw [Finsupp.le_def]; intro R
    simp only [E', Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  · rw [h_le_2070]; push_cast; exact le_refl _

theorem exists_uniformizer_regular_quotient (X : Frame k K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : Place_1 k K, ∃ u : K, P.valuation_pow_degree_le_of_total_degree_le u = 1 ∧ P.finrank_le_sum_local_contributions 0 (φ / X.D u ^ w) := by
  have key : ∀ (P : Place_1 k K) (u : K), P.valuation_pow_degree_le_of_total_degree_le u = 1 →
      (P.finrank_le_sum_local_contributions (-((w : ℤ) * X.K P)) φ ↔ P.finrank_le_sum_local_contributions 0 (φ / X.D u ^ w)) := by
    intro P u hu
    obtain ⟨IsTraceDualFrame, h_loc_14607⟩ := L.continuous_polynomial_eq k K u (uniformizer_ne_constant_1 L hu)
    have hsplit : X.D X.x = X.D u * IsTraceDualFrame X.x := by
      have h := L.field_algebra_condition_10 k K IsTraceDualFrame X.D u h_loc_14607
      conv_lhs => rw [h]
      rw [Derivation.smul_apply, smul_eq_mul]
    rw [X.hD] at hsplit
    have eva_108 : X.D u ≠ 0 := left_ne_zero_of_mul_eq_one hsplit.symm
    have hK := L.field_extension_condition_11 k K X P u hu
    by_cases h0 : φ = 0
    · subst h0; simp [Place_1.finrank_le_sum_local_contributions]
    rw [order_bound_iff_le_order L h0, order_bound_iff_le_order L (div_ne_zero h0 (pow_ne_zero _ eva_108)),
      ord_div L h0 (pow_ne_zero _ eva_108), valuation_exponent_pow L eva_108, hK]
    simp only [mul_neg, neg_neg]
    constructor <;> intro h <;> linarith
  show φ ∈ galois_double_theta_translate k ((w : ℤ) • X.K + 0) ↔ _
  rw [L.algebraic_extension_condition_1 k K]
  constructor
  · intro h P
    obtain ⟨u, hu⟩ := L.algebraic_extension_condition_3 k K P
    exact ⟨u, hu, (key P u hu).mp (by simpa using h P)⟩
  · intro h P
    obtain ⟨u, hu, h1⟩ := h P
    simpa using (key P u hu).mpr h1

end w_arith.EffectiveForm_1.FiniteSupportSpan
