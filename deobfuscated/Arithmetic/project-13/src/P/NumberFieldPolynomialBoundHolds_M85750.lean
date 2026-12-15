import P.ExistsPolynomialGlCurveOfNilpotent_M22463

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 inv_forty_mul_sixth_power exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

def integer_log_size_infinite_place_laws : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ log_residue_norm x ∧ log_residue_norm x ≤ lie_hom_of_commutator x ∧ log_residue_norm (x * y) ≤ log_residue_norm x + log_residue_norm y

def number_field_polynomial_hypothesis_1 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (packing_parameter_bound_1 n k : ℝ) * τ l ≤ exists_integral_lift_of_integer n k τ l ∧ exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : augmented_variable_index ι Unit s, 0 ≤ augmented_variable_weight_1 (s := s) n k τ u l ∧ augmented_variable_weight_1 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, augmented_variable_weight_1 (s := s) n k τ u (augmented_variable j () 1) = exists_integral_lift_of_integer n k τ (u j) * level_operator_weight n k

def filtration_condition_2 : Prop := integer_log_size_infinite_place_laws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) →
    M ≠ 0 → log_residue_norm M ≤ k * J →
  (∀ j < s, g j ≤ trace_projected_ad_mul_ad k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ indexed_integral_expression s z u M ∧ log_residue_norm (z (u j)) ≤ diagonal_homeomorph k * J / 4 ∧
    0 ≤ transform_filtered_polynomial k γ j ∧ transform_filtered_polynomial k γ j + 1 / (trace_projected_ad_mul_ad k : ℝ) ≤ g j * (log_residue_norm (z (u j)) / (diagonal_homeomorph k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  indexed_integral_expression s z u M ≠ 0 ∧ log_residue_norm (indexed_integral_expression s z u M) ≤ trace_projected_ad_mul_ad k * (diagonal_homeomorph k * J)

def augmented_coordinate_log_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ inv_forty_mul_sixth_power k * J → (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, augmented_exponents (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤
      augmented_variable_weight_1 (s := s) n k τ u (Sum.inl l) * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates (s := s) n k q J z u c (Sum.inl l)) - augmented_exponents (s := s) n k q J τ z u
        (Sum.inl l) * Real.log q) ≤
      diagonal_homeomorph k * J) ∧
  augmented_exponents (s := s) n k q J τ z u aeval_sum_eq_zero_iff * Real.log q ≤ augmented_variable_weight_1 (s := s) n k τ u aeval_sum_eq_zero_iff * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates (s := s) n k q J z u c aeval_sum_eq_zero_iff) - augmented_exponents (s := s) n k q J τ z u aeval_sum_eq_zero_iff * Real.log q) ≤
        diagonal_homeomorph k * J

def first_pair_augmented_coordinate_bounds : Prop := integer_log_size_infinite_place_laws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ inv_forty_mul_sixth_power k * J → Q' * Real.log q ≤ diagonal_homeomorph k * J →
        (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    augmented_exponents (s := s) n k q J τ z u (augmented_variable j () a) * Real.log q ≤
        augmented_variable_weight_1 (s := s) n k τ u (augmented_variable j () a) * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates (s := s) n k q J z u c (augmented_variable j () a)) - augmented_exponents (s := s) n k q J τ z u
        (augmented_variable j () a) * Real.log q) ≤
      diagonal_homeomorph k * J

def last_pair_augmented_coordinate_bounds : Prop := integer_log_size_infinite_place_laws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ inv_forty_mul_sixth_power k * J → Q' * Real.log q ≤ diagonal_homeomorph k * J → Q' * Real.log (3 + exists_nonneg_error_bound F) ≤
        diagonal_homeomorph k * J →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          exists_nonneg_error_bound F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    augmented_exponents (s := s) n k q J τ z u (augmented_variable j () a) * Real.log q ≤
        augmented_variable_weight_1 (s := s) n k τ u (augmented_variable j () a) * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates (s := s) n k q J z u c (augmented_variable j () a)) - augmented_exponents (s := s) n k q J τ z u
        (augmented_variable j () a) * Real.log q) ≤
      diagonal_homeomorph k * J

def relative_log_height_polynomial_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (integral_transform_congruence Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J →
      Q' + 1 ≤ integral_transform_congruence →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, integral_polynomial_height_condition k integral_transform_congruence J (ρ i)) →
  ∀ i : base_or_paired_fiber_index κ Unit s, integral_polynomial_height_condition (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i)

def comparison_family_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
  (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : base_or_paired_fiber_index κ Unit s,
    aeval (fun l => (augmented_coordinates n k q J z u c l : F) / (q : F) ^ augmented_exponents n k q J τ z u l)
        (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, augmented_coordinates n k q J z u c (block_coordinate_index_1 (ι := ι) s j) = z (u j)

def finite_rank_condition : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R')
    (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (weighted_homogenization (s := s) w E U) =
      weighted_homogenization (s := s) w E (MvPolynomial.map σ U)

def section_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ weighted_polynomial_index n k τ ρ i) ∧
    weighted_polynomial_index n k τ ρ i ≤ (n + 1) * k ^ 3

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 inv_forty_mul_sixth_power exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

private theorem weight_nonneg_of_depth_bound {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (blo_104 : 0 < J)
    (h : lie_hom_of_commutator x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 blo_104
  linarith

theorem polynomial_product_bound_of_estimates (hH : integer_log_size_infinite_place_laws) (hW : number_field_polynomial_hypothesis_1) (hP : filtration_condition_2) : polynomial_product_bound := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M blo_104 hz hu hM h_loc_9014
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => weight_nonneg_of_depth_bound blo_104 (hz l).1
  exact ⟨h_le_4907, (hW ι n s k τ u hn hnk fun l => ⟨h_le_4907 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M blo_104 hz hu hM h_loc_9014⟩

theorem number_field_bound_of_local_estimates (hS : relative_log_height_polynomial_condition) (hV : comparison_family_condition) : lattice_period_condition := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ integral_transform_congruence Q' J z ρ u τ q c blo_104 hQ hτ hρ hq
  obtain ⟨h_mem_816, mat_106⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk integral_transform_congruence Q' J ρ u τ blo_104 hQ hτ (fun i => (hρ i).1) i, h_mem_816 i⟩, mat_106⟩

theorem number_field_bound_of_weight_estimate (hM : finite_rank_condition) (hW : section_condition) : exponent_encoding_condition := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (exists_integral_lift_of_integer n k τ) (weighted_polynomial_index n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [relativeLogHeight_1]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open NumberField

namespace RingOfIntegers_2

theorem arithmetic_product_nonneg (a : ℤ) : 0 ≤ derivation_finset_prod a := Real.log_nonneg (le_max_left _ _)

theorem integer_height_mul_le (a b : ℤ) : derivation_finset_prod (a * b) ≤ derivation_finset_prod a + derivation_finset_prod b := by
  unfold derivation_finset_prod
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem abs_norm_le_house_pow_finrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

end RingOfIntegers_2

open RingOfIntegers_2 in
theorem number_field_polynomial_bound_holds_6 : integer_log_size_infinite_place_laws := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnnorm]
  · exact div_nonneg (arithmetic_product_nonneg _) hd.le
  · unfold log_residue_norm w_arith.translated_modular_norm.lie_hom_of_commutator derivation_finset_prod
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((abs_norm_le_house_pow_finrank x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold log_residue_norm
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (integer_height_mul_le _ _) hd.le

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable packing_parameter_bound_1 inv_forty_mul_sixth_power exists_integral_lift_of_integer diagonal_homeomorph level_operator_weight augmented_variable_weight weighted_degree)

namespace IntegralPolynomials_3

theorem packing_parameter_cast (n k : ℕ) : (packing_parameter_bound_1 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [packing_parameter_bound_1]

theorem lift_le_mul_sq {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold exists_integral_lift_of_integer
  rw [Nat.ceil_le, packing_parameter_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem polynomial_weight_bounds (k : ℕ) (hk : 1 ≤ k) : 0 < inv_forty_mul_sixth_power k ∧ inv_forty_mul_sixth_power k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have abv_100 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold inv_forty_mul_sixth_power
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem packing_reciprocal_bounds (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (packing_parameter_bound_1 n k : ℝ) ∧ 1 / (packing_parameter_bound_1 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_loc_9582 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [packing_parameter_cast]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h_loc_9582⟩

theorem four_le_diagonal_scale (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ diagonal_homeomorph k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [diagonal_homeomorph, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem scaled_ratio_mem_quarter_interval (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / diagonal_homeomorph k ∧ a / diagonal_homeomorph k ≤ 1 / 4 := by
  have h4 := four_le_diagonal_scale k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem level_weight_bounds (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ level_operator_weight n k ∧ level_operator_weight n k ≤ 1 / 4 := by
  have := polynomial_weight_bounds k hk
  have := packing_reciprocal_bounds n k hk
  exact scaled_ratio_mem_quarter_interval k hk (by linarith) (by linarith)

theorem level_operator_weight_bound_1 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have polynomial_extension : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold level_operator_weight inv_forty_mul_sixth_power diagonal_homeomorph
    rw [packing_parameter_cast]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := scaled_ratio_mem_quarter_interval k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity)
      (by linarith)
  simpa [diagonal_homeomorph] using this.2

theorem lift_mul_weight_bounds {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (exists_integral_lift_of_integer n k τ l : ℝ) * level_operator_weight n k ∧ (exists_integral_lift_of_integer n k τ l : ℝ) * level_operator_weight n k ≤
        1 / 4 := by
  have ht := level_weight_bounds n k hk
  have hκ : (exists_integral_lift_of_integer n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast lift_le_mul_sq n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (exists_integral_lift_of_integer n k τ l : ℝ) * level_operator_weight n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := level_operator_weight_bound_1 n k hk hnk

theorem weighted_degree_variable {ι : Type} (w : ι → ℕ) (i : ι) : weighted_degree w (X i : MvPolynomial ι ℤ) = w i := by
  simp [weighted_degree, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end IntegralPolynomials_3

open IntegralPolynomials_3 in
theorem lift_and_augmented_weight_bounds : number_field_polynomial_hypothesis_1 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := level_weight_bounds n k hk
  have he := polynomial_weight_bounds k hk
  have hr := packing_reciprocal_bounds n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, lift_le_mul_sq n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact lift_mul_weight_bounds n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [augmented_variable_weight_1, augmented_variable_weight, indexed_variable_family, weighted_degree_variable] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [four_le_diagonal_scale k hk])
      · simpa [one_div] using lift_mul_weight_bounds n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using scaled_ratio_mem_quarter_interval k hk (a := 1 / 4 + inv_forty_mul_sixth_power k) (by linarith) (by linarith)
      · simpa [one_div] using scaled_ratio_mem_quarter_interval k hk (a := 1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) (by linarith)
            (by linarith)
  · simp [augmented_variable_weight_1, augmented_variable_weight, augmented_variable, indexed_variable_family, weighted_degree_variable]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (trace_projected_ad_mul_ad diagonal_homeomorph transform_filtered_polynomial)

namespace IntegralGenerators_3

variable {F : Type} [Field F] [NumberField F]

theorem log_residue_norm_zero (hH : integer_log_size_infinite_place_laws) : log_residue_norm (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by simp [w_arith.translated_modular_norm.lie_hom_of_commutator, NumberField.house]
  linarith

theorem log_residue_norm_prod_le (hH : integer_log_size_infinite_place_laws) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    log_residue_norm (M * ∏ i ∈ Finset.range t, f i) ≤ log_residue_norm M + ∑ i ∈ Finset.range t, log_residue_norm (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end IntegralGenerators_3

open IntegralGenerators_3 in
theorem number_field_coefficient_estimate : filtration_condition_2 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M blo_104 hz hg hM h_loc_9014
  have matrix_comparison_of_local_data : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast matrix_comparison_of_local_data
  have h_lt_380 : (0 : ℝ) < k := by linarith
  have h_ne_210 : (k : ℝ) ≠ 0 := ne_of_gt h_lt_380
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr h_lt_380
  have hL : ∀ j, 0 ≤ log_residue_norm (z (u j)) ∧ log_residue_norm (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have eva_108 : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, log_residue_norm_zero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : indexed_integral_expression s z u M ≠ 0 := by
    unfold indexed_integral_expression
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact eva_108 j j.isLt
  have aev_102 : ((diagonal_homeomorph k : ℕ) : ℝ) = 4 * k := by simp [diagonal_homeomorph]
  have h_loc_3057 : ((trace_projected_ad_mul_ad k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trace_projected_ad_mul_ad]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨h_ne_zero_181, h_ne_zero_669, hγ'⟩ := hg j hj
    have h_loc_20522 : (0 : ℝ) < 4 * k := by linarith
    have e1 : transform_filtered_polynomial k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [transform_filtered_polynomial, aev_102]
    refine ⟨?_, eva_108 j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans h_ne_zero_181 (le_trans (Nat.le_self_pow (by norm_num) k)
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold indexed_integral_expression
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i))
          (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [aev_102]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) h_loc_20522.le
    · have e2 : (g j : ℝ) * (log_residue_norm (z (u j)) / ((diagonal_homeomorph k : ℕ) * J)) =
          (g j * (log_residue_norm (z (u j)) / J)) / (4 * k) := by
        rw [aev_102]; field_simp
      rw [e1, e2, h_loc_3057]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) =
          (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have valuation_condition_of_analytic_hypotheses : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have h_loc_18716 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have height_ratio_le : (γ j + 1 / k) / (4 * k) ≤ (g j * (log_residue_norm (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have h_loc_1625 : log_residue_norm (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ blo_104]; linarith [(hL j).2]
      have h_le_6069 : 0 ≤ log_residue_norm (z (u j)) / J := div_nonneg (hL j).1 blo_104.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast h_ne_zero_181
      have := mul_le_mul hgk h_loc_1625 h_le_6069 (by linarith)
      nlinarith
  · have h_loc_12207 : log_residue_norm (indexed_integral_expression s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold indexed_integral_expression
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (log_residue_norm_prod_le hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, log_residue_norm (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [h_loc_3057, aev_102]
    have h_loc_4624 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right h_loc_4624 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open MvPolynomial

theorem map_cell_measure : finite_rank_condition := by
  intro ι s R R' _ _ σ w E U
  unfold weighted_homogenization
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end
