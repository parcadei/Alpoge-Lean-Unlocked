import P.ExistsHomogeneousSubstitution_M86528
import P.EvalNestedEqAevalSumElim_M60242
import P.UniformBoundOfParameterBounds_M53605
import P.LogResidueNormLeBound_M12920

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104)
open w_arith.V.EffectiveForm_1 (Bounded_1 quot_of_size_height_bound)
open AbcStatement_1 (ht)
open Fintype (card)


private theorem polynomial_boundedness_rules (exists_bihomogeneous_coordinates : EffectiveForm_1.bombieri_lang_height_conjecture_1) {σ τ : Type} :
    (∀ {g g' : ℕ} {P : MvPolynomial σ ℤ}, g ≤ g' → Bounded_1 g P → Bounded_1 g' P) ∧
      (∀ g, Bounded_1 g (0 : MvPolynomial σ ℤ)) ∧ (∀ g, Bounded_1 g (1 : MvPolynomial σ ℤ)) ∧
      (∀ {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ), Bounded_1 g P → Bounded_1 g (rename f P)) ∧
      (∀ {g g' : ℕ} {P Q : MvPolynomial σ ℤ}, Bounded_1 g P → Bounded_1 g' Q → Bounded_1 (g + g') (P * Q)) ∧
      ∀ {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, Bounded_1 g (f i)) →
        Bounded_1 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨fun {g g' P} h hP => (exists_bihomogeneous_coordinates σ τ g g' P P).1 h hP, fun g => (exists_bihomogeneous_coordinates σ τ g g 0 0).2.1, fun g => ?_,
    fun {g P} f hP => (exists_bihomogeneous_coordinates σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f,
    fun {g g' P Q} hP hQ => (exists_bihomogeneous_coordinates σ τ g g' P Q).2.2.2.2.2.2.1 hP hQ,
    fun {g} s f hf => ((exists_bihomogeneous_coordinates σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2⟩
  have h := (exists_bihomogeneous_coordinates σ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem height_bound_const_of_bounded (exists_bihomogeneous_coordinates : EffectiveForm_1.bombieri_lang_height_conjecture_1) {σ : Type} {g : ℕ} {q : MvPolynomial σ ℤ}
    (hq : Bounded_1 g q) : EffectiveForm_1.height_polynomial_bound g (Polynomial.C q) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · exact (polynomial_boundedness_rules (τ := σ) exists_bihomogeneous_coordinates).2.1 g

private theorem height_bound_variable (exists_bihomogeneous_coordinates : EffectiveForm_1.bombieri_lang_height_conjecture_1) {σ : Type} {g : ℕ} (hg : 1 ≤ g) :
    EffectiveForm_1.height_polynomial_bound g (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simpa using hg, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  · exact (polynomial_boundedness_rules (τ := σ) exists_bihomogeneous_coordinates).2.2.1 g
  · exact (polynomial_boundedness_rules (τ := σ) exists_bihomogeneous_coordinates).2.1 g

private theorem index_sum_le_linear_bound {n len i k m f z y : ℕ} (h : n + len + i + k + m * (f + 1) * (z + 1) ≤ y) :
    n + len + (i + 1 + m * (f * 4 + 2)) + m * (f * (2 * z) + 1) + k ≤ 5 * y + 1 := by
  nlinarith [Nat.zero_le (m * z), Nat.zero_le (m * f), Nat.zero_le (m * f * z)]

theorem arithmetic_relation_condition_holds : arithmetic_relation_condition_2 := by
  intro local_log_height power_growth_bound denominator exists_bihomogeneous_coordinates merge sys quot input formula γ ι ζ φ μ κ _ _ _ _ _ _ _ 𝒜 n len y g pro_100 hn hy
    hyg hγ hsize hchain F _ _ J c t a b blo_104 hct hD hβ hρ hza hzb
  classical
  have hμ1 : 0 < card μ := Fintype.card_pos
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : card μ * (card φ + 1) * (card ζ + 1) =
      card μ * card φ * card ζ + card μ * card φ + card μ * card ζ + card μ := by ring
  have h_le_1800 : card φ ≤ card μ * card φ := Nat.le_mul_of_pos_left _ hμ1
  have h_le_4477 : card ζ ≤ card μ * card ζ := Nat.le_mul_of_pos_left _ hμ1
  have hny : n ≤ y := by omega
  have hg1 : 1 ≤ g := by omega
  have hι : card ι ≤ g := by omega
  have hμg : card μ ≤ g := by omega
  have hφg : card φ ≤ g := by omega
  have h_le_1503 : card ζ ≤ g := by omega
  obtain ⟨mono, -, -, -, mul, prod⟩ := polynomial_boundedness_rules (σ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2))
    (τ := μ) exists_bihomogeneous_coordinates
  obtain ⟨h_arg_7381, -, -, -, -, -⟩ := polynomial_boundedness_rules (σ := γ ⊕ ι) (τ := μ) exists_bihomogeneous_coordinates
  obtain ⟨mono₁, -, -, h_arg_7346, -, -⟩ := polynomial_boundedness_rules (σ := Option γ ⊕ IndependentTriple ι φ)
    (τ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) exists_bihomogeneous_coordinates
  have h_loc_8005 : polynomial_degree_bound_2 n g = (n + 3) * g := rfl
  have hng : n * g + card ζ + card φ ≤ polynomial_degree_bound_2 n g := by rw [h_loc_8005]; nlinarith
  have h_le_396 : g ≤ polynomial_degree_bound_2 n g := by rw [h_loc_8005]; nlinarith
  have h_loc_6318 : hom_congruence_of_trace_nondegenerate 0 1 (polynomial_degree_bound_2 n g) + 4 * g = dimension_growth_bound n g := rfl
  have hcover : ∀ j, EffectiveForm_1.FiniteIndexData.invariant_family_polynomial_bounds (polynomial_degree_bound_2 n g) (𝒜.exists_ring_model_of_galois_rat_func j) := fun j =>
    ⟨h_arg_7381 h_le_396 hsize.1, height_bound_variable exists_bihomogeneous_coordinates (by omega), fun f i => height_bound_const_of_bounded exists_bihomogeneous_coordinates (h_arg_7381 h_le_396 (hsize.2.1 j f i)),
      fun f => height_bound_const_of_bounded exists_bihomogeneous_coordinates (h_arg_7381 h_le_396 (hsize.2.2.1 j f))⟩
  choose den cof num hden h_loc_11972 hnum hpres using fun j =>
    sys γ ι ζ φ (𝒜.exists_ring_model_of_galois_rat_func j) (n * g) 0 (polynomial_degree_bound_2 n g) Polynomial.natDegree_X (by omega) (hcover j)
  obtain ⟨ρ', h_arg_9771, h_loc_17569⟩ := exists_bounded_polynomial_lift (ω := μ × (φ × Fin 4 ⊕ Fin 2)) 𝒜.ρ (dimension_growth_bound n g)
    fun i => h_arg_7381 (by omega) (hsize.2.2.2 i)
  have hL := polynomial_parameter_power_bound power_growth_bound hn hny hyg
  have hsL : theta_parameter_bound_2 n y g = (dimension_growth_bound n g + 2) ^ 20 + 4 * hom_congruence_of_trace_nondegenerate 0 1 (polynomial_dimension_bound_3 n g) + 4 + polynomial_parameter_bound_1 y +
      g * hom_congruence_of_trace_nondegenerate 0 1 (polynomial_degree_bound_2 n g) + 2 * dimension_growth_bound n g + g * g + 2 * g + 2 := rfl
  have h_le_6083 : dimension_growth_bound n g ≤ (dimension_growth_bound n g + 2) ^ 20 :=
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _)
  have h_le_6242 : card μ * hom_congruence_of_trace_nondegenerate 0 1 (polynomial_degree_bound_2 n g) ≤ g * hom_congruence_of_trace_nondegenerate 0 1 (polynomial_degree_bound_2 n g) := Nat.mul_le_mul_right _ hμg
  have h_le_3353 : card ι * g ≤ g * g := Nat.mul_le_mul_right _ hι
  refine arithmetic_coordinate_estimate local_log_height denominator exists_bihomogeneous_coordinates (rational_matrix_algebra_extension_condition := fun g => (g + 2) ^ 20) (linear_independent_and_pow_smul_mem_span := fun y => (y + 2) ^ (2 * 10 ^ 19))
    input formula merge 𝒜 n g len (dimension_growth_bound n g) (polynomial_dimension_bound_3 n g) (theta_parameter_bound_2 n y g) (polynomial_parameter_bound_1 y)
    ((polynomial_parameter_bound_1 y + 2) ^ (2 * 10 ^ 19)) ((y + 2) ^ 10 ^ 20) (section_degree g) (((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20))
    pro_100 den cof num ρ' hn hchain hpres h_loc_17569 (by omega)
    ?_ (fun j => ⟨mono₁ (by omega) (hden j), mono₁ (by omega) (h_loc_11972 j), fun l => mono₁ (by omega) (hnum j l)⟩)
    (by rw [hsL]; omega) ?_ (by rw [hsL, polynomial_parameter_bound_1]; omega) ?_ ?_ (fun i => mono (by rw [hsL]; omega) (h_arg_9771 i)) rfl
    (Nat.one_le_pow _ _ (by omega)) ?_ (by rw [polynomial_dimension_bound_3]; omega) (by rw [hsL]; omega) (by rw [hsL]; omega)
    (by rw [hsL]; omega) (by rw [hsL]; omega) hL.1 hL.2
    (fun F _ _ J c t hJ1 hc hct hD => number_field_coefficient_estimate_1 𝒜 quot hsize hγ hι F J c t hJ1 hc hct hD)
    F J c t a b blo_104 hct hD hβ hρ hza hzb
  · have h : g ≤ dimension_growth_bound n g := by omega
    exact ⟨h_arg_7381 h hsize.1, fun j f i => h_arg_7381 h (hsize.2.1 j f i), fun j f => h_arg_7381 h (hsize.2.2.1 j f),
      fun i => h_arg_7381 h (hsize.2.2.2 i)⟩
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      polynomial_parameter_bound_1]
    exact index_sum_le_linear_bound hy
  · refine mono ?_ (prod Finset.univ _ fun j _ => h_arg_7346 (exists_realization_with_prescribed_basis j) (hden j))
    rw [Finset.card_univ, hsL]
    omega
  · intro l
    have h_le_2964 : (Finset.univ.erase l.1).card * hom_congruence_of_trace_nondegenerate 0 1 (polynomial_degree_bound_2 n g) ≤ g * hom_congruence_of_trace_nondegenerate 0 1 (polynomial_degree_bound_2 n g) :=
      Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simpa using hμg))
    refine mono ?_ (mul (h_arg_7346 _ (hnum l.1 l.2)) (prod _ _ fun j _ => h_arg_7346 (exists_realization_with_prescribed_basis j) (hden j)))
    rw [hsL]
    omega
  · rw [polynomial_dimension_bound_3]
    omega

end w_arith.FixedDegree_1
