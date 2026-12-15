import P.ThetaSeriesPolynomialExpansion_M79823
import P.GramFormEqDivergencePow_M65050

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.theta_transformation_of_symplectic_affine_map
open ComplexArithmetic.K NumberFieldEmbeddings_1 Matrix Complex MvPolynomial w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : IntegralSymplecticAffineMap (Fin g)} {κ : ℂ}

def theta_term_2 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (z : Fin g → ℂ) : ℂ :=
  ∑' l, ex (2 * (exists_uniform_model_threshold a l ⬝ᵥ z)) * term Ω a l

theorem theta_scale_identity (h : Ω.IsSymm) (c a : V (Fin g)) :
    trdeg_of_independent_coordinate_polynomials 1 c (EvenAutomorphicFunctionConditions Ω) a = ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a) * theta_term_2 Ω c (eve_101 Ω a) := by
  rw [trdeg_of_independent_coordinate_polynomials, ofReal_one, one_mul, ← glued_value_none h, residue_coordinate_eq, theta_term_2, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun l => by simp only [Option.elim, one_mul]; rw [theta_term_translate_2 h c a l]

theorem theta_term_phase_shift (s : Multiset (Fin g)) (z : Fin g → ℂ) (b : FiniteRelationWitnesses (Fin g) M) :
    theta_partial_derivative s M Ω z b = complex_relation_coefficient b * ∑' l, weighted_degree_1 s (fun j => (l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M) *
      (ex (2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ z)) * term Ω (field_range_le_of_ratios_generate b) l) := by
  rw [theta_partial_derivative, theta_multiderivative_term, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (((l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l := by
    funext j; simp [exists_uniform_model_threshold, field_range_le_of_ratios_generate]
  have k : 2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M) =
      complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2 + (fun i => 2 * (l i : ℂ) + (field_range_le_of_ratios_generate b).1 i) ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2 := by
    simp only [dotProduct, exists_uniform_model_threshold, complex_of_rooted_direction_system, field_range_le_of_ratios_generate, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have k' : (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) =
      exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ z + exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  simp only [theta_series_lattice_term]
  rw [e, complex_relation_coefficient, term, ← ex_add, mul_left_comm, ← ex_add, ex, k']
  congr 2
  linear_combination (Real.pi * I : ℂ) * k

theorem theta_value_eq_coeff_mul_1 (z : Fin g → ℂ) (b : FiniteRelationWitnesses (Fin g) M) :
    theta_partial_derivative 0 M Ω z b = complex_relation_coefficient b * theta_term_2 Ω (field_range_le_of_ratios_generate b) z := by
  rw [theta_term_phase_shift, theta_term_2]
  simp [weighted_degree_1]

theorem theta_derivative_eq_coeff_mul (j : Fin g) (b : FiniteRelationWitnesses (Fin g) M) :
    theta_partial_derivative {j} M Ω 0 b = complex_relation_coefficient b * exists_glued_residue_data Ω (field_range_le_of_ratios_generate b) (some j) := by
  rw [theta_term_phase_shift, residue_coordinate_eq]
  congr 1
  refine tsum_congr fun l => ?_
  simp [weighted_degree_1, exists_uniform_model_threshold, field_range_le_of_ratios_generate, ex_zero_3]

theorem theta_lattice_translation_eq_phase_mul (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (j : Option (Fin g)) :
    exists_glued_residue_data Ω (a + exists_kernel_vector_or_bounded_multiplier l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (exists_kernel_vector_or_bounded_multiplier l)) * exists_glued_residue_data Ω a j := by
  rw [residue_coordinate_eq, residue_coordinate_eq, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (exists_uniform_model_threshold a n) * term Ω a n),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : exists_uniform_model_threshold (a + exists_kernel_vector_or_bounded_multiplier l) n = exists_uniform_model_threshold a (n + l.1) := by
    funext i; simp [exists_uniform_model_threshold, exists_kernel_vector_or_bounded_multiplier]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + exists_kernel_vector_or_bounded_multiplier l).1 i) ⬝ᵥ complex_of_rooted_direction_system (a + exists_kernel_vector_or_bounded_multiplier l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (exists_kernel_vector_or_bounded_multiplier l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ complex_of_rooted_direction_system a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, complex_of_rooted_direction_system, exists_kernel_vector_or_bounded_multiplier, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← ex_add, ← add_assoc, ex_add _ (2 * _),
    ex_even_int, mul_one, add_left_comm]

theorem automorphic_norm_estimate (h : W.IsSymm) (c a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    trdeg_of_independent_coordinate_polynomials 1 (c + exists_kernel_vector_or_bounded_multiplier l) (EvenAutomorphicFunctionConditions W) a = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym c (exists_kernel_vector_or_bounded_multiplier l)) * trdeg_of_independent_coordinate_polynomials 1 c (EvenAutomorphicFunctionConditions W) a := by
  have e := period_entry_translate (Ω := W) (a + c) l none
  rw [period_entry_none h, period_entry_none h] at e
  rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, ← add_assoc, e, ← mul_assoc, ← mul_assoc, ← AdjointGeneratingTriple.determinant_product_equations_add, ← AdjointGeneratingTriple.determinant_product_equations_add]
  congr 2
  rw [AdjointGeneratingTriple.sym_add_left_2, AdjointGeneratingTriple.sym_add_left_2, AdjointGeneratingTriple.sym_skew (exists_kernel_vector_or_bounded_multiplier l) a]
  push_cast
  ring

theorem symplectic_affine_phase_relation (T : IntegralSymplecticAffineMap (Fin g)) (hM : M ≠ 0) (h₄ : 4 ∣ M) :
    ∃ (s : CharacteristicPhaseAction g M) (l : FiniteRelationWitnesses (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)), (∀ b,
      T.map (field_range_le_of_ratios_generate b) + torsion_card_le_degree_pow 2 T.mat_110 = field_range_le_of_ratios_generate (s.map b) + exists_kernel_vector_or_bounded_multiplier (l b) ∧
      s.phase b = complex_relation_coefficient b * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map (field_range_le_of_ratios_generate b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (field_range_le_of_ratios_generate (s.map b)) (exists_kernel_vector_or_bounded_multiplier (l b))) / complex_relation_coefficient (s.map b)) ∧
      ∀ b, congruent_mod_valuation (M / 2) (field_range_le_of_ratios_generate b) 0 → congruent_mod_valuation (M / 2) (field_range_le_of_ratios_generate (s.map b)) 0 := by
  have h₂ : Even M := (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄))
  obtain ⟨γ, hγ, hφ⟩ := T.exists_phase_representation
  have h₁ (b : FiniteRelationWitnesses (Fin g) M) : ∃ (b' : FiniteRelationWitnesses (Fin g) M) (l : _), γ.map (field_range_le_of_ratios_generate b) = field_range_le_of_ratios_generate b' + exists_kernel_vector_or_bounded_multiplier l := by
    obtain ⟨b', l, e⟩ := (((γ.map_relation_iff M _ _).2 (relation_witness_congruent_zero hM dvd_rfl b)).trans
      (γ.map_zero.congruent_of_even_modulus h₂ hM)).projective_sequence_ultrafilter_bound hM
    exact ⟨b', l, by simpa [torsion_card_le_degree_pow, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : congruent_mod_valuation 1 (γ.map (field_range_le_of_ratios_generate b)) (field_range_le_of_ratios_generate (σ b)) := ⟨l b, by simp [hσ, torsion_card_le_degree_pow]⟩
  refine ⟨⟨σ, fun b => complex_relation_coefficient b * γ.phase (field_range_le_of_ratios_generate b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (field_range_le_of_ratios_generate (σ b)) (exists_kernel_vector_or_bounded_multiplier (l b))) /
    complex_relation_coefficient (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, l,
      fun b => ⟨by rw [← hγ, hσ], by dsimp only; rw [hφ]⟩, fun b hb => ?_⟩
  · obtain ⟨b', e⟩ := γ.exists_congruent_witness hM h₂ (relation_witness_congruent_zero hM dvd_rfl b)
    exact ⟨b', eq_of_ratio_field_data ((h₃ b').symm.trans e)⟩
  · have k (b : FiniteRelationWitnesses (Fin g) M) : complex_relation_coefficient b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, relation_factor_pow_eq_one, one_pow]
    have k' : γ.phase (field_range_le_of_ratios_generate b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, AdjointGeneratingTriple.integral_generator_mod_prime, ← torsion_card_le_degree_pow, γ.phase_pow_eq_one M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, period_phase_pow_eq_one hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.map_relation_iff 4 _ _).1 (hq.trans (γ.map_zero.congruent_of_even_modulus (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.integral_condition_of_dvd two_ne_zero (one_dvd 2)).trans ((γ.map_relation_iff 2 _ _).2 hc)⟩
  · have hM2 : M / 2 ≠ 0 := by omega
    have hE : Even (M / 2) := even_iff_two_dvd.2 (Nat.dvd_div_of_mul_dvd (by simpa using h₄))
    exact ((h₃ b).symm.integral_condition_of_dvd hM2 (one_dvd _)).trans
      (((γ.map_relation_iff (M / 2) _ _).2 hb).trans (γ.map_zero.congruent_of_even_modulus hE hM2))

theorem valuation_congruence_iff (hM : 0 < M) (h₂ : 2 ∣ M) (b : FiniteRelationWitnesses (Fin g) M) :
    (∀ j, Even (b.1 j : ℕ) ∧ Even (b.2 j : ℕ)) ↔ congruent_mod_valuation (M / 2) (field_range_le_of_ratios_generate b) 0 := by
  obtain ⟨k, rfl⟩ := h₂
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show 2 * k / 2 = k by omega]
  constructor
  · intro h
    refine ⟨(fun j => ((b.1 j : ℕ) / 2 : ℕ), fun j => ((b.2 j : ℕ) / 2 : ℕ)), ?_⟩
    have e (x : ℕ) (hx : Even x) : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (((x / 2 : ℕ) : ℤ) : ℝ) := by
      have h2 : ((x / 2 : ℕ) : ℝ) * 2 = x := by exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.1 hx)
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ← h2]
      field_simp
    ext j
    · simpa [field_range_le_of_ratios_generate, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier] using e _ (h j).1
    · simpa [field_range_le_of_ratios_generate, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier] using e _ (h j).2
  · rintro ⟨l, hl⟩ j
    have e (x : ℕ) (m : ℤ) (hx : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (m : ℝ)) : Even x := by
      have h1 : (x : ℝ) = 2 * m := by
        push_cast at hx
        field_simp at hx
        linarith
      have h2 : (x : ℤ) = 2 * m := by exact_mod_cast h1
      exact Int.even_coe_nat x |>.1 ⟨m, by omega⟩
    exact ⟨e _ (l.1 j) (by simpa [field_range_le_of_ratios_generate, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier] using congrFun (congrArg Prod.fst hl) j),
      e _ (l.2 j) (by simpa [field_range_le_of_ratios_generate, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier] using congrFun (congrArg Prod.snd hl) j)⟩

def symplectic_affine_factor (T : IntegralSymplecticAffineMap (Fin g)) (Ω W : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : ℂ :=
  complex_of_rooted_direction_system (T.map a).1 ⬝ᵥ eve_101 W (T.map a) - complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a

theorem matrix_period_sign_change (h_mem_2487 : Ω.IsSymm) (hW : W.IsSymm) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, eve_101 W (T.map a) = A *ᵥ eve_101 Ω a) {a a' : V (Fin g)} (ha : eve_101 Ω a' = I • eve_101 Ω a) :
    symplectic_affine_factor T Ω W a' = -symplectic_affine_factor T Ω W a := by
  let β : V (Fin g) → V (Fin g) → ℂ := fun x y => complex_of_rooted_direction_system (T.map x).1 ⬝ᵥ eve_101 W (T.map y) - complex_of_rooted_direction_system x.1 ⬝ᵥ eve_101 Ω y
  have hβ (x y : V (Fin g)) : β x y = (complex_of_rooted_direction_system (T.map x).1 ᵥ* A - complex_of_rooted_direction_system x.1) ⬝ᵥ eve_101 Ω y := by
    simp only [β, hA, dotProduct_mulVec, sub_dotProduct]
  have hsym (x y : V (Fin g)) : β x y = β y x := by
    simp only [β]
    rw [pairing_eq_dot_product_add hW (T.map x) (T.map y), pairing_eq_dot_product_add h_mem_2487 x y, T.sym_map]
    ring
  calc symplectic_affine_factor T Ω W a' = β a' a' := rfl
    _ = (complex_of_rooted_direction_system (T.map a').1 ᵥ* A - complex_of_rooted_direction_system a'.1) ⬝ᵥ (I • eve_101 Ω a) := by rw [hβ, ha]
    _ = I * β a' a := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = I * β a a' := by rw [hsym]
    _ = I * ((complex_of_rooted_direction_system (T.map a).1 ᵥ* A - complex_of_rooted_direction_system a.1) ⬝ᵥ (I • eve_101 Ω a)) := by rw [hβ, ha]
    _ = I * (I * β a a) := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = -symplectic_affine_factor T Ω W a := by rw [← mul_assoc, I_mul_I, neg_one_mul]; rfl

section AdicLiftingConditions
variable {s : CharacteristicPhaseAction g M} {l : FiniteRelationWitnesses (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)}
  (hs : ∀ b, T.map (field_range_le_of_ratios_generate b) + torsion_card_le_degree_pow 2 T.mat_110 = field_range_le_of_ratios_generate (s.map b) + exists_kernel_vector_or_bounded_multiplier (l b) ∧
      s.phase b = complex_relation_coefficient b * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map (field_range_le_of_ratios_generate b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (field_range_le_of_ratios_generate (s.map b)) (exists_kernel_vector_or_bounded_multiplier (l b))) / complex_relation_coefficient (s.map b))
include hs

theorem theta_partial_derivative_map (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) (a : V (Fin g)) (b : FiniteRelationWitnesses (Fin g) M) :
    theta_partial_derivative 0 M Ω (eve_101 Ω a) b =
      κ * s.phase b * ex (symplectic_affine_factor T Ω W a) * theta_partial_derivative 0 M W (eve_101 W (T.map a)) (s.map b) := by
  have e := h.symplectic_transform_formula (field_range_le_of_ratios_generate b) a
  rw [(hs b).1, automorphic_norm_estimate hW.1, theta_scale_identity hW.1, theta_scale_identity h_mem_2487.1] at e
  have hq : ex (symplectic_affine_factor T Ω W a) * ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a) = ex (complex_of_rooted_direction_system (T.map a).1 ⬝ᵥ eve_101 W (T.map a)) := by
    rw [← ex_add, symplectic_affine_factor, sub_add_cancel]
  rw [← hq] at e
  have n0 : complex_relation_coefficient (s.map b) ≠ 0 := AdjointGeneratingTriple.ex_pow_succ_ne_zero _
  rw [theta_value_eq_coeff_mul_1, theta_value_eq_coeff_mul_1, (hs b).2]
  apply mul_left_cancel₀ (ex_ne_zero_2 (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a))
  field_simp
  linear_combination (complex_relation_coefficient b) * e

theorem theta_value_transform_1 (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) (b : FiniteRelationWitnesses (Fin g) M) :
    theta_value_at_level M Ω b = κ * s.null W b := by
  have p0 (X : Matrix (Fin g) (Fin g) ℂ) : eve_101 X (0 : V (Fin g)) = 0 := by
    funext i; simp [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct]
  have e := theta_partial_derivative_map hs h h_mem_2487 hW 0 b
  rw [map_zero, p0, p0, symplectic_affine_factor, map_zero, p0, p0, dotProduct_zero, sub_zero, ex_zero_3,
    mul_one] at e
  rw [theta_value_at_level, theta_value_eq_zero_shift, e, CharacteristicPhaseAction.null, theta_value_at_level,
    theta_value_eq_zero_shift]
  ring

theorem theta_partial_transform (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, eve_101 W (T.map a) = A *ᵥ eve_101 Ω a) (e : FiniteRelationWitnesses (Fin g) M) (j : Fin g) :
    theta_partial_derivative {j} M Ω 0 e = κ * s.phase e * ∑ i, theta_partial_derivative {i} M W 0 (s.map e) * A i j := by
  have n0 : complex_relation_coefficient (s.map e) ≠ 0 := AdjointGeneratingTriple.ex_pow_succ_ne_zero _
  rw [theta_derivative_eq_coeff_mul, h.symplectic_theta_sum_formula h_mem_2487 hW hA, (hs e).1]
  simp only [theta_lattice_translation_eq_phase_mul, theta_derivative_eq_coeff_mul, (hs e).2, mul_assoc, ← Finset.mul_sum]
  field_simp

theorem theta_function_transform_1 (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, eve_101 W (T.map a) = A *ᵥ eve_101 Ω a) (c : FiniteRelationWitnesses (Fin g) M × FiniteRelationWitnesses (Fin g) M) (z : Fin g → ℂ) :
    theta_partial_derivative 0 M Ω z c.1 * theta_partial_derivative 0 M Ω (I • z) c.2 = κ ^ 2 * s.phase c.1 * s.phase c.2 *
      (theta_partial_derivative 0 M W (A *ᵥ z) (s.map c.1) * theta_partial_derivative 0 M W (I • (A *ᵥ z)) (s.map c.2)) := by
  obtain ⟨P, hP⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ : ∃ a, eve_101 Ω a = z := ⟨P.symm z, by rw [← hP]; exact P.apply_symm_apply z⟩
  obtain ⟨a', ha'⟩ : ∃ a', eve_101 Ω a' = I • eve_101 Ω a := ⟨P.symm _, by rw [← hP]; exact P.apply_symm_apply _⟩
  have e1 := theta_partial_derivative_map hs h h_mem_2487 hW a c.1
  have e2 := theta_partial_derivative_map hs h h_mem_2487 hW a' c.2
  rw [hA] at e1
  rw [hA, ha', mulVec_smul] at e2
  have k : ex (symplectic_affine_factor T Ω W a) * ex (symplectic_affine_factor T Ω W a') = 1 := by
    rw [matrix_period_sign_change h_mem_2487.1 hW.1 hA ha', ← ex_add, add_neg_cancel, ex_zero_3]
  rw [e1, e2]
  linear_combination (κ ^ 2 * s.phase c.1 * s.phase c.2 * theta_partial_derivative 0 M W (A *ᵥ eve_101 Ω a) (s.map c.1) *
    theta_partial_derivative 0 M W (I • (A *ᵥ eve_101 Ω a)) (s.map c.2)) * k

end AdicLiftingConditions

end w_arith.AbelianHeights_1.GradedOperatorExpansion.theta_transformation_of_symplectic_affine_map
