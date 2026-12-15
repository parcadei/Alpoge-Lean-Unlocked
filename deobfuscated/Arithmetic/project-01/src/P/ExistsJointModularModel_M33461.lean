module
public import P.AuxiliaryRelationPolynomial_M00268
public import P.MulMemWeightFiltrationAdd_M90869

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Height Module number_field_polynomial_2
  RealPolynomialFamily

private theorem polynomial_splitting_consequence {𝒞 : Cone} {d₀ d' g e b a a' k p₁ p₂ : ℕ} {a₀ : 𝒞.θ}
    {α : 𝒞.A} {exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (hlo_136 : Ideal.span (exists_finite_bihomogeneous_relations : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I)
    (hgp : auxiliary_relation_vanishing_iff) (hsplit : intermediate_field_condition_2) (h_mem_1423 : number_field_extension_condition_145)
    (local_valuation_transfer_of_variable_family : skolem_sign_condition_3) (hnz : skolem_sequence_condition_1)
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) (PrimeLocalAnalysis.padic_matrix_set_transform p), (∀ j, 𝒞.DifferentialGenericPoint (x j)) →
        ∃ P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth, 𝒞.cone_polynomial_condition p g e b P ∧
          ∀ j, ∃ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth, 𝒞.cone_polynomial_condition p g e b P →
        ∀ c : Bool, ∃ R, local_atlas_condition_1 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : number_field_polynomial_2 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, has_left_tag true l → τ l = τ₀) (h_loc_6163 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hab : a * b ≤ k) (hka : a' + 2 ≤ k)
    (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : number_field_polynomial_2 𝒞 d₀ d' => 2),
      P ∈ weight_filtration_1 p _ _ 1 k ∧ R ∈ weight_filtration_1 p _ _ 1 k ∧ P ∈ weight_filtration_1 p _ _ τ (a' * τ₀) ∧
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S),
        (∀ j, aeval x (auxiliary_relation_polynomial_1 (d₀ := d₀) (d' := d') exists_finite_bihomogeneous_relations g e a a' j) = 0) →
        IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x P = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 2)) * R) := by
  classical
  set x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') (PrimeLocalAnalysis.padic_matrix_set_transform p) := integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ζ with hx
  have h_loc_8005 : ∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, aeval_integer_witt_lift, hζ i, Int.cast_zero]
  have hunit : IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, aeval_integer_witt_lift, witt_int_cast_coeff_zero, isUnit_iff_ne_zero]
    intro h
    exact hM ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p _).mp h)
  have h_loc_22375 : (X (den true) : indexed_int_mv_polynomial 𝒞 d₀ d') ∣
      theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold theta_parameter_polynomial
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have h_loc_18827 : transform_polynomial (weighted_coeff (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frame_rank_coordinates true) (𝒞.Δ α))) ∣ theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold theta_parameter_polynomial
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := unit_constant_of_dvd h_loc_22375 x hunit
    rwa [aeval_X] at this
  have hΔ := unit_constant_of_dvd h_loc_18827 x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (PrimeLocalAnalysis.padic_matrix_set_transform p) x hunit
  have scaled_root_bound : ∀ σ, ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.DifferentialGenericPoint (lift_witt_coordinates true x (ρ σ)) := fun σ =>
    h_mem_1423 𝒞 d₀ d' g α p (PrimeLocalAnalysis.padic_matrix_set_transform p) x (ρ σ) (fun i => h_loc_8005 (Sum.inl (true, i))) hden hΔ
      (scaled_root_bound σ)
  obtain ⟨P, h_arg_14488, h_arg_3374⟩ := hp₁ p (by omega) (fun σ => lift_witt_coordinates true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P h_arg_14488 true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P h_arg_14488 false
  have h_loc_23462 : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 4)) * disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 3)) * R' +
    disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_weight_filtration_mono_2 (by linarith) hR.1
  · have h4 := lifted_variable_mem_weight_filtration_one (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (exists_alg_closed_valuation_extension 4 : number_field_polynomial_2 𝒞 d₀ d')
    have h3 := lifted_variable_mem_weight_filtration_one (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (exists_alg_closed_valuation_extension 3 : number_field_polynomial_2 𝒞 d₀ d')
    have h5 := lifted_variable_mem_weight_filtration_one (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (exists_alg_closed_valuation_extension 5 : number_field_polynomial_2 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact mem_weight_filtration_mono_2 (by linarith)
        (RealPolynomialFamily.mul_mem_weight_filtration_add_2 (RealPolynomialFamily.mul_mem_weight_filtration_add_2 h4 h3) hR'.1)
    · exact mem_weight_filtration_mono_2 (by linarith) (RealPolynomialFamily.mul_mem_weight_filtration_add_2 h5 hR.1)
  · rw [mul_comm]
    exact mem_filtration_of_constant_weight hR.1 hR.2.1 hτ h_loc_6163
  · exact hnz 𝒞 d₀ d' g e b a a' a₀ α p hab' P h_arg_14488 R hR x ρ h_loc_8005 hunit hρ h_arg_3374
  · intro S _ _ y hy' hUy
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
    have h_loc_15670 : ∀ j, aeval y (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
      ((hgp 𝒞 d₀ d' g e a a' a₀ α exists_finite_bihomogeneous_relations hlo_136).2 p S y hUy).mpr hy'
    have h_loc_7666 := local_valuation_transfer_of_variable_family 𝒞 d₀ d' g e b a a' a₀ α p hab' P h_arg_14488 R R' hR hR' S y h_loc_15670 hUy
    have h1 := h_loc_15670 (Sum.inr (Sum.inr 1))
    have h2 := h_loc_15670 (Sum.inr (Sum.inr 2))
    simp only [cone_variable_substitution, coordinate_minor_polynomial, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have h_loc_21736 : (y (exists_alg_closed_valuation_extension 0)).coeff 0 = (y (exists_alg_closed_valuation_extension 2)).coeff 0 * (y (exists_alg_closed_valuation_extension 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (exists_alg_closed_valuation_extension 4)).coeff 0 * (y (exists_alg_closed_valuation_extension 1)).coeff 0 +
        (y (exists_alg_closed_valuation_extension 5)).coeff 0 * (y (exists_alg_closed_valuation_extension 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have h_loc_15541 : ((y (exists_alg_closed_valuation_extension 4)).coeff 0) ^ p * ((y (exists_alg_closed_valuation_extension 1)).coeff 0) ^ p +
        ((y (exists_alg_closed_valuation_extension 5)).coeff 0) ^ p * ((y (exists_alg_closed_valuation_extension 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (exists_alg_closed_valuation_extension 0)).coeff 0) ^ p =
        ((y (exists_alg_closed_valuation_extension 2)).coeff 0) ^ p * ((y (exists_alg_closed_valuation_extension 3)).coeff 0) ^ p := by
      rw [h_loc_21736, mul_pow]
    simp only [map_mul, map_add, eval_witt_variable_2] at h_loc_7666 ⊢
    linear_combination (-(ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y R)) * h_loc_15541 +
      ((y (exists_alg_closed_valuation_extension 4)).coeff 0) ^ p * h_loc_7666 +
      ((y (exists_alg_closed_valuation_extension 4)).coeff 0) ^ p * (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y R') * h0p

private structure NumberFieldBoundFunctions where
  degree_bound_11 : ℕ → ℕ
  cardinality_bound : ℕ → ℕ → ℕ → ℕ → ℕ
  relative_degree_bound_1 : ℕ → ℕ → ℕ
  extension_bound_2 : ℕ → ℕ → ℕ
  finite_index_code : ℕ → ℕ → ℕ → ℕ
  auxiliary_bound_mul_succ_add_one : ℕ → ℕ → ℕ
  degree_bound_5 : ℕ → ℕ


private def NumberFieldBoundFunctions.exists_joint_modular_model (K : NumberFieldBoundFunctions) (n : ℕ) : ℕ := K.degree_bound_11 n + 1

private def NumberFieldBoundFunctions.auxiliary_substitution_3 (K : NumberFieldBoundFunctions) (N d n : ℕ) : ℕ :=
  K.relative_degree_bound_1 (N + d) (K.exists_joint_modular_model n)

private def NumberFieldBoundFunctions.extension_complexity_bound (K : NumberFieldBoundFunctions) (N d n : ℕ) : ℕ :=
  K.cardinality_bound (N + d) n (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n) + 1

private def NumberFieldBoundFunctions.size (K : NumberFieldBoundFunctions) (N d n : ℕ) : ℕ :=
  K.finite_index_code (N + d) (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n)

private def NumberFieldBoundFunctions.residue_degree_eq_finrank_of_surjective (K : NumberFieldBoundFunctions) (N d n : ℕ) : ℕ :=
  1 + K.exists_joint_modular_model n * N + K.auxiliary_substitution_3 N d n + 2 + N + K.extension_bound_2 (N + d) (K.exists_joint_modular_model n) + K.size N d n +
    K.size N d n * (K.size N d n + 1)

private def NumberFieldBoundFunctions.number_field_parameter_bound (K : NumberFieldBoundFunctions) (N d n : ℕ) : ℕ :=
  K.residue_degree_eq_finrank_of_surjective N d n + K.size N d n

private def NumberFieldBoundFunctions.scaled_extension_complexity_bound (K : NumberFieldBoundFunctions) (N d n : ℕ) : ℕ :=
  64 * K.extension_complexity_bound N d n * (n + 1) - 1

private def NumberFieldBoundFunctions.recursive_complexity_bound (K : NumberFieldBoundFunctions) (N d n : ℕ) : ℕ :=
  K.auxiliary_bound_mul_succ_add_one (K.number_field_parameter_bound N d n) (K.scaled_extension_complexity_bound N d n) +
    4 * (n + 1) * K.auxiliary_substitution_3 N d n * K.extension_complexity_bound N d n + 1

private def NumberFieldBoundFunctions.bound (K : NumberFieldBoundFunctions) (N d n : ℕ) : ℕ :=
  K.cardinality_bound (N + d) n (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n) +
    N * (N * K.recursive_complexity_bound N d n + K.degree_bound_5 N)

private theorem NumberFieldBoundFunctions.computable_field_bound_of_components (K : NumberFieldBoundFunctions)
    (h₁ : Computable K.degree_bound_11)
    (hC : Computable (fun x : ℕ × ℕ × ℕ × ℕ => K.cardinality_bound x.1 x.2.1 x.2.2.1 x.2.2.2))
    (ha : Computable₂ K.relative_degree_bound_1) (hp : Computable₂ K.extension_bound_2)
    (hF : Computable (fun x : ℕ × ℕ × ℕ => K.finite_index_code x.1 x.2.1 x.2.2))
    (blo_104 : Computable₂ K.auxiliary_bound_mul_succ_add_one) (hc : Computable K.degree_bound_5) :
    Computable (fun x : ℕ × ℕ × ℕ => K.bound x.1 x.2.1 x.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have sub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have cN : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have cd : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have cn : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have cc : ∀ c : ℕ, Computable (fun _ : ℕ × ℕ × ℕ => c) := fun c => Computable.const c
  have h_loc_3211 : Computable (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1) := add.comp cN cd
  have cpow : Computable (fun x : ℕ × ℕ × ℕ => K.exists_joint_modular_model x.2.2) := add.comp (h₁.comp cn) (cc 1)
  have cut_out_in_weight_implies_filtered_bound : Computable (fun x : ℕ × ℕ × ℕ => K.auxiliary_substitution_3 x.1 x.2.1 x.2.2) := ha.comp h_loc_3211 cpow
  have tot_100 : Computable (fun x : ℕ × ℕ × ℕ =>
      K.cardinality_bound (x.1 + x.2.1) x.2.2 (K.exists_joint_modular_model x.2.2) (K.auxiliary_substitution_3 x.1 x.2.1 x.2.2)) :=
    hC.comp (h_loc_3211.pair (cn.pair (cpow.pair cut_out_in_weight_implies_filtered_bound)))
  have h_loc_20050 : Computable (fun x : ℕ × ℕ × ℕ => K.extension_complexity_bound x.1 x.2.1 x.2.2) := add.comp tot_100 (cc 1)
  have family_radius_monotone : Computable (fun x : ℕ × ℕ × ℕ => K.size x.1 x.2.1 x.2.2) :=
    hF.comp (h_loc_3211.pair (cpow.pair cut_out_in_weight_implies_filtered_bound))
  have cp : Computable (fun x : ℕ × ℕ × ℕ => K.extension_bound_2 (x.1 + x.2.1) (K.exists_joint_modular_model x.2.2)) :=
    hp.comp h_loc_3211 cpow
  have h_loc_16124 : Computable (fun x : ℕ × ℕ × ℕ => K.residue_degree_eq_finrank_of_surjective x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (cc 1)
      (mul.comp cpow cN)) cut_out_in_weight_implies_filtered_bound) (cc 2)) cN) cp) family_radius_monotone) (mul.comp family_radius_monotone (add.comp family_radius_monotone (cc 1)))
  have cls : Computable (fun x : ℕ × ℕ × ℕ => K.number_field_parameter_bound x.1 x.2.1 x.2.2) :=
    add.comp h_loc_16124 family_radius_monotone
  have h_loc_1311 : Computable (fun x : ℕ × ℕ × ℕ => K.scaled_extension_complexity_bound x.1 x.2.1 x.2.2) :=
    sub.comp (mul.comp (mul.comp (cc 64) h_loc_20050) (add.comp cn (cc 1))) (cc 1)
  have number_field_condition_of_modular_bounds : Computable (fun x : ℕ × ℕ × ℕ => K.recursive_complexity_bound x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (blo_104.comp cls h_loc_1311)
      (mul.comp (mul.comp (mul.comp (cc 4) (add.comp cn (cc 1))) cut_out_in_weight_implies_filtered_bound) h_loc_20050)) (cc 1)
  exact add.comp tot_100 (mul.comp cN (add.comp (mul.comp cN number_field_condition_of_modular_bounds) (hc.comp cN)))


private theorem parameter_error_estimate {c C' J n a J₀ l v : ℝ} (hC' : 0 < C')
    (h_loc_16021 : 0 ≤ J) (hn : 0 ≤ n) (ha : 1 ≤ a) (hJ₀ : 0 ≤ J₀)
    (hlo_102 : v ≤ (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)))
    (h_loc_4271 : c * l + a * J / (2 * (n + 1)) ≤ v)
    (blo_104 : J₀ + 4 * (n + 1) * c * C' + 1 < J) : False := by
  have hq : 0 < n + 1 := by linarith
  have hJ1 : 0 < J + 1 := by linarith
  have e1 : (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)) = c * (l + C') + (J + 1) / (4 * (n + 1)) := by
    field_simp; ring
  rw [e1] at hlo_102
  set w := J / (4 * (n + 1)) with hw
  have hA : a * J / (2 * (n + 1)) = 2 * a * w := by rw [hw]; field_simp; ring
  have hB : (J + 1) / (4 * (n + 1)) = w + 1 / (4 * (n + 1)) := by rw [hw]; ring
  rw [hA] at h_loc_4271
  rw [hB] at hlo_102
  have hw0 : 0 ≤ w := div_nonneg h_loc_16021 (by positivity)
  have h_le_2238 : 2 * w ≤ 2 * a * w := by
    have := mul_le_mul_of_nonneg_right ha hw0
    linarith
  have h1 : w ≤ c * C' + 1 / (4 * (n + 1)) := by linarith
  have h_lt_806 : J = 4 * (n + 1) * w := by rw [hw]; field_simp
  have hu : 4 * (n + 1) * (1 / (4 * (n + 1))) = 1 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (n + 1) by positivity)
  have h2 : J ≤ 4 * (n + 1) * (c * C') + 1 := by linarith
  linarith

private theorem extension_bound_of_prime_matrix (K : NumberFieldBoundFunctions)
    (hJ₀ : uniform_polynomial_bound_condition_1 K.auxiliary_bound_mul_succ_add_one)
    (hgp : auxiliary_relation_vanishing_iff) (hF : theta_parameter_polynomial_bounds K.finite_index_code)
    (hsplit : intermediate_field_condition_2) (exists_bounded_lattice_generators_1 : skolem_prime_thresholds K.relative_degree_bound_1 K.extension_bound_2)
    (local_valuation_transfer_of_variable_family : skolem_sign_condition_3) (hnz : skolem_sequence_condition_1)
    (h_mem_1423 : number_field_extension_condition_145) (polynomial_growth_of_matrix_bounds : auxiliary_relation_bound_condition K.degree_bound_11 K.cardinality_bound)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.jacobian_level_condition N) (hg : 0 < g) (h_loc_11898 : g ≤ N)
    (heN : e ≤ N) (h_le_3292 : b ≤ N) (h_loc_2874 : 𝒞.polynomial_degree_growth_condition g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.extend_coordinates t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0)
    (blo_104 : (K.recursive_complexity_bound N d n : ℝ) < logHeight t / finrank ℚ L)
    (wed_100 : (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) +
             g * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
             (K.cardinality_bound (N + d) n (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n) : ℝ) <
      g * (logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L')) : False := by
  classical
  have h_loc_7478 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_lt_1232 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_le_1588 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h_loc_16021 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_loc_7478.le
  obtain ⟨exists_finite_bihomogeneous_relations, q, hlo_136, hcard, h_mem_1227, -, hθ, hη, hΦ, -, hwt, hk₁, hW, hΔ, -⟩ := id hN
  have hN' : 𝒞.jacobian_level_condition (N + d) := jacobian_level_mono hN (Nat.le_add_right _ _)
  obtain ⟨ζ, h_arg_5914, h_arg_1552, h_arg_4380, h_arg_3548, h_arg_6874, h_arg_3585⟩ :=
    polynomial_growth_of_matrix_bounds 𝒞 (N + d) g e d n hN' hg (by omega) (by omega) (by omega) (K.exists_joint_modular_model n)
      (by unfold NumberFieldBoundFunctions.exists_joint_modular_model; omega) (finrank ℚ L) (finrank ℚ L') (K.auxiliary_substitution_3 N d n)
      a₀ α L L' rfl rfl hd t y hadj hrel hα ha₀ wed_100
  have log_height_le_of_size_bound : polynomial_system_size_condition (auxiliary_relation_polynomial_1 (d₀ := finrank ℚ L) (d' := finrank ℚ L') exists_finite_bihomogeneous_relations g e
        (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n)) (K.size N d n) ∧
      (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree ≤
        K.size N d n ∧
      ∀ m, |(theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).coeff m| ≤
        K.size N d n :=
    hF 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n) a₀ α exists_finite_bihomogeneous_relations
      (by omega) (fun G hG => ⟨(h_mem_1227 G hG).1.trans (by omega),
        fun m => ((h_mem_1227 G hG).2 m).trans (by omega)⟩) (by omega) (by omega) (by omega)
      (by omega) (fun y => (hwt y).trans (by omega))
      (fun f => ⟨(hW f).1.trans (by omega), fun m => ((hW f).2 m).trans (by omega)⟩)
      ((hΔ α).1.trans (by omega)) (fun m => ((hΔ α).2 m).trans (by omega)) (by omega) (by omega)
      (by omega) (by omega)
  have eva_108 : ∀ l, (X l : indexed_int_mv_polynomial 𝒞 (finrank ℚ L) (finrank ℚ L')) ∣
      theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α → ζ l ≠ 0 := by
    rintro l ⟨c, hc⟩ h0
    apply h_arg_1552
    rw [hc, eval_mul, eval_X, h0, zero_mul]
  have hρ := ((hgp 𝒞 (finrank ℚ L) (finrank ℚ L') g e (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n) a₀ α exists_finite_bihomogeneous_relations
    hlo_136).1 ζ
    (eva_108 _ (by unfold theta_parameter_polynomial; exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (eva_108 _ (by unfold theta_parameter_polynomial; exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (eva_108 _ (by unfold theta_parameter_polynomial; exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _)))).mp h_arg_5914
  set J := logHeight t / finrank ℚ L with h_loc_2352
  set has_scaled_derivative_denominators : ℝ := (K.cardinality_bound (N + d) n (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n) : ℝ) with h_arg_12984
  set C' : ℝ := (K.extension_complexity_bound N d n : ℝ) with h_arg_13231
  have hC' : C' = has_scaled_derivative_denominators + 1 := by
    rw [h_arg_13231, h_arg_12984]; simp only [NumberFieldBoundFunctions.extension_complexity_bound]; push_cast; ring
  have h_le_7157 : 0 ≤ has_scaled_derivative_denominators := Nat.cast_nonneg _
  have h_lt_576 : 0 < C' := by linarith
  have h_loc_10327 : ∀ l, w_arith.derivation_finset_prod (ζ l) ≤ C' * (J + 1) := fun l =>
    (h_arg_3548 l).trans (by rw [hC']; nlinarith)
  set J' : ℝ := 16 * C' * (J + 1) with h_arg_6489
  have hJ1 : 0 < J + 1 := by linarith
  have h_lt_296 : 0 < J' := by positivity
  set τ₀ : ℝ := (w_arith.derivation_finset_prod (ζ (den true)) + C') / J' with h_arg_11855
  have h_loc_12024 : τ₀ * J' = w_arith.derivation_finset_prod (ζ (den true)) + C' := div_mul_cancel₀ _ h_lt_296.ne'
  have h_loc_2007 := arithmetic_product_nonneg (ζ (den true))
  have h_le_5775 : 0 ≤ τ₀ := div_nonneg (by linarith) h_lt_296.le
  set τ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℝ :=
    fun l => if has_left_tag true l then τ₀ else 1 / 8 with h_arg_5288
  have hab : K.exists_joint_modular_model n * b ≤ K.exists_joint_modular_model n * N := Nat.mul_le_mul_left _ h_le_3292
  have h_le_3681 : 0 ≤ C' * J := mul_nonneg h_lt_576.le h_loc_16021
  have hlo_102 := hJ₀ (number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L'))
    (relation_family_1 𝒞 (finrank ℚ L') exists_finite_bihomogeneous_relations)
    (auxiliary_relation_polynomial_1 (d₀ := finrank ℚ L) (d' := finrank ℚ L') exists_finite_bihomogeneous_relations g e (K.exists_joint_modular_model n)
      (K.auxiliary_substitution_3 N d n)) (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)
    (K.number_field_parameter_bound N d n) (K.residue_degree_eq_finrank_of_surjective N d n) (K.scaled_extension_complexity_bound N d n)
    (polynomial_system_size_condition_mono log_height_le_of_size_bound.1 (Nat.le_add_left _ _)) (log_height_le_of_size_bound.2.1.trans (Nat.le_add_left _ _))
    (fun m => (log_height_le_of_size_bound.2.2 m).trans (by unfold NumberFieldBoundFunctions.number_field_parameter_bound; omega))
    (by unfold NumberFieldBoundFunctions.residue_degree_eq_finrank_of_surjective; omega) (Nat.le_add_right _ _)
    J' ζ τ (exists_alg_closed_valuation_extension 2) (K.auxiliary_substitution_3 N d n * τ₀)
    (eval ζ (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)) ?_ ?_ hρ h_arg_4380
    (mul_nonneg (Nat.cast_nonneg _) h_le_5775) h_arg_1552 dvd_rfl ?_ ?_
  rotate_left
  · have h1 : K.auxiliary_bound_mul_succ_add_one (K.number_field_parameter_bound N d n) (K.scaled_extension_complexity_bound N d n) ≤
        K.recursive_complexity_bound N d n := by unfold NumberFieldBoundFunctions.recursive_complexity_bound; omega
    have h_loc_21736 : (K.auxiliary_bound_mul_succ_add_one (K.number_field_parameter_bound N d n) (K.scaled_extension_complexity_bound N d n) : ℝ) ≤
        K.recursive_complexity_bound N d n := by exact_mod_cast h1
    have h2 : J + 1 ≤ J' := by rw [h_arg_6489]; nlinarith
    linarith
  · intro l
    by_cases hl : has_left_tag true l
    · simp only [h_arg_5288, hl, ↓reduceIte]
      refine ⟨?_, h_le_5775, ?_⟩
      · rw [h_loc_12024]; linarith [h_arg_6874 l hl]
      · rw [div_le_iff₀ h_lt_296, h_arg_6489]; linarith [h_loc_10327 (den true)]
    · simp only [h_arg_5288, hl, ↓reduceIte]
      refine ⟨?_, by norm_num, le_rfl⟩
      rw [h_arg_6489]; linarith [h_loc_10327 l]
  · have hB : 0 ≤ C' * (J + 1) := by positivity
    have mul_map_div_of_fixed := polynomial_evaluation_growth_bound (theta_parameter_polynomial  (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ζ
      _ hB h_loc_10327
    have exh_100 := log_coeff_sum_le
      (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) (K.size N d n)
      log_height_le_of_size_bound.1.1 log_height_le_of_size_bound.2.1 log_height_le_of_size_bound.2.2
    have exists_weighted_homogeneous_monic_relation : ((theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree
        : ℝ) ≤ K.size N d n := by exact_mod_cast log_height_le_of_size_bound.2.1
    have matrix_comparison_of_local_data : K.size N d n + K.size N d n * (K.size N d n + 1) ≤ K.residue_degree_eq_finrank_of_surjective N d n := by
      unfold NumberFieldBoundFunctions.residue_degree_eq_finrank_of_surjective; omega
    have hk : (K.size N d n : ℝ) + K.size N d n * (K.size N d n + 1) ≤ K.residue_degree_eq_finrank_of_surjective N d n := by
      exact_mod_cast matrix_comparison_of_local_data
    have h_loc_13168 : C' * (J + 1) ≤ J' := by rw [h_arg_6489]; nlinarith
    have h_le_5164 : 1 ≤ J' := by rw [h_arg_6489]; nlinarith
    have hs0 : (0 : ℝ) ≤ K.size N d n := Nat.cast_nonneg _
    have e1 := mul_le_mul exists_weighted_homogeneous_monic_relation h_loc_13168 hB hs0
    have e2 : (K.size N d n : ℝ) * (K.size N d n + 1) ≤
        K.size N d n * (K.size N d n + 1) * J' := le_mul_of_one_le_right (by positivity) h_le_5164
    have spe_100 := mul_le_mul_of_nonneg_right hk h_lt_296.le
    linarith
  · intro p _ hkp h_loc_18412
    exact polynomial_splitting_consequence (a' := K.auxiliary_substitution_3 N d n) hlo_136 hgp hsplit h_mem_1423 local_valuation_transfer_of_variable_family hnz
      (exists_padic_generic_points h_loc_2874 hd h_lt_1232)
      (exists_bounded_lattice_generators_1 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e b (K.exists_joint_modular_model n) a₀ (by omega) (by omega)
        (by omega) (by omega) (by omega))
      ζ h_arg_5914 τ τ₀ (fun l hl => by simp only [h_arg_5288, hl, ↓reduceIte]) h_le_5775
      (k := K.residue_degree_eq_finrank_of_surjective N d n) (by unfold NumberFieldBoundFunctions.residue_degree_eq_finrank_of_surjective; omega)
      (by unfold NumberFieldBoundFunctions.residue_degree_eq_finrank_of_surjective; omega)
      (le_trans hab (by unfold NumberFieldBoundFunctions.residue_degree_eq_finrank_of_surjective; omega))
      (by unfold NumberFieldBoundFunctions.residue_degree_eq_finrank_of_surjective; omega) p hkp h_loc_18412
  have hn' : ((K.scaled_extension_complexity_bound N d n : ℕ) : ℝ) + 1 = 64 * C' * (n + 1) := by
    have hpos : 1 ≤ 64 * K.extension_complexity_bound N d n * (n + 1) := by
      unfold NumberFieldBoundFunctions.extension_complexity_bound; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : K.scaled_extension_complexity_bound N d n + 1 = 64 * K.extension_complexity_bound N d n * (n + 1) := by
      unfold NumberFieldBoundFunctions.scaled_extension_complexity_bound; omega
    rw [h_arg_13231]; exact_mod_cast h
  rw [hn', arithmetic_product_eq_log h_arg_4380] at hlo_102
  have h_loc_4964 : (1 : ℝ) ≤ K.exists_joint_modular_model n := by
    have : 1 ≤ K.exists_joint_modular_model n := by unfold NumberFieldBoundFunctions.exists_joint_modular_model; omega
    exact_mod_cast this
  have h_le_2507 : (K.recursive_complexity_bound N d n : ℝ) =
      K.auxiliary_bound_mul_succ_add_one (K.number_field_parameter_bound N d n) (K.scaled_extension_complexity_bound N d n) +
        4 * (n + 1) * K.auxiliary_substitution_3 N d n * C' + 1 := by
    rw [h_arg_13231]; simp only [NumberFieldBoundFunctions.recursive_complexity_bound]; push_cast; ring
  rw [h_le_2507] at blo_104
  exact parameter_error_estimate h_lt_576 h_loc_16021 (Nat.cast_nonneg n) h_loc_4964 (Nat.cast_nonneg _) hlo_102 h_arg_3585 blo_104

private theorem field_growth_of_matrix_bounds (K : NumberFieldBoundFunctions) (hJ₀ : uniform_polynomial_bound_condition_1 K.auxiliary_bound_mul_succ_add_one)
    (hgp : auxiliary_relation_vanishing_iff) (hF : theta_parameter_polynomial_bounds K.finite_index_code)
    (hsplit : intermediate_field_condition_2) (exists_bounded_lattice_generators_1 : skolem_prime_thresholds K.relative_degree_bound_1 K.extension_bound_2)
    (local_valuation_transfer_of_variable_family : skolem_sign_condition_3) (hnz : skolem_sequence_condition_1)
    (h_mem_1423 : number_field_extension_condition_145) (polynomial_growth_of_matrix_bounds : auxiliary_relation_bound_condition K.degree_bound_11 K.cardinality_bound)
    (h_arg_5578 : cone_log_height_growth K.degree_bound_5)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.jacobian_level_condition N) (hg : 0 < g) (h_loc_11898 : g ≤ N)
    (heN : e ≤ N) (h_le_3292 : b ≤ N) (h_loc_2874 : 𝒞.polynomial_degree_growth_condition g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.extend_coordinates t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0) :
    g * logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
      (e + 1 / (n + 1 : ℝ)) * logHeight t / finrank ℚ L +
        (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + (K.bound N d n : ℝ)) := by
  classical
  have h_loc_7478 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_lt_1232 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_le_1588 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h_loc_16021 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_loc_7478.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) h_loc_7478.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_le_3450 : 0 ≤ logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L' :=
    div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hbound : ((K.bound N d n : ℕ) : ℝ) =
      (K.cardinality_bound (N + d) n (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n) : ℝ) +
        N * (N * (K.recursive_complexity_bound N d n : ℝ) + K.degree_bound_5 N) := by
    simp only [NumberFieldBoundFunctions.bound]; push_cast; ring
  have analytic_geometry : (0 : ℝ) ≤ (K.cardinality_bound (N + d) n (K.exists_joint_modular_model n) (K.auxiliary_substitution_3 N d n) : ℝ) :=
    Nat.cast_nonneg _
  rw [mul_div_assoc, mul_div_assoc]
  by_cases blo_104 : logHeight t / finrank ℚ L ≤ K.recursive_complexity_bound N d n
  · have h1 := h_arg_5578 𝒞 N hN L L' t y hrel
    rw [mul_div_assoc] at h1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_arg_14153, -, -, -⟩ := id hN
    have hk₁ : (𝒞.k₁ : ℝ) ≤ N := by exact_mod_cast h_arg_14153
    have h_loc_3569 : (g : ℝ) ≤ N := by exact_mod_cast h_loc_11898
    have h2 : (𝒞.k₁ : ℝ) * (logHeight t / finrank ℚ L) ≤ N * K.recursive_complexity_bound N d n :=
      mul_le_mul hk₁ blo_104 h_loc_16021 (Nat.cast_nonneg _)
    have h3 : logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
        N * K.recursive_complexity_bound N d n + K.degree_bound_5 N := by linarith
    have h4 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) /
        finrank ℚ L') ≤ N * (N * K.recursive_complexity_bound N d n + K.degree_bound_5 N) :=
      mul_le_mul h_loc_3569 h3 h_le_3450 (Nat.cast_nonneg _)
    have h5 : 0 ≤ (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) :=
      mul_nonneg (by positivity) h_loc_16021
    have abv_100 := mul_nonneg hg0 hdisc
    rw [hbound]
    linarith
  · push Not at blo_104
    by_contra h_arg_10105
    push Not at h_arg_10105
    have h7 : (0 : ℝ) ≤ N * (N * (K.recursive_complexity_bound N d n : ℝ) + K.degree_bound_5 N) := by positivity
    rw [hbound] at h_arg_10105
    exact extension_bound_of_prime_matrix K hJ₀ hgp hF hsplit exists_bounded_lattice_generators_1 local_valuation_transfer_of_variable_family hnz h_mem_1423 polynomial_growth_of_matrix_bounds hN hg h_loc_11898 heN h_le_3292 h_loc_2874 hp₀
      L L' hd t y hadj hrel hα ha₀ blo_104 (by linarith)

theorem field_generation_bound : skolem_positivity_condition_7 := by
  intro hL hgp hsize hsplit hnorm local_valuation_transfer_of_variable_family hnz h_mem_1423 h_le_893 hgen hcone
  obtain ⟨J₀, h_arg_505, hJ₀⟩ := hL
  obtain ⟨F, hFc, hF⟩ := hsize
  obtain ⟨a', p₀, h_arg_10643, h_arg_8870, exists_bounded_lattice_generators_1⟩ := hnorm
  obtain ⟨a₁, C, h_arg_8672, h_loc_4856, polynomial_growth_of_matrix_bounds⟩ := h_le_893
  obtain ⟨AuxiliaryHypotheses, h_arg_11604, h_arg_5578⟩ := hcone
  let K : NumberFieldBoundFunctions := ⟨a₁, C, a', p₀, F, J₀, AuxiliaryHypotheses⟩
  refine ⟨K.bound, K.computable_field_bound_of_components h_arg_8672 h_loc_4856 h_arg_10643 h_arg_8870 hFc h_arg_505 h_arg_11604, ?_⟩
  intro 𝒞 g e b N h_arg_12859 hN hg h_loc_11898 heN h_le_3292 h_loc_2874 d n h_diff_17
  refine hgen 𝒞 g e d _ _ ?_
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  exact field_growth_of_matrix_bounds K hJ₀ hgp hF hsplit exists_bounded_lattice_generators_1 local_valuation_transfer_of_variable_family hnz h_mem_1423 polynomial_growth_of_matrix_bounds h_arg_5578 hN hg h_loc_11898 heN h_le_3292 h_loc_2874 h_diff_17
    L L' hd' t y hadj hrel hα ha₀

end w_arith.AbelianHeights_1
