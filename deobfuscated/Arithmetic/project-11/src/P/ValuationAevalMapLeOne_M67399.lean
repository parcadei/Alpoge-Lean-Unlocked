import P.DerivationEstimateOfSquarefree_M09587

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : ProjectiveImageCriterion K δ Λ) (i : K →+* Alg_100)
  {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω)

def ProjectiveImageCriterion.weighted_coordinate_set (c : Fin (2 * δ ^ 3 + 1) × Fin δ → Alg_100) : Ω :=
  C.map_coefficients_of_algebra_compatibility (value_1 ((algebraMap Alg_100 Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
    ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
      value_1 ((algebraMap Alg_100 Ω).comp i) C.t y (.C M.Δ))

private theorem place_smul_le (v : Place_1 Ω) (a : Alg_100) (x : Ω) : v.1 (a • x) ≤ v.1 x := by
  rw [Algebra.smul_def, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.2.2 a ha, one_mul]

private theorem valuation_aeval_map_le_one (v : Place_1 Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : Alg_100[X]) :
    v.1 (aeval x P) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => (place_smul_le v _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' hx k

private theorem parameter_le_one_of_over {v : Place_1 Ω} {b : Alg_100} {e : ℕ} (wed_100 : C.Over v b e) :
    v.1 C.t ≤ 1 := by
  have h : C.t = (C.t - algebraMap Alg_100 Ω b) + algebraMap Alg_100 Ω b := by ring
  rw [h]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [wed_100.2, exp_le_one_iff]
    omega
  · have := place_smul_le v b (1 : Ω)
    rwa [← Algebra.algebraMap_eq_smul_one, map_one] at this

private theorem exists_valuation_exponent_le_degree {v : Place_1 Ω} {b : Alg_100} {e : ℕ} (wed_100 : C.Over v b e)
    {P : Alg_100[X]} (hP : P ≠ 0) :
    ∃ m ≤ P.natDegree, v.1 (aeval C.t P) = exp (-(e * m : ℕ) : ℤ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP b
  set m := P.rootMultiplicity b with hm
  have hQb : Q.eval b ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have hS' : aeval C.t Q = algebraMap Alg_100 Ω (Q.eval b) +
      (C.t - algebraMap Alg_100 Ω b) * aeval C.t S := by
    have := congrArg (aeval C.t) hS
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hlt : v.1 ((C.t - algebraMap Alg_100 Ω b) * aeval C.t S) < v.1 (algebraMap Alg_100 Ω (Q.eval b)) := by
    rw [v.2.2 _ hQb, map_mul, wed_100.2]
    calc exp (-e : ℤ) * v.1 (aeval C.t S) ≤ exp (-e : ℤ) * 1 :=
          mul_le_mul_right (valuation_aeval_map_le_one v (parameter_le_one_of_over C wed_100) S) _
      _ < 1 := by
          rw [mul_one, exp_lt_one_iff]
          have := wed_100.1
          omega
  have h_loc_18107 : v.1 (aeval C.t Q) = 1 := by
    rw [hS', Valuation.map_add_eq_of_lt_left _ hlt, v.2.2 _ hQb]
  refine ⟨m, ?_, ?_⟩
  · have hd := natDegree_le_of_dvd ⟨Q, hPQ⟩ hP
    simpa using hd
  · rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, wed_100.2, h_loc_18107, mul_one,
        ← exp_nsmul]
    congr 1
    push_cast
    ring

omit [NumberField K] in
private theorem value_constant_eq_aeval (P : (𝓞 K)[X]) (t z : Ω) :
    value_1 ((algebraMap Alg_100 Ω).comp i) t z (Polynomial.C P) =
        aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [value_1, aeval_def, eval₂_map, RingHom.comp_assoc]

private theorem eval_eq_zero_of_discriminant_zero {b : Alg_100} (hb : value_1 i b 0 (Polynomial.C M.Δ) = 0) :
    (M.R.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
  obtain ⟨n, hn⟩ := M.zeros
  have h := Polynomial.map_dvd i hn
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map] at h
  have hΔ : (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    simpa [value_1, eval_map] using hb
  obtain ⟨q, hq⟩ := h
  have := congrArg (eval b) hq
  rw [eval_pow, eval_mul, hΔ, zero_mul] at this
  rcases Nat.eq_zero_or_pos n with rfl | form_nonneg_of_mem
  · simp at this
  · exact (pow_eq_zero_iff form_nonneg_of_mem.ne').mp this

private theorem derivative_ne_zero_of_discriminant {b : Alg_100} (hb : value_1 i b 0 (Polynomial.C M.Δ) = 0) :
    (derivative (M.R.map (i.comp (algebraMap (𝓞 K) K)))).eval b ≠ 0 := by
  have hs := M.separable.map (f := i)
  rw [Polynomial.map_map] at hs
  exact hs.eval₂_derivative_ne_zero (RingHom.id _) (eval_eq_zero_of_discriminant_zero M i hb)

private theorem weighted_coordinate_set_add (c c' : Fin (2 * δ ^ 3 + 1) × Fin δ → Alg_100) :
    M.weighted_coordinate_set i C y (c + c') = M.weighted_coordinate_set i C y c + M.weighted_coordinate_set i C y c' := by
  simp only [ProjectiveImageCriterion.weighted_coordinate_set, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_div]
  exact C.coefficient_map_add _ _ _ _ _

private theorem weighted_coordinate_set_smul (a : Alg_100) (c : Fin (2 * δ ^ 3 + 1) × Fin δ → Alg_100) :
    M.weighted_coordinate_set i C y (a • c) = a • M.weighted_coordinate_set i C y c := by
  simp only [ProjectiveImageCriterion.weighted_coordinate_set, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_div_assoc]
  exact C.coefficient_map_smul _ _ _ _ _

private theorem weighted_coordinate_valuation_bound (h_loc_22416 : number_field_subextension_condition_1) (hPK : intermediate_field_height_condition_5) (hU : placewise_absolute_value_bound)
    (hg : M.DifferentialCoordinateSystem i C y) {v : Place_1 Ω} {b : Alg_100} {e : ℕ} (wed_100 : C.Over v b e) (he : 2 ≤ e)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → Alg_100) : v.1 (M.weighted_coordinate_set i C y c) ≤ 1 := by
  obtain ⟨hb, -⟩ := hU K δ Λ M i Ω C y v b e hg wed_100 he
  have ht := parameter_le_one_of_over C wed_100
  have hy := C.valuation_le_one_of_is_integral_of_bounded ht (M.integral_and_dominant_of_flat_pullback i C y hg)
  have h_le_4844 : e ≤ δ := ((h_loc_22416 Ω C).2.1 v b e wed_100).trans (M.residue_degree_bounds i C y hg).2
  unfold ProjectiveImageCriterion.weighted_coordinate_set
  rw [value_constant_eq_aeval i M.R, value_constant_eq_aeval i M.Δ]
  refine (hPK Ω C v b e δ (2 * δ ^ 4) _ _ wed_100 h_le_4844 (eval_eq_zero_of_discriminant_zero M i hb)
      (derivative_ne_zero_of_discriminant M i hb)).1 ?_
  have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have h_ne_zero_829 : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr M.ne_zero
  obtain ⟨m, hm, com_102⟩ := exists_valuation_exponent_le_degree C wed_100 h_ne_zero_829
  have exists_weighted_homogeneous_monic_relation : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    have := (M.sized.2.2.1.2 0).1
    rwa [coeff_C_zero] at this
  have hem : e * m ≤ 2 * δ ^ 4 := by
    calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul h_le_4844 (hm.trans (natDegree_map_le.trans exists_weighted_homogeneous_monic_relation))
      _ = 2 * δ ^ 4 := by ring
  have hS : v.1 (∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ,
      c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≤ 1 := by
    refine Valuation.map_sum_le _ fun p _ => (place_smul_le v _ _).trans ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' ht _) (pow_le_one' hy _)
  rw [map_div₀, com_102, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc _ ≤ 1 * exp ((e * m : ℕ) : ℤ) := mul_le_mul_left hS _
    _ ≤ exp ((2 * δ ^ 4 : ℕ) : ℤ) := by
      rw [one_mul, exp_le_exp]
      exact_mod_cast hem

theorem ProjectiveImageCriterion.exists_ramification_submodule (h_loc_22416 : number_field_subextension_condition_1) (h_le_986 : number_field_extension_condition_21) (hPK : intermediate_field_height_condition_5)
    (hU : placewise_absolute_value_bound) (hg : M.DifferentialCoordinateSystem i C y) {v : Place_1 Ω} {b : Alg_100} {e : ℕ} (wed_100 : C.Over v b e)
    (he : 2 ≤ e) :
    ∃ W : Submodule Alg_100 (Fin (2 * δ ^ 3 + 1) × Fin δ → Alg_100), W ≠ ⊤ ∧
      ∀ c ∉ W, v.1 (C.d (M.weighted_coordinate_set i C y c)) = exp (e - 1 : ℤ) := by
  obtain ⟨hb, c₀, hc₀⟩ := hU K δ Λ M i Ω C y v b e hg wed_100 he
  have h_le_4844 : e ≤ δ := ((h_loc_22416 Ω C).2.1 v b e wed_100).trans (M.residue_degree_bounds i C y hg).2
  let W : Submodule Alg_100 (Fin (2 * δ ^ 3 + 1) × Fin δ → Alg_100) :=
    { carrier := {c | v.1 (C.d (M.weighted_coordinate_set i C y c)) < exp (e - 1 : ℤ)}
      add_mem' := fun {c c'} hc hc' => by
        show v.1 (C.d (M.weighted_coordinate_set i C y (c + c'))) < _
        rw [weighted_coordinate_set_add, map_add]
        exact Valuation.map_add_lt _ hc hc'
      zero_mem' := by
        have h0 := weighted_coordinate_set_smul M i C y 0 0
        simp only [zero_smul] at h0
        show v.1 (C.d (M.weighted_coordinate_set i C y 0)) < _
        rw [h0, map_zero, map_zero]
        exact exp_pos
      smul_mem' := fun a c hc => by
        show v.1 (C.d (M.weighted_coordinate_set i C y (a • c))) < _
        rw [weighted_coordinate_set_smul, Derivation.map_smul]
        exact (place_smul_le v a _).trans_lt hc }
  have hk₀ : v.1 (M.weighted_coordinate_set i C y c₀) = exp (-1 : ℤ) := by
    unfold ProjectiveImageCriterion.weighted_coordinate_set
    rw [value_constant_eq_aeval i M.R]
    refine ((hPK Ω C v b e δ (2 * δ ^ 4) _ _ wed_100 h_le_4844 (eval_eq_zero_of_discriminant_zero M i hb)
      (derivative_ne_zero_of_discriminant M i hb)).2 ?_).trans hc₀
    rw [hc₀, exp_le_one_iff]
    norm_num
  have h_loc_14765 : c₀ ∉ W := by
    intro h
    have h' : v.1 (C.d (M.weighted_coordinate_set i C y c₀)) < exp (e - 1 : ℤ) := h
    rw [C.valuation_derivative_uniformizer h_le_986 wed_100 hk₀] at h'
    exact lt_irrefl _ h'
  refine ⟨W, fun h => h_loc_14765 (h ▸ Submodule.mem_top), fun c hc => ?_⟩
  exact le_antisymm (C.valuation_derivative_le_ramification h_le_986 wed_100
      (weighted_coordinate_valuation_bound M i C y h_loc_22416 hPK hU hg wed_100 he c))
    (not_lt.mp fun h => hc h)

end ExplicitBounds_1.NumberFieldPlaces_1
