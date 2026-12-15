module
public import P.IntermediateFieldBoundCondition_M41089
public import P.HeightSumLeSumHeightAddLogTwo_M23130

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

def polynomial_degree_bound (g : ℕ) : ℕ := dimension_bound_1 (dimension_bound_1 g) * dimension_bound_1 g * (g + 2)

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]

private lemma abc_height_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_zero_5 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma ht_one : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private lemma height_neg_1 (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

private lemma height_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma ht_add_le_add_log_two_1 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have exists_ring_maps_with_nilpotent_images : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [exists_ring_maps_with_nilpotent_images] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma ht_nat_cast_le_log (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [ht_zero_5]
  | succ n ih =>
    have h := ht_add_le_add_log_two_1 (n : F) 1
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [ht_one] at h
    push_cast
    linarith

private lemma coeff_height_le_binary_height (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ height_1 P := by
  have hnn : 0 ≤ height_1 P := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abc_height_nonneg _
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · unfold height_1
      calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
              (fun j _ => abc_height_nonneg _) hj
        _ ≤ ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
              (fun i _ => Finset.sum_nonneg fun j _ => abc_height_nonneg _) hi
    · rw [notMem_support_iff.mp hj, ht_zero_5]
      exact hnn
  · rw [notMem_support_iff.mp hi, coeff_zero, ht_zero_5]
    exact hnn

private lemma height_mul_nat_cast_le {x : F} {H : ℝ} (hx : ht x ≤ H) (k : ℕ) :
    ht (x * (k : F)) ≤ H + k :=
  (height_mul_le _ _).trans (add_le_add hx (ht_nat_cast_le_log k))

end number_field_zeta_condition

section CommonModulusApproximation_1
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma submodule_limit_model_mono_1 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_8034 i j).trans hH, fun j => (h_ne_zero_85 j).trans hH, he⟩

private lemma submodule_limit_neg {t y f : K} {g : ℕ} {H : ℝ} (h : SubmoduleLimitModel F t y g H f) : SubmoduleLimitModel F t y g H (-f) := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  refine ⟨-A, B, hB, ⟨by rw [natDegree_neg]; exact hA.1, fun i => ?_⟩, h_le_2249,
    fun i j => ?_, h_ne_zero_85, ?_⟩
  · rw [coeff_neg, natDegree_neg]
    exact hA.2 i
  · rw [coeff_neg, coeff_neg, height_neg_1]
    exact h_loc_8034 i j
  · rw [eval₂_neg, mul_neg, he]

private lemma submodule_limit_model_eval {t y : K} {A : F[X][X]} {g : ℕ} {H : ℝ} (hA : DegreeLe_1 A g)
    (h_loc_8034 : ∀ i j, ht ((A.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) :
    SubmoduleLimitModel F t y g H (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
  refine ⟨A, 1, one_ne_zero, hA, by simp, h_loc_8034, fun j => ?_, by simp⟩
  rw [coeff_one]
  split_ifs
  · rw [ht_one]; exact hH
  · rw [ht_zero_5]; exact hH

end CommonModulusApproximation_1

section Differentiation
variable {F : Type} [Field F]

private def derive_coefficients_1 (P : F[X][X]) : F[X][X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (derivative (P.coeff i)) * X ^ i

private lemma coeff_derive_coefficients_1 (P : F[X][X]) (i : ℕ) :
    (derive_coefficients_1 P).coeff i = derivative (P.coeff i) := by
  unfold derive_coefficients_1
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), derivative_zero]

private lemma degree_bound_derive_coefficients {P : F[X][X]} {g : ℕ} (h : DegreeLe_1 P g) :
    DegreeLe_1 (derive_coefficients_1 P) g := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun i => ?_⟩
  · rw [coeff_derive_coefficients_1, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hN), derivative_zero]
  · rw [coeff_derive_coefficients_1]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

private lemma coeff_coeff_derivative {P : F[X][X]} {g : ℕ} (h : DegreeLe_1 P g) :
    DegreeLe_1 (derivative P) g := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

variable {K : Type} [Field K] [Algebra F K]

private lemma eval_derivative_chain_rule (D : Derivation F K K) {t : K} (y : K) (hD : D t = 1) (P : F[X][X]) :
    D (P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) =
      (derive_coefficients_1 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
        (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  have hdP : derivative P = ∑ a ∈ Finset.range (P.natDegree + 1),
      C (P.coeff a * (a : F[X])) * X ^ (a - 1) := by
    rw [derivative_apply, sum_over_range]
    intro n
    simp
  rw [hdP, eval₂_eq_sum_range, derive_coefficients_1, eval₂_finsetSum, eval₂_finsetSum, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Derivation.leibniz, Derivation.leibniz_pow,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD, map_mul, map_natCast,
    eval₂_natCast,
    smul_eq_mul, nsmul_eq_mul]
  ring

end Differentiation

section Separable
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private lemma eval_ne_zero_of_degree_lt {P Q : F[X][X]} {t y : K} (hP : IntegralProjectiveFamily P t y)
    (hQ : Q ≠ 0) (exists_weighted_homogeneous_monic_relation : Q.natDegree < P.natDegree) :
    Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  intro h0
  let ψ : F[X] →+* F⟮t⟯ := (aeval (⟨t, mem_adjoin_simple_self F t⟩ : F⟮t⟯)).toRingHom
  have hcomp : (algebraMap F⟮t⟯ K).comp ψ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ψ]
    · simp [ψ]
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra eva_108
    apply hP.transcendental
    refine ⟨p, eva_108, ?_⟩
    have := congrArg (algebraMap F⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, hcomp] at this
    simpa using this
  have hQ' : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).mpr hQ
  have scaled_root_bound : aeval y (Q.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  have hpos : 0 < finrank F⟮t⟯ K := hP.natDegree_eq ▸ hP.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hP.adjoin_eq
  have hfin : finrank F⟮t⟯ K = (minpoly F⟮t⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hle : (minpoly F⟮t⟯ y).natDegree ≤ (Q.map ψ).natDegree :=
    natDegree_le_of_dvd (minpoly.dvd F⟮t⟯ y scaled_root_bound) hQ'
  rw [natDegree_map_eq_of_injective hψ] at hle
  have := hP.natDegree_eq
  omega

end Separable

theorem derivation_bound_of_inverse (hinv : inverse_limit_model_bound) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}
    (hP : IntegralProjectiveFamily P t y) (hD : D t = 1) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) (hH : height_1 P ≤ H) :
    SubmoduleLimitModel F t y (polynomial_degree_bound g) (polynomial_degree_bound g * (1 + H)) (D y) := by
  have h_loc_16179 : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := fun i j =>
    (coeff_height_le_binary_height P i j).trans hH
  have h_ne_zero_173 : 0 ≤ H := (abc_height_nonneg _).trans (h_loc_16179 0 0)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_le_3370 : ∀ i j, ht (((derive_coefficients_1 P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_derive_coefficients_1, coeff_derivative]
    by_cases hj : j + 1 ≤ g
    · have h := height_mul_nat_cast_le (h_loc_16179 i (j + 1)) (j + 1)
      push_cast at h
      have : ((j : ℝ) + 1) ≤ g := by exact_mod_cast hj
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt ((exists_weighted_homogeneous_monic_relation.2 i).trans_lt (by omega)), zero_mul, ht_zero_5]
      linarith
  have h_le_1829 : ∀ i j, ht (((derivative P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp, coeff_mul_C]
    by_cases hi : i + 1 ≤ g
    · have h := height_mul_nat_cast_le (h_loc_16179 (i + 1) j) (i + 1)
      push_cast at h
      have : ((i : ℝ) + 1) ≤ g := by exact_mod_cast hi
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (exists_weighted_homogeneous_monic_relation.1.trans_lt (by omega)), coeff_zero, zero_mul,
        ht_zero_5]
      linarith
  have hT := submodule_limit_model_eval (t := t) (y := y) (degree_bound_derive_coefficients exists_weighted_homogeneous_monic_relation) h_le_3370 (by linarith)
  have hY := submodule_limit_model_eval (t := t) (y := y) (coeff_coeff_derivative exists_weighted_homogeneous_monic_relation) h_le_1829 (by linarith)
  have h_lt_117 : P.natDegree ≠ 0 := hP.natDegree_pos.ne'
  have h_ne_zero_1276 : derivative P ≠ 0 := fun h => h_lt_117 (derivative_eq_zero.mp h)
  have eva_108 := eval_ne_zero_of_degree_lt hP h_ne_zero_1276 (natDegree_derivative_lt h_lt_117)
  have hlo_117 : D y = -((derive_coefficients_1 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y *
      ((derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)⁻¹) := by
    have h0 := eval_derivative_chain_rule D y hD P
    rw [hP.root, D.map_zero] at h0
    field_simp
    linear_combination -h0
  have hs1 : 1 ≤ dimension_bound_1 g := Nat.one_le_iff_ne_zero.mpr (by unfold dimension_bound_1; positivity)
  have hgs : g ≤ dimension_bound_1 g := by
    unfold dimension_bound_1
    calc g ≤ 4 * (g + 1) := by omega
      _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_loc_7374 := hinv F K P t y g (H + g) _ hP exists_weighted_homogeneous_monic_relation (by linarith) hY
  have h_ne_zero_630 : (1 : ℝ) ≤ dimension_bound_1 g := by exact_mod_cast hs1
  have hT' := submodule_limit_model_mono_1 hT hgs (show H + g ≤ dimension_bound_1 g * (1 + (H + g)) by nlinarith)
  have height_bound_prod := (number_field_dimension_estimate F K t y _ _ _ _ hT' h_loc_7374).2
  rw [hlo_117]
  have hr1 : 1 ≤ dimension_bound_1 (dimension_bound_1 g) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold dimension_bound_1; positivity)
  refine submodule_limit_model_mono_1 (submodule_limit_neg height_bound_prod) ?_ ?_
  · unfold polynomial_degree_bound
    calc dimension_bound_1 (dimension_bound_1 g) = dimension_bound_1 (dimension_bound_1 g) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hs1) (by omega)
  · unfold polynomial_degree_bound
    push_cast
    have h_le_6257 : (1 : ℝ) ≤ dimension_bound_1 (dimension_bound_1 g) := by exact_mod_cast hr1
    set r : ℝ := ((dimension_bound_1 (dimension_bound_1 g) : ℕ) : ℝ)
    set s : ℝ := ((dimension_bound_1 g : ℕ) : ℝ)
    have h_le_8393 : 0 ≤ s * H := mul_nonneg (by linarith) h_ne_zero_173
    have h_le_4316 : 0 ≤ s * g * H := mul_nonneg (mul_nonneg (by linarith) hg0) h_ne_zero_173
    have key : 1 + s * (1 + (H + g)) ≤ s * (g + 2) * (1 + H) := by nlinarith
    calc r * (1 + s * (1 + (H + g))) ≤ r * (s * (g + 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_left key (by linarith)
      _ = r * s * (g + 2) * (1 + H) := by ring

end Corollaries_1.Curves_1
