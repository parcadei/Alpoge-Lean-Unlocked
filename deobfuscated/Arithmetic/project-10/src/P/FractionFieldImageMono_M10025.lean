module
public import P.CompatiblePolynomialPresentation_M72428

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core MvPolynomial IntermediateField

namespace RangeBounds

def sum_range_succ_1 (G : ℕ → ℕ) (b : ℕ) : ℕ := ∑ i ∈ Finset.range (b + 1), G i

theorem monotone_running_max (G : ℕ → ℕ) : Monotone (sum_range_succ_1 G) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem le_running_max_1 (G : ℕ → ℕ) (b : ℕ) : G b ≤ sum_range_succ_1 G b :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)

def growth_composition_bound (F V : ℕ → ℕ) (b : ℕ) : ℕ :=
  F (F (V b + 2 * b + 2) + (V b + 2 * b + 2)) + (F (V b + 2 * b + 2) + (V b + 2 * b + 2))

theorem coefficient_height_nat_cast {σ : Type} (c : ℤ) : coefficient_height (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold coefficient_height
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem projective_condition_one {X : ℕ} {σ : Type} : projective_point_field_condition X 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, coefficient_height_nat_cast]
  simp

theorem projective_condition_variable_1 {X : ℕ} (hX : 2 ≤ X) {σ : Type} (i : σ) : projective_point_field_condition X 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X], ?_⟩
  unfold coefficient_height
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using (by omega : 1 ≤ X)

theorem constant_bound_of_nat_abs_le_1 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : projective_point_field_condition X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [coefficient_height_nat_cast]; exact h⟩

theorem projective_point_field_condition_mono_1 (hSC : intermediate_field_integrality_2) {X a b : ℕ} (hX : 2 ≤ X) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : projective_point_field_condition X a P) (hab : a ≤ b) : projective_point_field_condition X b P :=
  (hSC σ X a b P P hX).1 h hab

theorem projective_condition_prod_variables (hSC : intermediate_field_integrality_2) {X : ℕ} (hX : 2 ≤ X) {σ : Type} :
    ∀ (n : ℕ) (f : Fin n → σ), projective_point_field_condition X n (∏ i, (MvPolynomial.X (f i) : MvPolynomial σ ℤ))
  | 0, f => by simpa using projective_condition_one (σ := σ) (X := X)
  | n + 1, f => by
    rw [Fin.prod_univ_succ]
    have h := (hSC σ X 1 n _ _ hX).2.2.2.1 (projective_condition_variable_1 hX (f 0)) (projective_condition_prod_variables hSC hX n fun i => f i.succ)
    rwa [Nat.add_comm 1 n] at h

theorem arithmetic_point_condition_one {X s : ℕ} (hX : 2 ≤ X) (n : ℕ) : arithmetic_point_condition X n (1 : integral_coordinate_family_1 s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem fraction_field_image_mono_2 (h_loc_23420 : arithmetic_point_stability) {X a n s : ℕ} {K : extension_index s} {f : K} (hX : 2 ≤ X) (h : IsFractionFieldImage X a f)
    (han : a ≤ n) : IsFractionFieldImage X n f := by
  obtain ⟨y, z, hy, hz, auxiliary_polynomial_substitution_1, sz, h_loc_8439, e⟩ := h
  exact ⟨y, z, hy, hz, (h_loc_23420 s X a n y y hX).1 auxiliary_polynomial_substitution_1 han, (h_loc_23420 s X a n z z hX).1 sz han, h_loc_8439, e⟩

theorem fraction_field_image_one {X n s : ℕ} {K : extension_index s} (hX : 2 ≤ X) : IsFractionFieldImage X n (1 : K) :=
  ⟨1, 1, by simpa using one_mem K, by simpa using one_mem K, arithmetic_point_condition_one hX n, arithmetic_point_condition_one hX n, one_ne_zero,
    by simp⟩

theorem field_factor_ne_zero {K : Type} [Field K] (a : K) : field_transform_2 a ≠ 0 := by
  unfold field_transform_2
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem fraction_field_image_closed {X n s : ℕ} {K : extension_index s} (hX : 2 ≤ X) {a : K} (h : IsFractionFieldImage X n a) : IsFractionFieldImage X n (field_transform_2 a) := by
  unfold field_transform_2
  split_ifs
  · exact fraction_field_image_one hX
  · exact h

theorem distinguished_element_nonzero_fraction_image (h_loc_23420 : arithmetic_point_stability) {X s : ℕ} (hX : 2 ≤ X) (K : extension_index s) (i : Fin s) :
    extension_index_element K i ≠ 0 ∧ IsFractionFieldImage X 1 (extension_index_element K i) := by
  have hcoe : ((restrict_derivation_to_int (MvPolynomial.X i) : integral_coordinate_family_1 s) : integral_index_type s) =
      algebraMap (extension_index_2 s) (integral_index_type s) (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨(map_ne_zero_iff _ (algebraMap (extension_index_2 s) K).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s))).mpr (X_ne_zero i)),
    restrict_derivation_to_int (MvPolynomial.X i), 1, ?_, by simpa using one_mem K,
    (h_loc_23420 s X 1 1 0 0 hX).2.2.2.2.1 _ (projective_condition_variable_1 hX i), arithmetic_point_condition_one hX 1, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

theorem integral_coordinate_is_integral {s : ℕ} (Θ : integral_coordinate_family_1 s) : IsIntegral (extension_index_2 s) (Θ : integral_index_type s) :=
  IsIntegral.tower_top (A := extension_index_2 s) (Θ.2 : IsIntegral (integral_parameter_space s) (Θ : integral_index_type s))

theorem finite_dimensional_integral_coordinates {s : ℕ} (Θ : integral_coordinate_family_1 s) : FiniteDimensional (extension_index_2 s) (integral_coordinates Θ) :=
  IntermediateField.adjoin.finiteDimensional (integral_coordinate_is_integral Θ)

theorem finrank_coordinates_le_minpoly_degree {s : ℕ} (Θ : integral_coordinate_family_1 s) :
    Module.finrank (extension_index_2 s) (integral_coordinates Θ) ≤ (minpoly (integral_parameter_space s) Θ).natDegree := by
  have hΘ : IsIntegral (integral_parameter_space s) Θ := integralClosure.isIntegral Θ
  have hm := minpoly.monic hΘ
  rw [IntermediateField.adjoin.finrank (integral_coordinate_is_integral Θ)]
  have h0 : Polynomial.aeval (Θ : integral_index_type s) ((minpoly (integral_parameter_space s) Θ).map (algebraMap (integral_parameter_space s) (extension_index_2 s))) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have h := Polynomial.aeval_algHom_apply (integral_coordinate_family_1 s).val Θ (minpoly (integral_parameter_space s) Θ)
    rw [minpoly.aeval, map_zero] at h
    exact h
  calc (minpoly (extension_index_2 s) (Θ : integral_index_type s)).natDegree
      ≤ ((minpoly (integral_parameter_space s) Θ).map (algebraMap (integral_parameter_space s) (extension_index_2 s))).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h0) (hm.map _).ne_zero
    _ = (minpoly (integral_parameter_space s) Θ).natDegree := hm.natDegree_map _

theorem frame_integrality_estimate (hSC : intermediate_field_integrality_2) (h_loc_23420 : arithmetic_point_stability) {F V : ℕ → ℕ}
    (hF : integral_complexity_bound F) (hV : presentation_transform_complexity_bounds V) (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ)
    (𝔽 : ArithmeticSpecialization_1 X b₀ s d t c) (𝒟 : CoordinateDerivations (integral_coordinates 𝔽.Θ)) (S : Finset (Frame d s))
    (𝒯 : RootedPolynomialTree 𝒟 (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) X b₁ S) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hb₁ : b₁ ≤ b)
    (hs : s ≤ b) (hd : d ≤ b) (hc : ∀ i, c i ≠ 0 ∧ c i ≠ 1) (φ : frame_family_type d s S) :
    𝒯.theta_coordinate_products φ ≠ 0 ∧ IsFractionFieldImage X (growth_composition_bound F V b) (𝒯.theta_coordinate_products φ) := by
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = V b + 2 * b + 2 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = F B₀ + B₀ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = F B₁ + B₁ := ⟨_, rfl⟩
  have hfi : growth_composition_bound F V b = B₂ := by rw [growth_composition_bound, ← hB₀, ← hB₁, ← hB₂]
  rw [hfi]
  haveI : FiniteDimensional (extension_index_2 s) (integral_coordinates 𝔽.Θ) := finite_dimensional_integral_coordinates 𝔽.Θ
  have hrank : ∀ n, b ≤ n → Module.finrank (extension_index_2 s) (integral_coordinates 𝔽.Θ) ≤ n := fun n hn =>
    (finrank_coordinates_le_minpoly_degree 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans hn))
  have h_mem_2065 := fun n (hn : b ≤ n) => hF X n s (integral_coordinates 𝔽.Θ) 𝒟 hX (hs.trans hn) (hrank n hn)
  have h_le_7644 : b ≤ B₀ := by omega
  have h_le_8266 : b ≤ B₁ := by omega
  have h_le_4190 : b ≤ B₂ := by omega
  have h_le_1768 : F B₀ ≤ B₁ := by omega
  have h_le_5403 : F B₁ ≤ B₂ := by omega
  have h_loc_8197 : 𝔽.χ (𝔽.g₀ : integral_coordinate_family_1 s) = (𝔽.g₀ : ℂ) := map_intCast 𝔽.χ 𝔽.g₀
  have hg0 : (𝔽.g₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr 𝔽.hg.1
  have h_loc_6318 : (𝔽.g₀ : integral_coordinate_family_1 s) ≠ 0 := fun h => hg0 (by rw [← h_loc_8197, h, map_zero])
  have h_loc_20745 : ((𝔽.g₀ : integral_coordinate_family_1 s) : integral_index_type s) = (𝔽.g₀ : integral_index_type s) := map_intCast (integral_coordinate_family_1 s).val 𝔽.g₀
  have h_loc_16778 : (𝔽.g₀ : integral_index_type s) ≠ 0 := by
    intro h
    apply h_loc_6318
    apply Subtype.ext
    rw [h_loc_20745, h]
    rfl
  have h_loc_21129 : ∀ i, ((𝔽.conj i : integral_coordinates 𝔽.Θ) : integral_index_type s) = (𝔽.y i : integral_index_type s) / (𝔽.g₀ : integral_index_type s) := by
    intro i
    show (integral_coordinates 𝔽.Θ).val (⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : integral_coordinates 𝔽.Θ)) = _
    rw [map_div₀, map_intCast]
    rfl
  have hx0 : ∀ i, 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : integral_index_type s) / 𝔽.g₀ = 0 := by
      rw [← h_loc_21129]
      exact congrArg Subtype.val h
    rcases div_eq_zero_iff.mp h1 with h1 | h1
    · have h3 : 𝔽.y i = 0 := Subtype.ext h1
      have h2 := (𝔽.hy i).2.2
      rw [h3, map_zero] at h2
      exact (hc i).1 ((mul_eq_zero.mp h2.symm).resolve_left hg0)
    · exact h_loc_16778 h1
  have hx1 : ∀ i, 1 - 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : integral_index_type s) / 𝔽.g₀ = 1 := by
      rw [← h_loc_21129]
      exact congrArg Subtype.val (sub_eq_zero.mp h).symm
    rw [div_eq_one_iff_eq h_loc_16778] at h1
    have h3 : 𝔽.y i = (𝔽.g₀ : integral_coordinate_family_1 s) := Subtype.ext (h1.trans h_loc_20745.symm)
    have h2 := (𝔽.hy i).2.2
    rw [h3, h_loc_8197] at h2
    exact (hc i).2 (mul_left_cancel₀ hg0 (h2.symm.trans (mul_one _).symm))
  have h_loc_11466 : arithmetic_point_condition X b₀ (𝔽.g₀ : integral_coordinate_family_1 s) := by
    have h := (h_loc_23420 s X b₀ b₀ 0 0 hX).2.2.2.2.1 (C 𝔽.g₀) (constant_bound_of_nat_abs_le_1 𝔽.hg.2)
    rwa [eq_intCast C, map_intCast] at h
  have h_loc_11968 : ∀ i, IsFractionFieldImage X B₀ (𝔽.conj i) := fun i => fraction_field_image_mono_2 h_loc_23420 hX
    ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [h_loc_20745]; exact intCast_mem _ _, (𝔽.hy i).2.1, h_loc_11466, h_loc_6318,
      by rw [h_loc_21129, h_loc_20745, div_mul_cancel₀ _ h_loc_16778]⟩ (by omega)
  have h_loc_3502 : arithmetic_point_condition X 0 𝔽.ζ := by
    intro χ' r _ _
    have ten_101 : ‖χ' 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    rw [pow_zero]
    exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).mp ten_101)
  have h_loc_2754 : IsFractionFieldImage X 0 𝔽.roots_of_unity_eq_of_dist_lt_one :=
    ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simpa using one_mem (integral_coordinates 𝔽.Θ), h_loc_3502, arithmetic_point_condition_one hX 0, one_ne_zero, by
      rw [OneMemClass.coe_one, mul_one]
      rfl⟩
  have prime_measure_eq_1 : 𝔽.roots_of_unity_eq_of_dist_lt_one ≠ 0 := by
    intro h
    have h1 : (𝔽.ζ : integral_index_type s) = 0 := congrArg Subtype.val h
    have h2 : 𝔽.ζ = 0 := Subtype.ext h1
    have h3 := 𝔽.hζ.2.1
    rw [h2, zero_pow (Nat.factorial_ne_zero d)] at h3
    exact zero_ne_one h3
  have h_loc_18213 : ∀ j, extension_index_element (integral_coordinates 𝔽.Θ) j ≠ 0 ∧ IsFractionFieldImage X B₀ (extension_index_element (integral_coordinates 𝔽.Θ) j) := fun j =>
    ⟨(distinguished_element_nonzero_fraction_image h_loc_23420 hX _ j).1, fraction_field_image_mono_2 h_loc_23420 hX (distinguished_element_nonzero_fraction_image h_loc_23420 hX _ j).2 (by omega)⟩
  have com_102 : ∀ a : TensorDensityOperator d, eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj a ≠ 0 ∧ IsFractionFieldImage X B₀ (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj a) :=
    fun a => ⟨field_factor_ne_zero _, fraction_field_image_mono_2 h_loc_23420 hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).1 (by omega)⟩
  have hbase : ∀ a : TensorDensityOperator d, field_transform_2 (a.exists_valuation_adapted_coordinates 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) ≠ 0 ∧ IsFractionFieldImage X B₀ (field_transform_2 (a.exists_valuation_adapted_coordinates 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj)) :=
    fun a => ⟨field_factor_ne_zero _, fraction_field_image_mono_2 h_loc_23420 hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).2 (by omega)⟩
  have hframe : ∀ (β : Fin s → Option (TensorDensityOperator d)) (i : Fin s),
      optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β i ≠ 0 ∧ IsFractionFieldImage X B₀ (optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β i) := by
    intro β i
    unfold optional_coordinate
    cases β i with
    | none => exact h_loc_18213 i
    | some a => exact com_102 a
  have h_le_937 : ∀ (β : Fin s → Option (TensorDensityOperator d)) (j : Fin s) (o : Option (Fin s)),
      IsFractionFieldImage X B₀ (orbit_coordinate_vector (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β j o) := by
    intro β j o
    cases o with
    | none => exact (h_loc_18213 j).2
    | some i => exact (hframe β i).2
  have h_loc_12183 : ∀ (β : S) (o : Option (Fin s)), projective_point_field_condition X B₀ (pderiv o (𝒯.P β)) := fun β o =>
    projective_point_field_condition_mono_1 hSC hX ((hSC _ X b₁ b₁ (𝒯.P β) (𝒯.P β) hX).2.2.2.2.1 o (𝒯.interpolation_bound_of_height β).2) (by omega)
  have hpd : ∀ (β : S) (o : Option (Fin s)), IsFractionFieldImage X B₂
      (field_transform_2 (aeval (orbit_coordinate_vector (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) (β : Fin s → Option (TensorDensityOperator d)) (𝒯.pos β))
        (pderiv o (𝒯.P β)))⁻¹) := by
    intro β o
    have hE := (h_mem_2065 B₀ h_le_7644).2.2 (Option (Fin s)) (orbit_coordinate_vector (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β (𝒯.pos β))
      (pderiv o (𝒯.P β)) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (h_le_937 β (𝒯.pos β))
      (h_loc_12183 β o)
    exact fraction_field_image_mono_2 h_loc_23420 hX (fraction_field_image_closed hX ((h_mem_2065 B₁ h_le_8266).1 _ (fraction_field_image_mono_2 h_loc_23420 hX hE h_le_1768)).1) (by omega)
  have hderiv : ∀ i j, IsFractionFieldImage X B₂ (field_transform_2 (𝒟.D j (𝔽.conj i))) := fun i j =>
    fraction_field_image_mono_2 h_loc_23420 hX (fraction_field_image_closed hX (((h_mem_2065 B₀ h_le_7644).1 _ (h_loc_11968 i)).2 j)) (by omega)
  have hsub : ∀ i, IsFractionFieldImage X B₂ (1 - 𝔽.conj i) := by
    intro i
    have hP : projective_point_field_condition X B₀ (1 + -MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) :=
      projective_point_field_condition_mono_1 hSC hX ((hSC (Fin 1) X 0 1 1 (-MvPolynomial.X 0) hX).2.2.1 projective_condition_one
        ((hSC (Fin 1) X 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0) hX).2.1 (projective_condition_variable_1 hX 0))) (by omega)
    have h := (h_mem_2065 B₀ h_le_7644).2.2 (Fin 1) (fun _ => 𝔽.conj i) _ (by rw [Fintype.card_fin]; omega)
      (fun _ => h_loc_11968 i) hP
    rw [map_add, map_one, map_neg, aeval_X, ← sub_eq_add_neg] at h
    exact fraction_field_image_mono_2 h_loc_23420 hX h (by omega)
  have h_loc_5995 : ∀ β : S,
      (∏ i, optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β i) / 𝒟.det (optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β) ≠ 0 ∧
      IsFractionFieldImage X B₂ ((∏ i, optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β i) /
        𝒟.det (optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β)) := by
    intro β
    have hP : (∏ i, optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β i) =
        aeval (optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β) (∏ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) ℤ)) := by
      rw [map_prod]
      simp only [aeval_X]
    have height_bound_prod : IsFractionFieldImage X (F B₀) (∏ i, optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β i) := by
      rw [hP]
      exact (h_mem_2065 B₀ h_le_7644).2.2 (Fin s) _ _ (by rw [Fintype.card_fin]; omega) (fun i => (hframe β i).2)
        (projective_point_field_condition_mono_1 hSC hX (projective_condition_prod_variables hSC hX s id) (by omega))
    have dif_105 : IsFractionFieldImage X (F B₀) (𝒟.det (optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β)) :=
      (h_mem_2065 B₀ h_le_7644).2.1 _ (fun a => (hframe β a).2)
    have hinv : IsFractionFieldImage X B₁ (𝒟.det (optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β))⁻¹ :=
      ((h_mem_2065 B₁ h_le_8266).1 _ (fraction_field_image_mono_2 h_loc_23420 hX dif_105 h_le_1768)).1
    have h_loc_4710 : projective_point_field_condition X B₁ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) :=
      projective_point_field_condition_mono_1 hSC hX ((hSC (Fin 2) X 1 1 _ _ hX).2.2.2.1 (projective_condition_variable_1 hX 0) (projective_condition_variable_1 hX 1)) (by omega)
    have hq : (∏ i, optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β i) / 𝒟.det (optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β) =
        aeval ![∏ i, optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β i, (𝒟.det (optional_coordinate (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) β))⁻¹]
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) := by
      simp [div_eq_mul_inv]
    refine ⟨div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hframe β i).1) (𝒯.interpolation_bound_of_height β).1, ?_⟩
    rw [hq]
    refine fraction_field_image_mono_2 h_loc_23420 hX ((h_mem_2065 B₁ h_le_8266).2.2 (Fin 2) _ _ (by rw [Fintype.card_fin]; omega) ?_ h_loc_4710) h_le_5403
    intro i
    fin_cases i
    · exact fraction_field_image_mono_2 h_loc_23420 hX height_bound_prod h_le_1768
    · exact hinv
  have h_loc_3471 : ∀ ψ, 𝒯.theta_coordinate_products (false, ψ) ≠ 0 ∧ IsFractionFieldImage X B₂ (𝒯.theta_coordinate_products (false, ψ)) := by
    rintro (j | a | a | ⟨i, _ | _⟩ | ⟨i, j⟩ | ⟨⟩ | ⟨β, k⟩)
    · exact ⟨(h_loc_18213 j).1, fraction_field_image_mono_2 h_loc_23420 hX (h_loc_18213 j).2 (by omega)⟩
    · exact ⟨(com_102 a).1, fraction_field_image_mono_2 h_loc_23420 hX (com_102 a).2 (by omega)⟩
    · exact ⟨(hbase a).1, fraction_field_image_mono_2 h_loc_23420 hX (hbase a).2 (by omega)⟩
    · exact ⟨hx0 i, fraction_field_image_mono_2 h_loc_23420 hX (h_loc_11968 i) (by omega)⟩
    · exact ⟨hx1 i, hsub i⟩
    · exact ⟨field_factor_ne_zero _, hderiv i j⟩
    · exact ⟨prime_measure_eq_1, fraction_field_image_mono_2 h_loc_23420 hX h_loc_2754 (Nat.zero_le _)⟩
    · simp only [RootedPolynomialTree.theta_coordinate_products, Bool.false_eq_true, ↓reduceIte, Sum.elim_inr]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      · exact ⟨field_factor_ne_zero _, hpd β none⟩
      · exact ⟨field_factor_ne_zero _, hpd β (some (𝒯.pos β))⟩
      · exact h_loc_5995 β
  obtain ⟨e, ψ⟩ := φ
  cases e
  · exact h_loc_3471 ψ
  · have h : 𝒯.theta_coordinate_products (true, ψ) = (𝒯.theta_coordinate_products (false, ψ))⁻¹ := rfl
    rw [h]
    exact ⟨inv_ne_zero (h_loc_3471 ψ).1, ((h_mem_2065 B₂ h_le_4190).1 _ (h_loc_3471 ψ).2).1⟩

end RangeBounds

open RangeBounds in
theorem integral_intermediate_field_condition_1 : intermediate_field_condition_34 := by
  rintro hSC h_loc_23420 ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
  refine ⟨growth_composition_bound (sum_range_succ_1 G₁) (sum_range_succ_1 G₂), fun G _ hle => ?_⟩
  have hF := hG₁ _ (monotone_running_max G₁) (le_running_max_1 G₁)
  have hV := hG₂ _ (monotone_running_max G₂) (le_running_max_1 G₂)
  intro X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h0, hfr⟩ := frame_integrality_estimate hSC h_loc_23420 hF hV X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h0, fraction_field_image_mono_2 h_loc_23420 hX hfr (hle b)⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
