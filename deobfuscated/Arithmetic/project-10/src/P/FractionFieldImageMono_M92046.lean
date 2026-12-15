module
public import P.CompatiblePolynomialPresentation_M72428

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial IntermediateField

private def integral_tower_bound (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), f k

private theorem monotone_finite_envelope (f : ℕ → ℕ) : Monotone (integral_tower_bound f) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

private theorem le_finite_envelope (f : ℕ → ℕ) (n : ℕ) : f n ≤ integral_tower_bound f n :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)

def integral_adjoin_bound (G : ℕ → ℕ) (b : ℕ) : ℕ := 2 * b + 1 + G b

def integral_coordinate_bound_2 (root_coordinate_subspace combined_directional_data : ℕ → ℕ) (b : ℕ) : ℕ := root_coordinate_subspace (integral_adjoin_bound combined_directional_data b)

theorem projective_point_field_condition_mono {σ : Type} {X n m : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : projective_point_field_condition 2 n P)
    (hnm : n ≤ m) : projective_point_field_condition X m P :=
  ⟨h.1.trans hnm, h.2.trans ((Nat.pow_le_pow_left hX n).trans (Nat.pow_le_pow_right (by omega) hnm))⟩

theorem arithmetic_point_of_conjugates_le_one {X b s : ℕ} (hX : 2 ≤ X) {y : integral_coordinate_family_1 s} (h : ∀ χ : integral_coordinate_family_1 s →+* ℂ, ‖χ y‖ ≤ 1) :
    arithmetic_point_condition X b y := by
  intro χ r hr _
  refine (h χ).trans (one_le_pow₀ ?_)
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem fraction_field_image_mono_2 (hH : arithmetic_point_stability) {X a b s : ℕ} (hX : 2 ≤ X) {K : extension_index s} {f : K} (h : IsFractionFieldImage X a f)
    (hab : a ≤ b) : IsFractionFieldImage X b f := by
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, hf⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 h_loc_3987 hab, (hH s X a b z z hX).1 h_mem_2001 hab, h_loc_8439, hf⟩

private theorem fraction_field_image_one {X b s : ℕ} (hX : 2 ≤ X) (K : extension_index s) : IsFractionFieldImage X b (1 : K) :=
  ⟨1, 1, by simp, by simp, arithmetic_point_of_conjugates_le_one hX fun χ => by simp,
    arithmetic_point_of_conjugates_le_one hX fun χ => by simp, one_ne_zero, by simp⟩

theorem fraction_field_image_closed {X b s : ℕ} (hX : 2 ≤ X) {K : extension_index s} {f : K} (h : IsFractionFieldImage X b f) : IsFractionFieldImage X b (field_transform_2 f) := by
  unfold field_transform_2
  split_ifs
  · exact fraction_field_image_one hX K
  · exact h

theorem integral_coordinate_is_integral_1 {s : ℕ} (Θ : integral_coordinate_family_1 s) : IsIntegral (extension_index_2 s) (Θ : integral_index_type s) :=
  ((mem_integralClosure_iff (integral_parameter_space s) (integral_index_type s)).1 Θ.2).tower_top

theorem finrank_coordinates_le_minpoly_degree {s : ℕ} (Θ : integral_coordinate_family_1 s) :
    Module.finrank (extension_index_2 s) (integral_coordinates Θ) ≤ (minpoly (integral_parameter_space s) Θ).natDegree := by
  have hi : IsIntegral (integral_parameter_space s) (Θ : integral_index_type s) := (mem_integralClosure_iff (integral_parameter_space s) (integral_index_type s)).1 Θ.2
  rw [integral_coordinates, adjoin.finrank (integral_coordinate_is_integral_1 Θ)]
  have hm := minpoly.monic hi
  have hp : ((minpoly (integral_parameter_space s) (Θ : integral_index_type s)).map (algebraMap (integral_parameter_space s) (extension_index_2 s))) ≠ 0 :=
    (hm.map _).ne_zero
  have hd := minpoly.degree_le_of_ne_zero (extension_index_2 s) (Θ : integral_index_type s) hp
    (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have := Polynomial.natDegree_le_natDegree hd
  rw [hm.natDegree_map] at this
  have heq : minpoly (integral_parameter_space s) (Θ : integral_index_type s) = minpoly (integral_parameter_space s) Θ :=
    minpoly.algebraMap_eq Subtype.val_injective Θ
  rwa [heq] at this

theorem specialization_mem_fraction_field_image {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : ArithmeticSpecialization_1 X b₀ s d t c) :
    IsFractionFieldImage X b 𝔽.roots_of_unity_eq_of_dist_lt_one := by
  have hζ : arithmetic_point_condition X b 𝔽.ζ := arithmetic_point_of_conjugates_le_one hX fun χ => by
    have h1 : ‖χ 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).1 h1).le
  exact ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simp, hζ, arithmetic_point_of_conjugates_le_one hX fun χ => by simp, one_ne_zero,
    by simp [ArithmeticSpecialization_1.roots_of_unity_eq_of_dist_lt_one]⟩

theorem conjugate_mem_fraction_field_image {X b₀ s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : ArithmeticSpecialization_1 X b₀ s d t c)
    (i : Fin d) : IsFractionFieldImage X b₀ (𝔽.conj i) := by
  have hcast : ((𝔽.g₀ : integral_coordinate_family_1 s) : integral_index_type s) = (𝔽.g₀ : integral_index_type s) := by simp
  have h_loc_8439 : (𝔽.g₀ : integral_coordinate_family_1 s) ≠ 0 := by
    intro h
    have := congrArg 𝔽.χ h
    rw [map_intCast, map_zero, Int.cast_eq_zero] at this
    exact 𝔽.hg.1 this
  have hg0 : (𝔽.g₀ : integral_index_type s) ≠ 0 := by
    rw [← hcast]
    exact fun h => h_loc_8439 (Subtype.ext h)
  have h_loc_10879 : arithmetic_point_condition X b₀ (𝔽.g₀ : integral_coordinate_family_1 s) := by
    intro χ r hr _
    rw [map_intCast, Complex.norm_intCast]
    have h1 : |(𝔽.g₀ : ℝ)| ≤ (X : ℝ) ^ b₀ := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast 𝔽.hg.2
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith
  refine ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [hcast]; exact intCast_mem _ _, (𝔽.hy i).2.1, h_loc_10879, h_loc_8439, ?_⟩
  rw [hcast]
  simp only [ArithmeticSpecialization_1.conj, IntermediateField.coe_div, SubringClass.coe_intCast]
  exact div_mul_cancel₀ _ hg0

theorem arithmetic_specialization_bound_1 (hH : arithmetic_point_stability) (hG : nonempty_coordinate_derivations) {root_coordinate_subspace combined_directional_data : ℕ → ℕ} (hF : integral_complexity_bound root_coordinate_subspace)
    (hS : tensor_density_laurent_representation_bound combined_directional_data) (h_le_6322 : Monotone combined_directional_data) {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ}
    (𝔽 : ArithmeticSpecialization_1 X b₀ s d t c) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hs : s ≤ b) (hd : d ≤ b) (a : TensorDensityOperator d) :
    IsFractionFieldImage X (integral_coordinate_bound_2 root_coordinate_subspace combined_directional_data b) (a.exists_valuation_adapted_coordinates 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) ∧
      IsFractionFieldImage X (integral_coordinate_bound_2 root_coordinate_subspace combined_directional_data b) (a.val 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) := by
  haveI : FiniteDimensional (extension_index_2 s) (integral_coordinates 𝔽.Θ) := adjoin.finiteDimensional (integral_coordinate_is_integral_1 𝔽.Θ)
  obtain ⟨𝒟⟩ := hG s (integral_coordinates 𝔽.Θ)
  have h_le_1937 : b ≤ integral_adjoin_bound combined_directional_data b := by unfold integral_adjoin_bound; omega
  have h_le_6850 := hF X (integral_adjoin_bound combined_directional_data b) s (integral_coordinates 𝔽.Θ) 𝒟 hX (hs.trans h_le_1937)
    ((finrank_coordinates_le_minpoly_degree 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans h_le_1937)))
  obtain ⟨P, P', hP, hP', exi_115⟩ := hS d a
  have h_loc_15145 := exi_115 (integral_coordinates 𝔽.Θ) 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj
  have hconj : ∀ i, IsFractionFieldImage X (integral_adjoin_bound combined_directional_data b) (𝔽.conj i) := fun i =>
    fraction_field_image_mono_2 hH hX (conjugate_mem_fraction_field_image hX 𝔽 i) (hb₀.trans h_le_1937)
  have hargs : ∀ o : Option (Fin d × Bool), IsFractionFieldImage X (integral_adjoin_bound combined_directional_data b)
      (o.elim 𝔽.roots_of_unity_eq_of_dist_lt_one fun p => if p.2 then (𝔽.conj p.1)⁻¹ else 𝔽.conj p.1) := by
    rintro (_ | ⟨i, _ | _⟩)
    · exact specialization_mem_fraction_field_image hX 𝔽
    · exact hconj i
    · exact (h_le_6850.1 _ (hconj i)).1
  have hcard : Fintype.card (Option (Fin d × Bool)) ≤ integral_adjoin_bound combined_directional_data b := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, integral_adjoin_bound]
    omega
  have h_le_1996 : combined_directional_data d ≤ integral_adjoin_bound combined_directional_data b := (h_le_6322 hd).trans (by unfold integral_adjoin_bound; omega)
  refine ⟨?_, ?_⟩
  · rw [← h_loc_15145.1]
    exact h_le_6850.2.2 _ _ P hcard hargs (projective_point_field_condition_mono hX hP h_le_1996)
  · rw [← h_loc_15145.2]
    exact h_le_6850.2.2 _ _ P' hcard hargs (projective_point_field_condition_mono hX hP' h_le_1996)

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 in
theorem w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.integral_model_intermediate_field_property : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.intermediate_field_hypothesis_3 := by
  rintro hH hG ⟨root_coordinate_subspace, h_loc_23403⟩ ⟨combined_directional_data, h_le_6322⟩
  refine ⟨integral_coordinate_bound_2 (integral_tower_bound root_coordinate_subspace) (integral_tower_bound combined_directional_data), fun G _ hlo_167 => ?_⟩
  have hF := h_loc_23403 _ (monotone_finite_envelope root_coordinate_subspace) (le_finite_envelope root_coordinate_subspace)
  have hS := h_le_6322 _ (monotone_finite_envelope combined_directional_data) (le_finite_envelope combined_directional_data)
  intro X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  obtain ⟨h1, h2⟩ := arithmetic_specialization_bound_1 hH hG hF hS (monotone_finite_envelope combined_directional_data) 𝔽 hX hb₀ hs hd a
  exact ⟨fraction_field_image_mono_2 hH hX (fraction_field_image_closed hX h2) (hlo_167 b), fraction_field_image_mono_2 hH hX (fraction_field_image_closed hX h1) (hlo_167 b)⟩
