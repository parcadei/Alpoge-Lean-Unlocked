import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

namespace SiegelGeometry.F
open MvPolynomial

section
variable {κ : Type}

private theorem eval_smul_of_homogeneous_ternary {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k)
    (s : ℂ) (y : κ → ℂ) : eval (s • y) F = s ^ k * eval y F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i ∈ d.support, d i = k := by
    rw [← hF (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp_rw [smul_eq_mul, Finsupp.sum, Pi.one_apply, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hk]
  ring

private theorem coeff_map_int_mem_range (q : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (map (Int.castRingHom ℂ) q).coeff m ∈ Set.range ((↑) : ℤ → ℂ) := by
  rw [coeff_map]
  exact ⟨_, rfl⟩

private theorem eval_eq_zero_of_mem_relation_ideal {K : Set ℂ} {x : κ → ℂ} {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ polynomial_relation_ideal K x) : eval x Q = 0 := by
  have hle : polynomial_relation_ideal K x ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr hP.2
  exact RingHom.mem_ker.mp (hle hQ)

private theorem algebraic_numbers_le_alg_closed (K : Subfield ℂ) (hK : IsAlgClosed K) :
    Alg_100 ≤ K := by
  intro z hz
  have h_loc_12673 : z ∈ algebraicClosure ℚ ℂ := hz
  have hlo_158 : IsIntegral K z := (mem_algebraicClosure_iff'.mp h_loc_12673).tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K z
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hlo_158))
  rw [← hy]
  exact y.2

end

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ}

private theorem frame_eq_smul_normalized {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) : θ τ = θ τ c₀ • exists_intermediate_field_with_indep_generators θ c₀ τ := by
  funext c
  simp [exists_intermediate_field_with_indep_generators, mul_div_cancel₀ _ h]

private theorem homogeneous_eval_zero_of_frame_change {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (hτ : eval (θ τ) F = 0) : eval (exists_intermediate_field_with_indep_generators θ c₀ τ) F = 0 := by
  rw [frame_eq_smul_normalized h, eval_smul_of_homogeneous_ternary hF] at hτ
  exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ h)

private theorem homogeneous_vanish_of_normalized {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ}
    {k : ℕ} (hF : F.IsHomogeneous k) (hτ : eval (exists_intermediate_field_with_indep_generators θ c₀ τ) F = 0) : eval (θ τ) F = 0 := by
  rw [frame_eq_smul_normalized h, eval_smul_of_homogeneous_ternary hF, hτ, mul_zero]

end

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem sized_polynomial_coordinate_bound (hK2 : projective_image_homogenization_principle) (hG : frame_zilber_pink_height_bound) (hM : ProjectiveImageCriterion X θ 𝒯) {W : Set A}
    {K : Set ℂ} (hW : matrix_domain_condition X (exists_valuation_comparison_family θ) W) (hKc : K.Countable) : ∃ p ∈ W, W ⊆ exists_column_choice_for_det_product X θ K p := by
  have h_loc_22594 : W ⊆ X := by
    obtain ⟨⟨T₀, -, h_loc_15393⟩, -⟩ := hW
    rw [h_loc_15393]
    exact fun τ h => h.1
  obtain ⟨τ₀, h_loc_6163⟩ := hW.2.1
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne τ₀ (h_loc_22594 h_loc_6163))
  obtain ⟨hB, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hprime, h_loc_20866, T, hT, h_loc_6248⟩ := hB W hW ⟨τ₀, h_loc_6163, hc₀⟩
  obtain ⟨x, hx, hgen⟩ := hG κ (vanishing_of_homogeneous_saturation θ c₀ W) (K ∪ Set.range ((↑) : ℤ → ℂ)) hprime
    (hKc.union (Set.countable_range _))
  have h_loc_6446 : ∏ i ∈ T, x i ≠ 0 := by
    intro h0
    refine h_loc_6248 (hgen _ (fun m => Or.inr ?_) ?_)
    · have is_unit_of_matrix_base_change : (∏ i ∈ T, MvPolynomial.X i : MvPolynomial κ ℂ) =
          map (Int.castRingHom ℂ) (∏ i ∈ T, MvPolynomial.X i) := by
        simp [map_prod]
      rw [is_unit_of_matrix_base_change]
      exact coeff_map_int_mem_range _ m
    · simp only [map_prod, eval_X]
      exact h0
  have h_le_2645 : vanishing_of_homogeneous_saturation θ c₀ X ≤ vanishing_of_homogeneous_saturation θ c₀ W :=
    vanishingIdeal_anti_mono (Set.image_mono fun τ h => ⟨h_loc_22594 h.1, h.2⟩)
  obtain ⟨p, hp, hpc, hpx⟩ := (hC _ h_le_2645).1 x hx ⟨T, hT, h_loc_6446⟩
  rw [h_loc_20866] at hp
  refine ⟨p, hp, fun σ hσ => ⟨h_loc_22594 hσ, ?_⟩⟩
  rintro f ⟨k, F, hF, h_monic_23, rfl⟩ hfp
  have h_ne_zero_818 : eval x F = 0 := hpx ▸ homogeneous_eval_zero_of_frame_change hpc hF hfp
  rw [← h_loc_20866] at hσ
  exact hσ.2 F (hgen F (fun m => Or.inl (h_monic_23 m)) h_ne_zero_818) k hF

private theorem normalized_frame_domain (hK1 : coordinate_field) (hK2 : projective_image_homogenization_principle) (h_loc_5254 : zilber_pink_height_conjecture) (hP1 : scaled_corrections_mem_valuation_subring)
    (hM : ProjectiveImageCriterion X θ 𝒯) (hX : ideal_locus_condition θ Alg_100 X) (K : Subfield ℂ) (hK : IsAlgClosed K) {p : A}
    (hp : p ∈ X) {c₀ : κ} (hc₀ : θ p c₀ ≠ 0) :
    matrix_domain_condition X (exists_valuation_comparison_family θ) (exists_column_choice_for_det_product X θ K p) ∧ vanishing_of_homogeneous_saturation θ c₀ (exists_column_choice_for_det_product X θ K p) = polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p) ∧
      ∀ r, r ≤ dim X (exists_valuation_comparison_family θ) (exists_column_choice_for_det_product X θ K p) ↔
        ∃ j : Fin r → κ, AlgebraicIndependent K (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) := by
  have hprime : (polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p)).IsPrime := (hP1 κ K (exists_intermediate_field_with_indep_generators θ c₀ p)).1 hK
  have bounded_field_representation_one : exists_intermediate_field_with_indep_generators θ c₀ p c₀ = 1 := div_self hc₀
  have hsub : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p) := by
    refine Ideal.subset_span ⟨fun m => ?_, by simp [bounded_field_representation_one]⟩
    have is_unit_of_matrix_base_change : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) =
        map (Int.castRingHom ℂ) (MvPolynomial.X c₀ - 1) := by
      simp
    obtain ⟨n, hn⟩ := is_unit_of_matrix_base_change ▸ coeff_map_int_mem_range (MvPolynomial.X c₀ - 1) m
    rw [← hn]
    exact intCast_mem K n
  have h_loc_9264 : exists_homogenization X θ (polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p)) = exists_column_choice_for_det_product X θ K p := by
    ext τ
    constructor
    · rintro ⟨hτ, hQ⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨k, F, hF, h_monic_23, rfl⟩ hfp
      exact hQ F (Ideal.subset_span ⟨h_monic_23, homogeneous_eval_zero_of_frame_change hc₀ hF hfp⟩) k hF
    · rintro ⟨hτ, hloc⟩
      refine ⟨hτ, fun Q hQ k h_mem_811 => ?_⟩
      refine Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) ?_ ?_ ?_ ?_
        ((hP1 κ K (exists_intermediate_field_with_indep_generators θ c₀ p)).2.1 Q hQ k h_mem_811)
      · rintro F ⟨hF, h_monic_23, h_ne_zero_818⟩
        exact hloc (fun σ => eval (θ σ) F) ⟨k, F, hF, h_monic_23, rfl⟩ (homogeneous_vanish_of_normalized hc₀ hF h_ne_zero_818)
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro a b _ hb
        simp [smul_eval, hb]
  have hT : ∃ T ∈ 𝒯, ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial κ ℂ) ∉ polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p) := by
    obtain ⟨T, hT, h_ne_zero_192⟩ := hM.exists_bounded_eliminant_of_invariant_family p hp
    refine ⟨T, hT, fun hmem => ?_⟩
    have h0 := eval_eq_zero_of_mem_relation_ideal hmem
    simp only [map_prod, eval_X] at h0
    obtain ⟨i, hi, hxi⟩ := Finset.prod_eq_zero_iff.mp h0
    have h_loc_19918 : θ p i / θ p c₀ = 0 := hxi
    exact Finset.prod_ne_zero_iff.mp h_ne_zero_192 i hi ((div_eq_zero_iff.mp h_loc_19918).resolve_right hc₀)
  have h_le_8419 : vanishing_of_homogeneous_saturation θ c₀ X ≤ polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p) := by
    intro Q hQ
    have h_loc_18077 : ∀ τ ∈ X, θ τ c₀ ≠ 0 → eval (exists_intermediate_field_with_indep_generators θ c₀ τ) Q = 0 := fun τ hτ h_loc_6168 =>
      (mem_vanishingIdeal_iff.mp hQ) _ ⟨τ, ⟨hτ, h_loc_6168⟩, rfl⟩
    let H : MvPolynomial κ ℂ := MvPolynomial.X c₀ * ∑ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent i Q * MvPolynomial.X c₀ ^ (Q.totalDegree - i)
    have hH : H.IsHomogeneous (Q.totalDegree + 1) := by
      rw [add_comm]
      refine (isHomogeneous_X ℂ c₀).mul (IsHomogeneous.sum _ _ _ fun i hi => ?_)
      have hi' : i + (Q.totalDegree - i) = Q.totalDegree :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simpa [hi'] using (homogeneousComponent_isHomogeneous i Q).mul
        (isHomogeneous_X_pow (R := ℂ) c₀ (Q.totalDegree - i))
    have h_mem_1209 : ∀ y : κ → ℂ, y c₀ = 1 → eval y H = eval y Q := by
      intro y hy
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hy]
    have h_cont_93 : ∀ τ ∈ X, eval (θ τ) H = 0 := by
      intro τ hτ
      by_cases h_loc_6168 : θ τ c₀ = 0
      · simp [H, h_loc_6168]
      · exact homogeneous_vanish_of_normalized h_loc_6168 hH
          ((h_mem_1209 (exists_intermediate_field_with_indep_generators θ c₀ τ) (div_self h_loc_6168)).trans (h_loc_18077 τ hτ h_loc_6168))
    have h_mem_1459 : H ∈ polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p) := by
      refine Submodule.span_induction (p := fun F _ => F ∈ polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p)) ?_ ?_ ?_ ?_
        (hX (Q.totalDegree + 1) H hH h_cont_93)
      · rintro F ⟨hF, h_arg_3300, h_mem_1992⟩
        exact Ideal.subset_span ⟨fun m => algebraic_numbers_le_alg_closed K hK (h_arg_3300 m),
          homogeneous_eval_zero_of_frame_change hc₀ hF (h_mem_1992 p hp)⟩
      · exact zero_mem _
      · intro a b _ _ ha hb
        exact add_mem ha hb
      · intro a b _ hb
        rw [smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hb
    have uniform_intermediate_valuation_condition_1 : Ideal.Quotient.mk (polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p)) (MvPolynomial.X c₀) = 1 := by
      rw [Ideal.Quotient.eq.mpr hsub, map_one]
    have h_loc_2650 : Ideal.Quotient.mk (polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p)) H =
        Ideal.Quotient.mk (polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p)) Q := by
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, uniform_intermediate_valuation_condition_1]
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h_mem_1459 ⊢
    rw [← h_loc_2650]
    exact h_mem_1459
  obtain ⟨-, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨intermediate_field_valuation_condition_holds_3, h_loc_18154⟩ := (hC _ h_le_8419).2 hprime hT
  rw [h_loc_9264] at intermediate_field_valuation_condition_holds_3 h_loc_18154
  refine ⟨intermediate_field_valuation_condition_holds_3, h_loc_18154, fun r => ?_⟩
  rw [(h_loc_5254 A κ X θ 𝒯 hM).2 _ c₀ intermediate_field_valuation_condition_holds_3 ⟨p, ⟨hp, fun _ _ h => h⟩, hc₀⟩, h_loc_18154,
    (hK1 κ _ hprime).1 r]
  exact exists_congr fun j => (hP1 κ K (exists_intermediate_field_with_indep_generators θ c₀ p)).2.2 r j

end
end SiegelGeometry.F

theorem SiegelGeometry.F.binary_polynomial_of_height_bound : SiegelGeometry.F.coordinate_field → SiegelGeometry.F.projective_image_homogenization_principle → SiegelGeometry.F.zilber_pink_height_conjecture → SiegelGeometry.F.scaled_corrections_mem_valuation_subring → SiegelGeometry.F.frame_zilber_pink_height_bound → SiegelGeometry.F.BinaryPolynomial_1 := by
  intro hK1 hK2 h_loc_5254 hP1 hG A κ _ X θ 𝒯 hM
  refine ⟨fun W K hW hKc => sized_polynomial_coordinate_bound hK2 hG hM hW hKc, fun hX K hK p hp => ?_⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne p hp)
  exact ⟨(normalized_frame_domain hK1 hK2 h_loc_5254 hP1 hM hX K hK hp hc₀).1, fun c₁ hc₁ =>
    (normalized_frame_domain hK1 hK2 h_loc_5254 hP1 hM hX K hK hp hc₁).2⟩
