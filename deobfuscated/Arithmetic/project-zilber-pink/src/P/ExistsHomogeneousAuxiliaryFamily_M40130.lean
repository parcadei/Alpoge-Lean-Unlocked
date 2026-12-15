import P.NormSqMulPowLeSumOfSquares_M28955

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

def index_evaluation (r : ℕ) : IteratedIdealBounds r ℚ →ₗ[ℚ] analytic_index_space r → ℚ where
  toFun := cartier_operator_of_perfect_field
  map_add' S S' := funext fun o => by simp [cartier_operator_of_perfect_field, add_mulVec]
  map_smul' a S := funext fun o => by simp [cartier_operator_of_perfect_field, smul_mulVec]
def exists_homogeneous_auxiliary_family (β : is_admissible_complex_matrix g r M →₀ ℕ) : IteratedIdealBounds r ℚ →ₗ[ℚ] ℚ := Fintype.linearCombination ℚ (fun o => (norm_sq_mul_pow_le_sum_of_squares β o : ℚ)) ∘ₗ index_evaluation r
theorem weight_eq_rational_weight (β : is_admissible_complex_matrix g r M →₀ ℕ) (S : IteratedIdealBounds r ℚ) : exists_homogeneous_auxiliary_family β S = wt (cartier_operator_of_perfect_field S) β := by
  rw [exists_homogeneous_auxiliary_family, LinearMap.comp_apply, Fintype.linearCombination_apply, weight_eq_sum_1]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem auxiliary_family_congr {β β' : is_admissible_complex_matrix g r M →₀ ℕ} : monomial_compatibility 𝔲 β β' ↔ degree β = degree β' ∧ ∀ S ∈ 𝔲, exists_homogeneous_auxiliary_family β S = exists_homogeneous_auxiliary_family β' S :=
  and_congr_right' (forall₂_congr fun S _ => by rw [weight_eq_rational_weight, weight_eq_rational_weight, ← differential_height_block_diagonal, ← differential_height_block_diagonal]; rfl)
theorem homogeneous_family_sub (Z : FilteredRationalSection g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → IteratedIdealBounds r ℚ, (∀ j, S j ∈ 𝔲) ∧
    (∀ i j, exists_homogeneous_auxiliary_family (Z.β i) (S j) - exists_homogeneous_auxiliary_family (Z.β' i) (S j) = if i = j then 1 else 0) ∧
    ∀ A ∈ 𝔲, A = ∑ j, (exists_homogeneous_auxiliary_family (Z.β j) A - exists_homogeneous_auxiliary_family (Z.β' j) A) • S j := by
  let e := (LinearMap.pi fun i => (exists_homogeneous_auxiliary_family (Z.β i) - exists_homogeneous_auxiliary_family (Z.β' i)) ∘ₗ 𝔲.subtype).linearEquivOfInjective
    ((injective_iff_map_eq_zero _).2 fun A h => Subtype.ext (Z.ind A A.2 fun i => auxiliary_family_congr.2 ⟨Z.deg i, fun S m =>
      LinearMap.eqOn_span (by rintro _ rfl; exact sub_eq_zero.1 (congrFun h i)) m⟩)) (by simp)
  refine ⟨fun j => e.symm (Pi.single j 1), fun j => (e.symm _).2, fun i j =>
    (congrFun (e.apply_symm_apply (Pi.single j 1)) i).trans (Pi.single_apply _ _ _), fun A h => ?_⟩
  have := congrArg (fun x => 𝔲.subtype (e.symm x)) (pi_eq_sum_univ' (e ⟨A, h⟩))
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at this
  exact this
theorem dual_coordinate_sum_smul (Z : FilteredRationalSection g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → WittCoordinateLift r, (∀ A, A ∈ extend_matrix_subspace ℂ 𝔲 ↔ ∃ a : _ → ℂ, ∑ j, a j • S j = A) ∧
    ∀ (a : _ → ℂ) i, sq_box_card_le_pow (Z.β i) (∑ j, a j • S j) = a i + sq_box_card_le_pow (Z.β' i) (∑ j, a j • S j) := by
  obtain ⟨S, h1, h2, h3⟩ := homogeneous_family_sub Z
  refine ⟨fun j => (2 : ℂ) • (S j).map Rat.cast, fun A => ⟨fun h => ?_, ?_⟩, fun a i => ?_⟩
  · refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨B, hB, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => (exists_homogeneous_auxiliary_family (Z.β j) B - exists_homogeneous_auxiliary_family (Z.β' j) B : ℚ) / 2, ?_⟩
    conv_rhs => rw [h3 B hB]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rintro ⟨a, rfl⟩
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1 j, rfl⟩))
  · simp only [map_sum, map_smul, rational_weight_eq_half, ← weight_eq_rational_weight, sub_eq_iff_eq_add.1 (h2 _ _), smul_eq_mul]
    simp [add_div, mul_add, Finset.sum_add_distrib, apply_ite (Rat.cast : ℚ → ℂ), ite_div]
theorem intertwining_image_mem_conjugate_fields (D : dist_le_of_observable_family_close g r M 𝔲) (K : Subfield ℂ) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) {β β' : is_admissible_complex_matrix g r M →₀ ℕ}
    (k : monomial_compatibility 𝔲 β β') : local_congruence_of_intertwining (co M T) β / local_congruence_of_intertwining (co M T) β' ∈ exists_bounded_conjugate_fields K (D.θ T) := by
  obtain ⟨γ, e, j, j', n0, k⟩ := exists_field_endomorphism_of_stable_prime (D.gen T h) k
  rw [← mul_div_mul_right _ _ n0, (k _).1, (k _).2, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => ratio_mem_coordinate_field K (D.θ T) _ _
theorem filtered_section_field_comparison (D : dist_le_of_observable_family_close g r M 𝔲) (Z : FilteredRationalSection g r M 𝔲) {K E : Subfield ℂ} {T : WittCoordinateLift (g + r)} (h : T ∈ Z.Pol_101)
    (le : exists_bounded_conjugate_fields K (D.θ T) ≤ E) (m : ∀ i, local_congruence_of_intertwining (co M T) (Z.β i) / local_congruence_of_intertwining (co M T) (Z.β' i) ∈ E) (k₀ k : is_admissible_complex_matrix g r M) :
    IsAlgebraic E (co M T k / co M T k₀) := by
  obtain ⟨S, -, -, h3⟩ := homogeneous_family_sub Z
  obtain ⟨N, is_compatible_lie_extension, a, ha⟩ := exists_common_matrix_denominator fun j => cartier_operator_of_perfect_field (S j) k.1 - cartier_operator_of_perfect_field (S j) k₀.1
  have := le (intertwining_image_mem_conjugate_fields D K h.1
    (β := Finsupp.single k N + ∑ i, ((a i).toNat • Z.β' i + (-a i).toNat • Z.β i))
    (β' := Finsupp.single k₀ N + ∑ i, ((a i).toNat • Z.β i + (-a i).toNat • Z.β' i)) (auxiliary_family_congr.2 ⟨by
      simp only [map_add, map_sum, map_nsmul, Finsupp.degree_single, Z.deg], fun A hA => by
      have e : ∀ o, cartier_operator_of_perfect_field A o = ∑ j, (exists_homogeneous_auxiliary_family (Z.β j) A - exists_homogeneous_auxiliary_family (Z.β' j) A) * cartier_operator_of_perfect_field (S j) o := fun o => by
        have := congrFun (congrArg (index_evaluation r) (h3 A hA)) o
        simp only [map_sum, map_smul, Finset.sum_apply] at this
        exact this
      simp only [weight_eq_rational_weight, map_add, map_sum, map_nsmul, weight_single_3, nsmul_eq_mul] at e ⊢
      rw [e k.1, e k₀.1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((a j).toNat : ℚ) - (-a j).toNat = a j := by exact_mod_cast Int.toNat_sub_toNat_neg (a j)
      linear_combination (wt (cartier_operator_of_perfect_field A) (Z.β' j) - wt (cartier_operator_of_perfect_field A) (Z.β j)) * (this.trans (ha j))⟩))
  simp only [monomial_eval_add, local_character_sum, local_congruence_smul, monomial_single_eq_pow] at this
  rw [mul_div_mul_comm, ← div_pow, ← Finset.prod_div_distrib] at this
  refine .of_pow is_compatible_lie_extension (is_algebraic_of_mem_2 ?_)
  have n0 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => div_ne_zero
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).2) (pow_ne_zero (-a i).toNat (h.2 i).1))
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).1) (pow_ne_zero (-a i).toNat (h.2 i).2))
  rw [← mul_div_cancel_right₀ (_ ^ N) n0]
  refine div_mem this (prod_mem fun i _ => ?_)
  rw [mul_div_mul_comm, ← div_pow, ← div_pow, ← inv_div (compare_compatible_matrix_images _ _ _) (compare_compatible_matrix_images Z.β' _ _)]
  exact mul_mem (pow_mem (inv_mem (m i)) _) (pow_mem (m i) _)
theorem exists_filtered_section (auxiliary_polynomial_substitution_1 : ∀ S ∈ 𝔲, S.IsSymm) (c : analytic_index_space r → FiniteRelationWitnesses g M) : ∃ Z : FilteredRationalSection g r M 𝔲, ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.Pol_101 := by
  obtain ⟨ψ, hψ⟩ := (index_evaluation r ∘ₗ 𝔲.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun A h => Subtype.ext (symmetric_matrix_zero_of_invariant_zero (auxiliary_polynomial_substitution_1 _ A.2) h))
  let e := (Module.finBasis ℚ 𝔲).equivFun
  obtain ⟨N, is_compatible_lie_extension, a, ha⟩ := exists_common_matrix_denominator fun p : _ × analytic_index_space r => e (ψ (Pi.single p.2 1)) p.1
  refine ⟨⟨fun i => det_rename_update_eq_update_row c (fun o => (a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (-a (i, o)).toNat),
    fun i => det_rename_update_eq_update_row c (fun o => (-a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (a (i, o)).toNat),
    fun i => by simp only [exponent_eq_sum_single, map_add, map_sum, Finsupp.degree_single, add_comm], fun S m h => ?_⟩, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine congrArg Subtype.val ((e.map_eq_zero_iff (x := ⟨S, m⟩)).1 (funext fun i => ?_))
    have := (auxiliary_family_congr.1 (h i)).2 S (Submodule.mem_span_singleton_self S)
    rw [weight_eq_rational_weight, weight_eq_rational_weight, map_add, map_add, weight_single_3, weight_single_3, show cartier_operator_of_perfect_field S none = 0 by simp [cartier_operator_of_perfect_field, exi_110, dotProduct],
      mul_zero, mul_zero, add_zero, add_zero, weight_eq_sum_1, weight_eq_sum_1, degree_update_eq, degree_update_eq, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at this
    rw [← show ψ (cartier_operator_of_perfect_field S) = ⟨S, m⟩ from LinearMap.congr_fun hψ ⟨S, m⟩, pi_eq_sum_univ' (cartier_operator_of_perfect_field S), map_sum, map_sum,
      Finset.sum_apply]
    refine (mul_eq_zero.1 (Eq.trans ?_ this)).resolve_left (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : ((a (i, o)).toNat : ℚ) - (-a (i, o)).toNat = a (i, o) := by exact_mod_cast Int.toNat_sub_toNat_neg _
    rw [← sub_mul, this, ha, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · constructor <;> exact (monomial_eval_add _ _ _).trans_ne (mul_ne_zero
      (monomial_eval_eq_prod _ _ _ ▸ Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)) (monomial_single_eq_pow _ _ _ ▸ pow_ne_zero _ (h _)))
theorem analytic_theta_coefficient (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) (β : is_admissible_complex_matrix g r M →₀ ℕ) :
    AnalyticAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => local_congruence_of_intertwining (co M (Matrix.of x)) β) T := by
  simpa only [eval_monomial_eq_coeff_mul, one_mul] using analytic_at_mv_polynomial_eval_of_coords (f := fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x))
    (fun k => ((evr_100 g r).1 T h).2.2.1 _) (monomial β 1)

theorem analytic_regularity_of_matrix_identities (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) (combine_algebra_blocks : admissible_weight) : polynomial_atlas_analytic_regularity := by
  intro g r M c 𝒯 hg 𝔲 D
  refine ⟨?_, fun Z T hT => ?_⟩
  · choose Z int_109 using exists_filtered_section (g := g) (M := M) D.symm
    refine ⟨_, Set.finite_range Z, fun T hT => ?_⟩
    choose c hc using ((combine_algebra_blocks g r M c 𝒯 hg).off T hT).2
    exact ⟨_, ⟨c, rfl⟩, int_109 c T hT hc⟩
  obtain ⟨S, h1, h2⟩ := dual_coordinate_sum_smul Z
  have auxiliary_polynomial_substitution_1 := fun a => symmetric_of_mem_extended_subspace D.symm ((h1 _).2 ⟨a, rfl⟩)
  have key : ∀ x ∈ Z.Pol_101, ∀ a : _ → ℂ, x + idempotent_glue_mul g (∑ j, a j • S j) ∈ Z.Z ↔
      ∀ i, ex (a i) = local_congruence_of_intertwining (co M x) (Z.β' i) / local_congruence_of_intertwining (co M x) (Z.β i) := fun x h a =>
    (and_iff_right (idempotent_glue_coefficient l evr_100 h.1 (auxiliary_polynomial_substitution_1 a)).1).trans (funext_iff.trans (forall_congr' fun i => by
      change local_congruence_of_intertwining _ _ = local_congruence_of_intertwining _ _ ↔ _
      rw [local_congruence_twist_eq_phase_mul l evr_100 h.1 (auxiliary_polynomial_substitution_1 a), local_congruence_twist_eq_phase_mul l evr_100 h.1 (auxiliary_polynomial_substitution_1 a), h2, add_comm, determinant_product_equations_add, mul_assoc,
        mul_right_inj' (ex_pow_succ_ne_zero _)]
      exact (eq_div_iff (h.2 i).1).symm))
  rw [mem_product_bottom_iff l D.symm hT.1]
  refine ⟨?_, ?_, fun z => filtered_section_field_comparison D Z hT le_rfl fun i => ?_, ?_⟩
  · rintro _ ⟨A, m, rfl⟩
    have s := symmetric_of_mem_extended_subspace D.symm m
    exact ⟨(idempotent_glue_coefficient l evr_100 hT.1 s).1, fun i => ⟨(local_congruence_twist_eq_phase_mul l evr_100 hT.1 s _).trans_ne (mul_ne_zero (ex_pow_succ_ne_zero _) (hT.2 i).1),
      (local_congruence_twist_eq_phase_mul l evr_100 hT.1 s _).trans_ne (mul_ne_zero (ex_pow_succ_ne_zero _) (hT.2 i).2)⟩⟩
  · refine (Set.countable_range fun n : _ → ℤ => T + idempotent_glue_mul g (∑ j, (n j + log (local_congruence_of_intertwining (co M T) (Z.β' j) /
      local_congruence_of_intertwining (co M T) (Z.β j)) / (2 * Real.pi * I)) • S j)).mono ?_
    rintro _ ⟨⟨A, m, rfl⟩, z⟩
    obtain ⟨a, rfl⟩ := (h1 A).1 m
    choose n hn using fun i => exp_ad_and_neg_eq (((key T hT a).1 z i).trans (ex_log_div_two_pi_i (div_ne_zero (hT.2 i).2 (hT.2 i).1)).symm)
    exact ⟨n, by simp only [sub_eq_iff_eq_add.1 (hn _)]; rfl⟩
  · rw [show local_congruence_of_intertwining _ _ / local_congruence_of_intertwining _ _ = 1 from (div_eq_one_iff_eq (hT.2 i).2).2 (congrFun z.2 i)]
    exact one_mem _
  · let ρ := fun (x : Fin (g + r) → Fin (g + r) → ℂ) i =>
      local_congruence_of_intertwining (co M (Matrix.of x)) (Z.β' i) / local_congruence_of_intertwining (co M (Matrix.of x)) (Z.β i)
    have family_projection_1 : ∀ x ∈ Z.Pol_101, ∀ i, ρ x i ≠ 0 := fun x h i => div_ne_zero (h.2 i).2 (h.2 i).1
    refine ⟨fun x => ∑ j, (log (ρ x j / ρ T j) / (2 * Real.pi * I) + log (ρ T j) / (2 * Real.pi * I)) •
      Matrix.of.symm (S j), Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_smul (.add (.div_const (.clog
        (.div_const ((analytic_theta_coefficient evr_100 hT.1 _).div (analytic_theta_coefficient evr_100 hT.1 _) (hT.2 j).1))
        (show ρ T j / ρ T j ∈ _ by rw [div_self (family_projection_1 T hT j)]; exact one_mem_slitPlane))) analyticAt_const) analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun i =>
      ((analytic_theta_coefficient evr_100 hT.1 _).continuousAt.eventually_ne (hT.2 i).1).and
        ((analytic_theta_coefficient evr_100 hT.1 _).continuousAt.eventually_ne (hT.2 i).2))] with x h h'
    exact ⟨(h1 _).2 ⟨_, rfl⟩, (key x ⟨h, h'⟩ _).2 fun i => by
      rw [determinant_product_equations_add, ex_log_div_two_pi_i (div_ne_zero (family_projection_1 x ⟨h, h'⟩ i) (family_projection_1 T hT i)), ex_log_div_two_pi_i (family_projection_1 T hT i), div_mul_cancel₀ _ (family_projection_1 T hT i)]
      rfl⟩

end is_admissible_matrix.C
