module
public import P.DifferenceEqSumSelfPairings_M51528

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1

section Closed

variable {T : Closed_1} {Λ : T.Sub Unit} (h : TrivialPolynomialReduction T Λ) {Γ Γ' : Type} [Group Γ] [Group Γ'] (a : T.AdmissibleSubobjectAction Γ')
  (f : Γ →* Γ')

private theorem app_pow_le (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) : a.app g (Λ₀.pow ι) ≤ Λ₁.pow ι := by
  have key : ∀ i : ι, a.app g (Λ₀.pow ι) ≤ Λ₁.exi_108 (complexity_select_option ℤ fun _ : Unit => i) := by
    intro i
    have hle : Λ₀.pow ι ≤ Λ₀.exi_108 (complexity_select_option ℤ fun _ : Unit => i) := by
      rw [int_102.Sub.weighted_pow_eq_aeval]
      exact Finset.inf_le (Finset.mem_univ i)
    have e := a.subspace_correspondence_inf_matrix g (complexity_select_option ℤ fun _ : Unit => i) (Λ₀.pow ι) hP Λ₀ h₀
    rw [inf_eq_left.mpr hle, hg] at e
    rw [e]
    exact inf_le_right
  rw [int_102.Sub.weighted_pow_eq_aeval Λ₁]
  exact Finset.le_inf fun i _ => key i

private theorem action_maps_finite_powers (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) (hP' : Λ₁.pow ι ∈ T.C ι) :
    a.app g (Λ₀.pow ι) = Λ₁.pow ι := by
  apply le_antisymm (app_pow_le a g h₀ hg ι hP)
  have h₁ : Λ₁ ∈ T.C Unit := hg ▸ a.mem g Λ₀ h₀
  have hg' : a.app g⁻¹ Λ₁ = Λ₀ := by
    rw [← hg]
    exact a.inv_mul_vec_mul_vec_and_converse g h₀
  have hle := app_pow_le a g⁻¹ h₁ hg' ι hP'
  calc Λ₁.pow ι = a.app g (a.app g⁻¹ (Λ₁.pow ι)) := (a.action_inv_cancel g hP').symm
    _ ≤ a.app g (Λ₀.pow ι) := (a.valuation_le_iff_inv_mul_mem_comap g (a.mem g⁻¹ _ hP') hP).mpr hle

include h in
theorem stabilizer_preserves_power {g : Γ'} (hg : a.app g Λ = Λ) (ι : Type) [Fintype ι] : a.app g (Λ.pow ι) = Λ.pow ι := by
  have hΛ : Λ ∈ T.C Unit := T.matrix_card_le Unit h.1
  have hP : Λ.pow ι ∈ T.C ι := T.matrix_card_le ι (pow_mem_of_trivial_reduction h ι)
  exact action_maps_finite_powers a g hΛ hg ι hP hP

def change_point_action (hf : ∀ g, a.app (f g) Λ = Λ) : (T.prime_condition_change_point Λ h).AdmissibleSubobjectAction Γ where
  app g := a.app (f g)
  mem g := a.mem (f g)
  one := fun S hS => by rw [map_one]; exact a.one S hS
  mul := fun g g' _ _ S hS => by rw [map_mul]; exact a.mul _ _ S hS
  rel g := a.rel (f g)
  o := fun g ι _ => stabilizer_preserves_power h a (hf g) ι
  sup g := a.sup (f g)
  map g := a.map (f g)
  subspace_correspondence_inf_matrix g := a.subspace_correspondence_inf_matrix (f g)
  sum_index_submodule g := a.sum_index_submodule (f g)
  exists_uniform_valuation_bound_of_is_algebraic g := a.exists_uniform_valuation_bound_of_is_algebraic (f g)

private theorem trivial_polynomial_reduction_app (g : Γ') {Λ₀ : T.Sub Unit} (h₀ : TrivialPolynomialReduction T Λ₀) : TrivialPolynomialReduction T (a.app g Λ₀) := by
  obtain ⟨hL, φ, h₁, h₂⟩ := h₀
  have hC : Λ₀ ∈ T.C Unit := T.matrix_card_le Unit hL
  have ho : T.o.pow Unit = T.o := Ari_102.Closed_1.pow_unit_1 T.o
  have hφ : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow Unit) ∈ T.C Unit := T.iterate_mem_ratio_closure φ _ Ari_102.Closed_1.origin_mem_unit_cone_1
  have hφ' : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (T.o.pow Unit) ∈ T.C Unit := T.iterate_mem_ratio_closure (-φ) _ Ari_102.Closed_1.origin_mem_unit_cone_1
  refine ⟨a.mem_of_finite_left_step g hL, φ, ?_, ?_⟩
  · have e := (a.valuation_le_iff_inv_mul_mem_comap g hφ hC).mpr (by rw [ho]; exact h₁)
    rw [a.scaled_power_eq_sup, ho] at e
    exact e
  · have e := (a.valuation_le_iff_inv_mul_mem_comap g hC hφ').mpr (by rw [ho]; exact h₂)
    rw [a.scaled_power_eq_sup, ho] at e
    exact e

private theorem trivial_reduction_of_action (g : Γ') {Λ₀ : T.Sub Unit} (hC : Λ₀ ∈ T.C Unit) (h₀ : TrivialPolynomialReduction T (a.app g Λ₀)) :
    TrivialPolynomialReduction T Λ₀ := by
  have e := trivial_polynomial_reduction_app a g⁻¹ h₀
  rwa [a.inv_mul_vec_mul_vec_and_converse g hC] at e

end Closed

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {Γ : Type} [Group Γ] (a : B.T.AdmissibleSubobjectAction Γ)
  (scaled_different_family : Fin_101.AdmissibleSubobjectAction Γ M)

private theorem action_commutes_with_valuation_projection (g : Γ) (z : M.F) : (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g z).exists_maximal_ideal_of_valuation = scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g z.exists_maximal_ideal_of_valuation := by
  have hm : (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g z).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average := by
    unfold Mri_100.mul_volume_ball_le_lintegral_of_circle_average
    rw [show (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g z).exists_computable_theta_level = z.exists_computable_theta_level from Fin_101.map_preserves_theta_level (scaled_different_family.hom g) (scaled_different_family.eta_100 g Unit) z]
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [hm]
  apply Mri_100.filtration_ext_of_dense dense_univ
  intro c _
  simp [Mri_100.shift_step, Fin_101.AdmissibleSubobjectAction.step_eq_1]

private theorem ordered_action_preserves_reduced_points (h_loc_16210 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.disjoint_average_norm_dist_bounds S) = B.disjoint_average_norm_dist_bounds ((scaled_different_family.hom g).app κ S))
    (g : Γ) {n : B.T.toCommensurableSublatticeFamily.X} (hn : TrivialPolynomialReduction B.T n.pt.1) (hn' : TrivialPolynomialReduction B.T (a.ordered_iso_apply_mem g n).pt.1)
    (y : M.F) (hy : (Set.range y.step).Finite) :
    trdeg_of_independent_coordinate_polynomials hn' ((B.prime_condition_change_point (a.ordered_iso_apply_mem g n).pt.1 hn').exists_alg_closed_valuation_extension.filtration_point (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y)) =
      a.ordered_iso_apply_mem g (trdeg_of_independent_coordinate_polynomials hn ((B.prime_condition_change_point n.pt.1 hn).exists_alg_closed_valuation_extension.filtration_point y)) := by
  set v₁ := (B.prime_condition_change_point n.pt.1 hn).exists_alg_closed_valuation_extension with hv₁
  set v₂ := (B.prime_condition_change_point (a.ordered_iso_apply_mem g n).pt.1 hn').exists_alg_closed_valuation_extension with hv₂
  have hfy : (Set.range (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y).step).Finite := by
    have e : (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y).step = (scaled_different_family.hom g).app Unit ∘ y.step := funext fun c => scaled_different_family.step_eq_1 g y c
    rw [e, Set.range_comp]
    exact hy.image _
  have l₁ := v₁.finite_range_condition y hy
  have l₂ := v₂.finite_range_condition (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y) hfy
  have hmem : ∀ β : ℝ, B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (reduce_submodule hn (B.disjoint_average_norm_dist_bounds (y.step β))) ∈ B.T.C Unit := fun β =>
    B.T.iterate_mem_ratio_closure (-β) _ (v₁.pure (y.step β)).1
  have h_loc_4613 : ∀ β : ℝ, B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (reduce_submodule hn' (B.disjoint_average_norm_dist_bounds ((scaled_different_family.hom g).app Unit (y.step β)))) =
      a.app g (B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (reduce_submodule hn (B.disjoint_average_norm_dist_bounds (y.step β)))) := by
    intro β
    have hX := (B.prime_congruence_1 (y.step β)).1
    have hX' := (B.prime_congruence_1 ((scaled_different_family.hom g).app Unit (y.step β))).1
    set E := max (norm_sq_mul_pow_le_sum_of_squares hn) (norm_sq_mul_pow_le_sum_of_squares hn')
    rw [← pow_inf_eq_reduce hn hX (le_max_left _ _), ← pow_inf_eq_reduce hn' hX' (le_max_right _ _), ← h_loc_16210,
      Ari_102.Closed_1.pow_unit_1, Ari_102.Closed_1.pow_unit_1]
    have hXC : B.disjoint_average_norm_dist_bounds (y.step β) ∈ B.T.C Unit := hX.1
    have h_loc_9028 : B.T.exists_uniform_valuation_bound_of_is_algebraic (-E) (B.disjoint_average_norm_dist_bounds (y.step β)) ∈ B.T.C Unit := B.T.iterate_mem_ratio_closure (-E) _ hXC
    have twice_const_le : n.pt.1 ∈ B.T.C Unit := B.T.matrix_card_le Unit n.pt.2
    rw [a.exists_uniform_valuation_bound_of_is_algebraic g (-β) _ ((B.T.C Unit).inf_mem twice_const_le h_loc_9028), a.log_quadratic_bound g twice_const_le h_loc_9028, a.exists_uniform_valuation_bound_of_is_algebraic g (-E) _ hXC]
    rfl
  have hℓ₁ : (v₁.filtration_point y).pt.1 ∈ B.T.C Unit := B.T.matrix_card_le Unit (v₁.filtration_point y).pt.2
  have hℓ₂ : (v₂.filtration_point (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y)).pt.1 ∈ B.T.C Unit := B.T.matrix_card_le Unit (v₂.filtration_point (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y)).pt.2
  apply ProjectiveKobayashiChain.ext
  apply Subtype.ext
  change (trdeg_of_independent_coordinate_polynomials hn' (v₂.filtration_point (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y))).pt.1 = a.app g (trdeg_of_independent_coordinate_polynomials hn (v₁.filtration_point y)).pt.1
  have e₁ : (trdeg_of_independent_coordinate_polynomials hn' (v₂.filtration_point (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y))).pt.1 = (v₂.filtration_point (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y)).pt.1 := change_point_fst hn' _
  have e₂ : (trdeg_of_independent_coordinate_polynomials hn (v₁.filtration_point y)).pt.1 = (v₁.filtration_point y).pt.1 := change_point_fst hn _
  rw [e₁, e₂]
  apply le_antisymm
  · apply l₂.2
    rintro _ ⟨β, rfl⟩
    change B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (reduce_submodule hn' (B.disjoint_average_norm_dist_bounds ((scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y).step β))) ≤ _
    rw [Fin_101.AdmissibleSubobjectAction.step_eq_1, h_loc_4613 β]
    exact (a.valuation_le_iff_inv_mul_mem_comap g (hmem β) hℓ₁).mpr (l₁.1 ⟨β, rfl⟩)
  · have height_linear_forms_le : (v₁.filtration_point y).pt.1 ≤ a.app g⁻¹ (v₂.filtration_point (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y)).pt.1 := by
      apply l₁.2
      rintro _ ⟨β, rfl⟩
      change B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (reduce_submodule hn (B.disjoint_average_norm_dist_bounds (y.step β))) ≤ _
      rw [← a.inv_mul_vec_mul_vec_and_converse g (hmem β)]
      apply (a.valuation_le_iff_inv_mul_mem_comap g⁻¹ (a.mem g _ (hmem β)) hℓ₂).mpr
      rw [← h_loc_4613 β]
      have hβ := l₂.1 ⟨β, rfl⟩
      change B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (reduce_submodule hn' (B.disjoint_average_norm_dist_bounds ((scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y).step β))) ≤ _ at hβ
      rwa [Fin_101.AdmissibleSubobjectAction.step_eq_1] at hβ
    have e := (a.valuation_le_iff_inv_mul_mem_comap g hℓ₁ (a.mem g⁻¹ _ hℓ₂)).mpr height_linear_forms_le
    rwa [a.action_inv_cancel g hℓ₂] at e

theorem self_pairings_equivariant (h_loc_16210 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.disjoint_average_norm_dist_bounds S) = B.disjoint_average_norm_dist_bounds ((scaled_different_family.hom g).app κ S))
    (g : Γ) (n : B.T.toCommensurableSublatticeFamily.X) (z : M.F) : a.ordered_iso_apply_mem g (difference_eq_sum_self_pairings B n z) = difference_eq_sum_self_pairings B (a.ordered_iso_apply_mem g n) (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g z) := by
  by_cases hn : TrivialPolynomialReduction B.T n.pt.1
  · have hn' : TrivialPolynomialReduction B.T (a.ordered_iso_apply_mem g n).pt.1 := trivial_polynomial_reduction_app a g hn
    rw [valuation_image_identity hn, valuation_image_identity hn']
    have h_loc_2669 : Isometry (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g) := Fin_101.isometry_cone_map (scaled_different_family.hom g) (scaled_different_family.eta_100 g Unit)
    have szp_100 : (fun y => trdeg_of_independent_coordinate_polynomials hn' ((B.prime_condition_change_point (a.ordered_iso_apply_mem g n).pt.1 hn').exists_alg_closed_valuation_extension.filtration_point (scaled_different_family.adjoint_sub_eq_smul_imaginary_unit g y))) =
        fun y => a.ordered_iso_apply_mem g (trdeg_of_independent_coordinate_polynomials hn ((B.prime_condition_change_point n.pt.1 hn).exists_alg_closed_valuation_extension.filtration_point y)) :=
      Continuous.ext_on Mri_100.dense_finite_range_filtrations
        ((trdeg_of_independent_coordinate_polynomials hn').continuous.comp ((B.prime_condition_change_point (a.ordered_iso_apply_mem g n).pt.1 hn').exists_alg_closed_valuation_extension.continuous_val_1.comp h_loc_2669.continuous))
        ((a.isometry_action g).continuous.comp ((trdeg_of_independent_coordinate_polynomials hn).continuous.comp (B.prime_condition_change_point n.pt.1 hn).exists_alg_closed_valuation_extension.continuous_val_1))
        (fun y hy => ordered_action_preserves_reduced_points B a scaled_different_family h_loc_16210 g hn hn' y hy)
    unfold Place_1.exists_fixed_tripotent_of_idempotent
    rw [action_commutes_with_valuation_projection scaled_different_family g z]
    exact (congrFun szp_100 z.exists_maximal_ideal_of_valuation).symm
  · have hn' : ¬ TrivialPolynomialReduction B.T (a.ordered_iso_apply_mem g n).pt.1 := fun h' =>
      hn (trivial_reduction_of_action a g (B.T.matrix_card_le Unit n.pt.2) h')
    unfold difference_eq_sum_self_pairings
    rw [dif_neg hn, dif_neg hn']

end Block

end ExtendedRiemannHypothesis_1.Sub_100
