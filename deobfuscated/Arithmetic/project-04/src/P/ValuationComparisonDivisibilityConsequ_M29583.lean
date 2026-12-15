import P.ScaleDominates_M61470
import P.EventuallyNormSubFderivLeSecondVariabl_M05774
set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.IntermediateValuations_1.C
open IntermediateField Set
open UniformBounds_1 (OrthogonalTripotentDecomposition EtaleSolution ConvexEquivariantParametrization DualDerivationBasis siegel_uniformization_1 ht one_le_height log_height_le_of_comparison dot_one_pos_of_nonneg)
open UniformPoints_1.C (valuation_filtration_piece coordinate_expansion_condition derivation_residue_set combine_algebra_blocks)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open Fintype (card)
open scoped Classical

theorem valuation_comparison_divisibility_consequence (complexity_select_option : UniformPoints_1.C.scale_valuation_restriction_condition) (exists_reduced_coordinate_family : UniformPoints_1.C.coefficient_compatibility_and_derivation_order) (ext : UniformPoints_1.C.intermediate_field_matrix_condition_4) (uniform_points_of_dehomogenization_2 : UniformPoints_1.C.algebraic_dependence_condition_2) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) : UniformPoints_1.C.intermediate_field_valuation_bound := by
  intro d B hp k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family _ Θ b w wei_121 projective_realization_bound cs h_ne_zero_998 kl tb
  obtain ⟨μ, mu_ne_zero, μ1, μ2, h_loc_14053⟩ : ∃ μ : ValuationSubring K → ℕ, (∀ O, (∀ o, b o ∈ O) → 0 < μ O ∧ μ O ≤ w) ∧ (∀ O, ¬ (∀ o, b o ∈ O) → μ O = 0) ∧
      (∀ O, (∀ o, b o ∈ O) → EtaleSolution D O 1 Θ 1 → μ O = 1) ∧ ∀ O, (∀ o, b o ∈ O) → ¬ EtaleSolution D O 1 Θ 1 → μ O = w :=
    ⟨fun O => if ∀ o, b o ∈ O then if EtaleSolution D O 1 Θ 1 then 1 else w else 0, fun O q => by simp only [if_pos q]; split_ifs <;> omega, fun O q => if_neg q,
      fun O q q' => (if_pos q).trans (if_pos q'), fun O q q' => (if_pos q).trans (if_neg q')⟩
  have group_action_of_lie_data : coordinate_expansion_condition k μ := ⟨insert Θ (Finset.univ.image b ∪ Finset.univ.image z), fun O _ h => μ2 O (fun o => h _ (by simp)) ⟨z, fun i => h _ (by simp), by
    rw [is_term_section_matrix exists_valuation_comparison_family, map_one, one_pow, one_mul]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))⟩⟩
  have gb : ∀ o, b o * Θ ^ w ∈ valuation_filtration_piece D μ w := fun o => (((uniform_points_of_polynomial_bounds k K fg σ z D exists_valuation_comparison_family).1 μ w).1 _).2 fun O bounded_complexity_of_uniform_implication π un => by
    by_cases q : ∀ o, b o ∈ O
    · by_cases q' : EtaleSolution D O 1 Θ 1
      · have := (q'.pow w).smul (g' := b o) (γ' := 1) (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (q o))
        rw [mul_one] at this
        exact map_tripotent_decomposition un (r := 0) (by rwa [pow_zero, mul_one]) (Nat.zero_le _)
      · rw [h_loc_14053 O q q']
        exact kl o O bounded_complexity_of_uniform_implication π un
    · rw [μ1 O q, ceilDiv_zero]
      exact map_tripotent_decomposition un (kl o O bounded_complexity_of_uniform_implication π un) (Nat.sub_le _ _)
  obtain ⟨i₀⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have exi_122 : b none ≠ 0 := (div_ne_zero_iff.1 (tb.1.ne_zero i₀)).2
  choose T T1 adjoint_translation_formula using exists_surjective_residue_map σ dvd_of_frequently_pow_dvd fg
  obtain ⟨O, u, i, A, m, t₀, m0, h_loc_9040, nb, root_coroot_compatibility_3, hμ, h_arg_985, filtered_prime_power_condition⟩ := complexity_select_option k K fg σ z D exists_valuation_comparison_family (Option σ) b μ w w (card σ + 1) T group_action_of_lie_data (fun O => by
      by_cases q : ∀ o, b o ∈ O
      · rw [if_pos q]; exact mu_ne_zero O q
      · rw [if_neg q]; exact μ1 O q) ⟨wei_121, _, b none * Θ ^ w, tb, mul_ne_zero exi_122 (pow_ne_zero _ h_ne_zero_998), by
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [mul_one]; exact gb none
      · rw [mul_right_comm, mul_div_cancel₀ _ exi_122]; exact gb (some i)⟩ (by_contra fun q => tb.1.transcendental i₀ (mem_algebraicClosure_iff.1 (div_mem
        (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨some i₀, x⟩)) (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨none, x⟩))))) T1
  have ⟨exists_monic_division_degree_bound, un, ⟨eval_det_mul_det_mem, E, even_coordinate_form, _⟩, analytic_polynomial_data_condition_1, _⟩ := nb
  obtain ⟨complex_block_matrix, ch⟩ := homogeneous_relations_change_basis exists_homogeneous_of_bounded_polynomial exists_valuation_comparison_family even_coordinate_form
  obtain ⟨bounded_complexity_of_uniform_implication, quotient_valuation_subring, -, -, -, q⟩ := dvd_of_frequently_pow_dvd k K fg σ O u i exists_monic_division_degree_bound
  obtain ⟨S, _, _, φ, sj, lo, algebraic_relation_of_cofinite_specializations, top⟩ := adjoint_translation_formula O u i exists_monic_division_degree_bound
  obtain ⟨complexity_functional_splitting, residue_parameter_endomorphism⟩ := q S φ (fun j => φ ⟨u j, quotient_valuation_subring j⟩) sj lo algebraic_relation_of_cofinite_specializations fun j => ⟨quotient_valuation_subring j, rfl⟩
  obtain ⟨Δ, h_finite_45, -⟩ := (exists_homogeneous_of_bounded_polynomial k S complexity_functional_splitting _ _ residue_parameter_endomorphism).1
  obtain ⟨t, gt, v1⟩ : ∃ t, ConvexEquivariantParametrization E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ (card σ + 1)) t ∧ O.valuation (u i ^ m * t) = 1 :=
    ⟨t₀ / eval_complexity_bound D u ^ m, fun U d π p => by rw [div_mul_eq_mul_div]; exact (ch U _ _ _).1 (h_arg_985 U d π p), by
      rw [← mul_div_assoc, mul_comm, map_div₀, filtered_prime_power_condition, map_pow, div_self (pow_pos (valuation_pos_of_ne_zero complex_block_matrix) m).ne']⟩
  have ist_101 : ∀ U, (ht (Subtype.val : A → K) U)⁻¹ ≤ 1 := fun U => inv_le_one_of_one_le₀ (one_le_height _ U)
  have ga : ∀ o : Option A, ConvexEquivariantParametrization E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    rw [mul_assoc]
    refine (gt U d π p).smul ((mul_le_mul' (show _ ≤ ht (Subtype.val : A → K) U from ?_) (pow_le_pow_right_of_le_one' (ist_101 U) (show 2 ≤ card σ + 1 by omega))).trans_eq ?_)
    · cases o with
      | none => exact (map_one U.valuation).trans_le (one_le_height _ U)
      | some a => exact log_height_le_of_comparison (Subtype.val : A → K) U a
    · rw [pow_two, mul_inv_cancel_left₀ (dot_one_pos_of_nonneg _ U).ne']
  choose r1 r2 add_le_mul_add_div using fun o => exists_reduced_coordinate_family k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo algebraic_relation_of_cofinite_specializations even_coordinate_form exists_monic_division_degree_bound un (fun j => ⟨quotient_valuation_subring j, rfl⟩) h_finite_45 A μ _ m m0 nb group_action_of_lie_data hμ (ga o)
  obtain ⟨ν, h_loc_2383, denominator_ne_zero_and_spec, h_loc_23940⟩ : ∃ ν : ValuationSubring K → ℕ, ν O = 0 ∧ (∀ U, μ U = 1 → ν U = 1) ∧ ∀ U ≠ O, μ U ≠ 1 → ν U = m + 1 :=
    ⟨fun U => if μ U = 1 then 1 else if U = O then 0 else m + 1, (if_neg (by omega)).trans (if_pos rfl), fun U q => if_pos q, fun U q q' => (if_neg q').trans (if_neg q)⟩
  have h_lt_694 : ∀ U ≠ O, 0 < ν U := fun U q => (em (μ U = 1)).elim (fun x => (denominator_ne_zero_and_spec U x).ge) fun x => (h_loc_23940 U q x).symm ▸ m.succ_pos
  have rr := fun m g => (((uniform_points_of_polynomial_bounds k K fg σ u E even_coordinate_form).1 ν m).1 g)
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := ceil_div_identities m0
  obtain ⟨integer_ring_criterion_of_saturation, -, curve_point_bound_of_auxiliary_bounds, -⟩ := ceil_div_identities m.succ_pos
  have adjoin_image_eq_top_of_base_change : ∀ o : Option A, ConvexEquivariantParametrization E ν m (fun _ => 1) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    have := (ga o U d π p).mono (ist_101 U)
    by_cases x : μ U = 1
    · rwa [denominator_ne_zero_and_spec U x, ← x]
    · rcases eq_or_ne U O with rfl | y
      · rwa [h_loc_2383, ← h_loc_9040]
      · rw [h_loc_23940 U y x, c2, ← curve_point_vanishing_of_fiber_hypotheses]
        exact (r1 o U y d).1 π p
  have g1 : ConvexEquivariantParametrization E ν (m + 1) (fun _ => 1) (t * (u i)⁻¹) := fun U d π p => by
    rcases eq_or_ne U O with rfl | y
    · refine ⟨u, quotient_valuation_subring, ?_⟩
      rw [h_loc_2383, ceilDiv_zero, Nat.sub_zero, is_term_section_matrix even_coordinate_form, map_one, one_pow, mul_one, map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (un.2.2 π p.2.1) _)).trans_eq (Eq.trans ?_ v1)
      rw [← map_pow, ← map_mul, pow_succ', mul_assoc, inv_mul_cancel_left₀ un.1, mul_comm]
    have l : m - m ⌈/⌉ μ U ≤ m + 1 - (m + 1) ⌈/⌉ ν U ∧ m - m ⌈/⌉ ν U ≤ m + 1 - (m + 1) ⌈/⌉ ν U := by
      by_cases x : μ U = 1
      · rw [denominator_ne_zero_and_spec U x, x, c1, Nat.sub_self]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · rw [h_loc_23940 U y x, curve_point_bound_of_auxiliary_bounds]
        exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    by_cases x : ∀ a ∈ A, a ∈ U
    · have := (adjoin_image_eq_top_of_base_change none U d π p).mul ((r1 none U y d).2 x)
      rw [mul_one, mul_right_comm, Option.elim_none, one_mul] at this
      exact map_tripotent_decomposition p this l.2
    · exact map_tripotent_decomposition p (valuation_bound_of_not_integral exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd even_coordinate_form eval_det_mul_det_mem i d p x (gt U d π p)) l.1
  obtain ⟨β, eβ⟩ : ∃ β : Option A → S, ∀ o, β o = φ ⟨_, r2 o⟩ := ⟨_, fun _ => rfl⟩
  have h_ne_zero_720 : β none ≠ 0 := (eβ none).trans_ne ((map_ne_zero_iff_valuation_eq_one lo _).2 ((congrArg (fun x => O.valuation (u i ^ m * x)) (one_mul t)).trans v1))
  have h_le_6287 : ∀ o, β o ∈ derivation_residue_set φ (u i) E ν m := fun o => ⟨_, ⟨_, (rr _ _).2 (adjoin_image_eq_top_of_base_change o), rfl⟩, (eβ o).symm⟩
  have h_le_977 : β none ∈ derivation_residue_set φ (u i) E ν (m + 1) := ⟨_, ⟨_, (rr _ _).2 g1, by
    have := un.1
    change u i ^ (m + 1) * (t * (u i)⁻¹) = u i ^ m * (1 * t)
    field_simp
    ring⟩, (eβ none).symm⟩
  have h_le_4920 : ∀ o, UniformBounds_1.derivation_order_condition Δ m (β o) := fun o => (eβ o).symm ▸ add_le_mul_add_div o
  have gen : ∀ X : Set S, range β ⊆ X → adjoin k {a | ∃ g ∈ X, ∃ g' ∈ X, a = g / g'} = ⊤ := fun X h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, h ⟨some ⟨a, root_coroot_compatibility_3 ha⟩, rfl⟩, _, h ⟨none, rfl⟩, eq_div_of_mul_eq h_ne_zero_720 ?_⟩
    rw [eβ, eβ, ← map_mul]
    exact congrArg φ (Subtype.ext (show a.1 * (u i ^ m * (1 * t)) = u i ^ m * (a.1 * t) by ring)))))
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := uniform_points_of_polynomial_bounds k S complexity_functional_splitting _ _ Δ h_finite_45
  obtain ⟨f1, f2⟩ := mul_106 _ β m m0
  obtain ⟨n, power_bounds_of_rank_le, n0, y, g, ty, symmetric_shear_conjugation, hg⟩ := hp k S complexity_functional_splitting _ _ Δ h_finite_45 (combine_algebra_blocks Δ m β) m projective_realization_bound False.elim (card_ne_of_card_eq_succ cs i) (fun U => Nat.one_pos.trans_le (le_max_left 1 _)) f1
    ((shifted_commutator_sandwich_eq_zero _ m).2.2.2 m0 ((Submodule.ne_bot_iff _).2 ⟨_, f2 h_le_4920 none, h_ne_zero_720⟩)
      ⟨fun a => isAlgebraic_algebraMap (⟨a, (gen (valuation_filtration_piece Δ (combine_algebra_blocks Δ m β) m) (range_subset_iff.2 (f2 h_le_4920))).ge mem_top⟩ : adjoin k _)⟩)
  obtain ⟨c, c0, a, hc⟩ := ext k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo algebraic_relation_of_cofinite_specializations even_coordinate_form exists_monic_division_degree_bound un (fun j => ⟨quotient_valuation_subring j, rfl⟩) h_finite_45 ν _ _ β (fun o : Option {j // j ≠ i} => g * o.elim 1 y) m m0 n n0 projective_realization_bound h_loc_2383
    (fun e => h_ne_zero_720 (congrFun e none)) (fun o => ⟨h_le_6287 o, h_le_4920 o⟩) (gen _ subset_rfl) ⟨_, h_ne_zero_720, h_le_977⟩ fun o => hg _ (by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨j, rfl⟩)
  obtain ⟨h, h0, hh⟩ := uniform_points_of_dehomogenization_2 k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo algebraic_relation_of_cofinite_specializations even_coordinate_form exists_monic_division_degree_bound un (fun j => ⟨quotient_valuation_subring j, rfl⟩) h_finite_45 ν y g c a m n n0 projective_realization_bound h_loc_2383 h_lt_694 ty symmetric_shear_conjugation c0
    (fun j l => ⟨_, h_ne_zero_720, (Nat.le_one_iff_eq_zero_or_eq_one.1 l).elim (fun e => e ▸ h_le_6287 none) fun e => e ▸ h_le_977⟩) fun J p q => hc J _ (automorphism_pow_properties g y J p q)
  rw [card_ne_of_card_eq_succ cs i] at hh
  obtain ⟨N, lie_adjoint_matrix⟩ : ∃ N, (d + 3) * n + 1 = N := ⟨_, rfl⟩
  rw [lie_adjoint_matrix] at hh
  have is_compatible_lie_extension : 0 < N := lie_adjoint_matrix ▸ Nat.succ_pos _
  have : ∀ j, ∃ (G : K) (x : O), ConvexEquivariantParametrization E ν N (fun _ => 1) G ∧ u i ^ N * G = x ∧ φ x = h * if q : j = i then 1 else y ⟨j, q⟩ := fun j => by
    obtain ⟨x, ⟨G, a1, a2⟩, a3⟩ := hh (if q : j = i then 1 else y ⟨j, q⟩) (by
      split_ifs with q
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    exact ⟨G, x, (rr _ _).1 a1, a2, a3⟩
  choose G x extend_with_witnesses G2 assemble_complex_blocks using this
  have x1 : φ (x i) = h := by rw [assemble_complex_blocks, dif_pos rfl, mul_one]
  have deformed_anticommutator := (map_ne_zero_iff_valuation_eq_one lo _).1 (x1.trans_ne h0)
  have exists_theta_ne_zero : (u i * (Θ / eval_complexity_bound D u)) ^ N ≠ 0 := pow_ne_zero _ (mul_ne_zero un.1 (div_ne_zero h_ne_zero_998 complex_block_matrix))
  have fa : ∀ j U, DualDerivationBasis k U → ∀ π, siegel_uniformization_1 U π → EtaleSolution D U N (x j / (u i * (Θ / eval_complexity_bound D u)) ^ N * Θ ^ N * π ^ (N - N ⌈/⌉ ν U)) 1 := fun j U d π p => (ch U _ _ _).2 (by
    convert extend_with_witnesses j U d π p using 1
    have := un.1
    rw [← G2, mul_pow, div_pow]
    field_simp)
  refine ⟨N, is_compatible_lie_extension, by rw [← lie_adjoint_matrix]; nlinarith, fun j => x j / (u i * (Θ / eval_complexity_bound D u)) ^ N, valuation_transcendence_specialization exists_valuation_comparison_family.tb lo algebraic_relation_of_cofinite_specializations (i := i) ?_ ty.1 fun j => ?_, fun U d j l => ⟨fun π p => ?_, fun q => ?_⟩⟩
  · obtain ⟨o, q⟩ := not_forall.1 fun q => (mu_ne_zero O q).1.ne' h_loc_9040
    have := ((finite_bound_of_analytic_condition k K fg σ u E even_coordinate_form O bounded_complexity_of_uniform_implication).2.1 u i _ _ _ exists_monic_division_degree_bound un).1 ((ch O _ _ _).1 (derivation_frame_base_change un ((ceil_div_identities wei_121).2.2.2 w wei_121) (kl o O bounded_complexity_of_uniform_implication _ un) (not_le.1 ((O.valuation_le_one_iff _).not.2 q)).le))
    rw [is_term_section_matrix even_coordinate_form, map_one, pow_one, pow_one, mul_one] at this
    rw [map_div₀, deformed_anticommutator, one_lt_div₀ (valuation_pos_of_ne_zero exists_theta_ne_zero), map_pow, map_mul]
    exact pow_lt_one₀ zero_le ((mul_le_of_le_one_right' this).trans_lt un.2.1) is_compatible_lie_extension.ne'
  · have n1 : (x i : K) ≠ 0 := fun e => by simp [e] at deformed_anticommutator
    have e : x j / (u i * (Θ / eval_complexity_bound D u)) ^ N / (x i / (u i * (Θ / eval_complexity_bound D u)) ^ N) = x j / x i := div_div_div_cancel_right₀ exists_theta_ne_zero _ _
    have q : (x j / x i : K) ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_div₀, deformed_anticommutator, div_one]; exact O.valuation_le_one _)
    refine ⟨e.symm ▸ q, mul_left_cancel₀ h0 ?_⟩
    have := assemble_complex_blocks j
    rw [dif_neg j.2] at this
    rw [← this, ← x1, ← map_mul]
    exact congrArg φ (Subtype.ext ((congrArg (x i * · : K → K) e).trans (mul_div_cancel₀ _ n1)))
  · exact map_tripotent_decomposition p (fa j U d π p) (by rw [Pi.zero_apply, ceilDiv_zero]; exact Nat.sub_le _ _)
  · obtain ⟨π, p⟩ := eventually_norm_sub_fderiv_le_second_variable d.1
    have := fa j U d π p
    rwa [denominator_ne_zero_and_spec U (μ2 U q (derivation_frame_base_change p ((ceil_div_identities is_compatible_lie_extension).2.2.2 _ (h_lt_694 U fun e => (mu_ne_zero U q).1.ne' (e ▸ h_loc_9040))) this l)), (ceil_div_identities is_compatible_lie_extension).1, Nat.sub_self, pow_zero, mul_one] at this
end UniformPoints_1.IntermediateValuations_1.C
