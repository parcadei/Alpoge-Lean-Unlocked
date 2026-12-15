module

public import P.WeightedSupportSingle_M82057
public import P.ExistsBoundedAnnihilatorOfAeval_M62710
import P.AdjointRelationOfTraceSqEq_M12741

@[expose] public section

open Filter
noncomputable section
namespace Ari_102.Pri_101.ResidueCoordinateRatios
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : WeightedIrreducibilityBounds p m} {s q : ZMod (p ^ (m + 1))}

theorem torus_unit_fixes {n : Sig_100 Ω} {y : Ω.F} (h : n.weighted_witt_matrix_condition y) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    unit_action_hom (n.tor p D t) • y = y :=
  uni_112 fun a => Sig_100.sta_104 (h a) _
theorem inverse_torus_action_fixed {n : Sig_100 Ω} {y : Ω.F} (h : n.weighted_witt_matrix_condition y) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    unit_action_hom (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv]
  exact torus_unit_fixes h D t⁻¹
theorem action_inverse_torus_translate (g : fib_100 p m) (n : Sig_100 Ω) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) (y : Ω.F) :
    X.a g • unit_action_hom (n.tor p D t)⁻¹ • y = unit_action_hom ((X.translate_level_set g n).tor p D t)⁻¹ • X.a g • y := by
  simp only [← map_inv, ← mul_smul, X.torsion_action_translate]
theorem action_inverse_torus_box {g : fib_100 p m} (h : fiber_exponent_relation g k k) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) (y : Ω.F) :
    X.a g • unit_action_hom ((X.sq_box_card_le_pow k).tor p D t)⁻¹ • y = unit_action_hom ((X.sq_box_card_le_pow k).tor p D t)⁻¹ • X.a g • y := by
  rw [action_inverse_torus_translate, X.translate_level_set_eq h]
theorem fiber_exponent_relation_mul {g g' : fib_100 p m} (h : fiber_exponent_relation g k k) (h' : fiber_exponent_relation g' k k) : fiber_exponent_relation (g * g') k k :=
  fun w => by rw [paired_matrix_action_mul, h' w, h w]
abbrev exists_rescaled_parameter_bounds (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem fibre_index_rescaling (h : CoprimeSumHypotheses a b c d) : fiber_exponent_relation (residue_fiber_index q a b c d) (exists_rescaled_parameter_bounds a c) (exists_rescaled_parameter_bounds a c) :=
  fiber_exponent_relation_mul (update_preserves_fiber_exponents (by simp [Finsupp.single_apply, h.ac, h.ac.symm]) q)
    (update_preserves_fiber_exponents (by simp [Finsupp.single_apply, h.norm_bound_operator_action, h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm, h.ad, h.cd]) q)
private theorem coprime_index_pair_commute (h : CoprimeSumHypotheses a b c d) :
    (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d) : fib_100 p m) = update_index_pair c (lie_preservation_equations d) * update_index_pair a (lie_preservation_equations b) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [group_mul_apply, transvection_apply_1, Finsupp.erase_single_ne h.norm_bound_operator_action, Finsupp.erase_single_ne h.cd,
    Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, h.ad.symm, h.eval_eq_zero_of_aeval_eq_zero_of_indep, if_false, smul_eq_mul, mul_zero,
    add_zero]
  abel

theorem normalized_ratio_weighted_support (h : a ≠ b) (hs : IsUnit s) : X.weighted_support_condition (Finsupp.single a 1) (normalized_coordinate_ratio i a b s) := by
  obtain ⟨c, d, f⟩ := exists_coprime_sum_witnesses h
  have fg := normalized_coordinate_ratio_fg 0 c d s
  have h1 := ((((EquivariantPrimeFamily.weighted_support_condition.weighted_support_of_integer_weight (X := X) (.inl fg) (single_satisfies_weight_bound (coordinate_ratio_le_hyp f.ac f.ad))).add
    (X.weighted_support_single f.cd hs)).map (fibre_index_rescaling (q := p ^ i) f) (.inl fg)).proj (fg.map _) c).proj
      ((fg.map _).map _) d
  erw [map_normalized_coordinate_ratio f] at h1
  rwa [exists_rescaled_parameter_bounds, Finsupp.erase_add, Finsupp.erase_add, Finsupp.erase_single_ne f.ac.symm,
    Finsupp.erase_single, Finsupp.erase_zero, add_zero, Finsupp.erase_single_ne f.ad.symm] at h1
def aeval_sum_eq_zero_iff (a c : ℕ) (N : WeightedIrreducibilityBounds p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : Ω.F :=
  unit_action_hom ((X.sq_box_card_le_pow (exists_rescaled_parameter_bounds a c)).tor p D t)⁻¹ • X.ζ N

theorem restrict_transformed_coordinates_comp (h : CoprimeSumHypotheses a b c d) (hs : IsUnit s) (t : ι → (padic_matrix_set_transform p)ˣ) :
    con_103 p (fun D x => aeval_sum_eq_zero_iff X a c (normalized_coordinate_ratio i a b s) D (t x)) fun D x => X.restrict_transformed_coordinates i a b s D (t x) := by
  have e := single_satisfies_weight_bound (coordinate_ratio_le_hyp (i := i) (s := s) h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm)
  refine (con_103.ideal_morphism_transport fun D x => ?_).trans ((EquivariantPrimeFamily.torsion_unit_action_mul ((normalized_ratio_weighted_support X h.norm_bound_operator_action hs).pro_100 ι)
    ((EquivariantPrimeFamily.weighted_support_condition.weighted_support_of_integer_weight (.inl (normalized_coordinate_ratio_fg i a b s)) e).pro_100 ι) fun x => (t x)⁻¹).trans
      (con_103.ideal_morphism_transport fun D x => ?_))
  · simp only [aeval_sum_eq_zero_iff, map_inv]
  · rw [map_mul, mul_smul, torus_unit_fixes (X.weighted_matrix_condition_of_integer_weight (.inl (normalized_coordinate_ratio_fg i a b s)) e)]
    simp only [EquivariantPrimeFamily.restrict_transformed_coordinates, EquivariantPrimeFamily.padic_value_prime_zpow, map_inv]
theorem restricted_coordinate_action (h : CoprimeSumHypotheses a b c d) (t : (padic_matrix_set_transform p)ˣ) :
    X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d)) • X.restrict_transformed_coordinates i a b s D t =
      X.a (update_index_pair a (lie_preservation_equations b)) • X.restrict_transformed_coordinates i a b s D t := by
  have g := update_preserves_fiber_exponents (a := c) (b := d) (k := Finsupp.single a 1)
    (by simp [Finsupp.single_apply, h.ac, h.ad]) (1 : ZMod (p ^ (m + 1)))
  rw [one_smul] at g
  rw [map_mul, mul_smul, EquivariantPrimeFamily.restrict_transformed_coordinates, EquivariantPrimeFamily.padic_value_prime_zpow, action_inverse_torus_box X g, X.smul_zeta_eq _ (.inl (normalized_coordinate_ratio_fg _ _ _ _)),
    updated_index_fixed_of_le _ (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm)]
abbrev WeightedSequenceRelations (p : ℕ) [Fact p.Prime] : Type := {q : (padic_matrix_set_transform p)ˣ × (padic_matrix_set_transform p)ˣ // (q.1 : padic_matrix_set_transform p) + q.2 = 1}

theorem congruent_up_to_unit_of_coprime (h : CoprimeSumHypotheses a b c d) : con_103 p (ι := WeightedSequenceRelations p)
    (fun D x => X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d)) •
      aeval_sum_eq_zero_iff X a c (aeval_preserves_congruence (residue_fiber_index q a b c d) (normalized_coordinate_ratio 0 c d (-1))) D x.1.1)
    fun D x => aeval_sum_eq_zero_iff X a c (aeval_preserves_congruence (residue_fiber_index q a b c d) (normalized_coordinate_ratio 0 c d 1)) D x.1.2 := by
  have scaled_matrix_product_expansion : ∀ N D t, aeval_sum_eq_zero_iff X c a N D t = aeval_sum_eq_zero_iff X a c N D t := fun _ _ _ => by
    simp only [aeval_sum_eq_zero_iff, exists_rescaled_parameter_bounds, add_comm]
  have e := fun (s : ZMod (p ^ (m + 1))) (hs : IsUnit s) (t : WeightedSequenceRelations p → (padic_matrix_set_transform p)ˣ) =>
    (con_103.ideal_morphism_transport fun D x => scaled_matrix_product_expansion _ _ _).symm.trans (restrict_transformed_coordinates_comp X (i := 0) h.symm hs t)
  have r := ((e _ isUnit_one.neg fun x => x.1.1).smul fun _ _ =>
      X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d))).trans ((con_103.ideal_morphism_transport fun D x => by
        rw [coprime_index_pair_commute h]; exact restricted_coordinate_action X h.symm _).trans
          ((X.distinct_initial_coordinates h.cd).trans (e _ isUnit_one fun x => x.1.2).symm))
  refine (con_103.ideal_morphism_transport fun D x => ?_).trans ((r.smul fun _ _ => X.a (residue_fiber_index q a b c d)).trans
    (con_103.ideal_morphism_transport fun D x => ?_))
  rw [← mul_smul, ← map_mul, ← update_pair_product h, map_mul _ _ (residue_fiber_index q a b c d), mul_smul]
  all_goals simp only [aeval_sum_eq_zero_iff, action_inverse_torus_box X (fibre_index_rescaling h), X.smul_zeta_eq _ (.inl (normalized_coordinate_ratio_fg _ _ _ _))]
theorem normalized_ratio_sum_identity (h : CoprimeSumHypotheses a b c d) (hi : i ≤ m) (t : (padic_matrix_set_transform p)ˣ) :
    aeval_sum_eq_zero_iff X a c (aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s)) D t ⊞₂
        X.ζ (exi_101 1 c d) =
      aeval_sum_eq_zero_iff X a c (normalized_coordinate_ratio i a b s) D t ⊞₂ X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d) := by
  have fg := normalized_coordinate_ratio_fg i a b s
  have e := X.exists_bihomogeneous_coordinates.mod (normalized_coordinate_ratio i a b s ⊔ exi_101 (p ^ (m + 1 - i)) c d) (exi_101 1 c d) (.inl (fg.sup annihilator_fg))
    (.inl annihilator_fg)
  rw [sup_assoc, sup_eq_right.2 unit_annihilator_bound, unit_annihilator_eq h, X.chart_map_add (.inl fg) (.inl annihilator_fg)
    ((weighted_bound_inf h.cd).disjoint.symm.mono (le_inf (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm)
      (coordinate_ratio_le_hyp h.ad.symm h.norm_sq_mul_pow_le_sum_of_squares.symm)) (unit_annihilator_bound (q := p ^ (m + 1 - i))))] at e
  have e' := X.exists_bihomogeneous_coordinates.mod (aeval_preserves_congruence (residue_fiber_index (p ^ i) a b c d) (normalized_coordinate_ratio 0 c d s)) (exi_101 1 c d)
    (.inl ((normalized_coordinate_ratio_fg 0 c d s).map _)) (.inl annihilator_fg)
  rw [coordinate_join_annihilator h, annihilator_prime_power h hi] at e'
  have := congrArg (unit_action_hom ((X.sq_box_card_le_pow (exists_rescaled_parameter_bounds a c)).tor p D t)⁻¹ • ·) (e'.trans e.symm)
  simpa only [aeval_sum_eq_zero_iff, lattice_automorphism_subgroup.smul_metric_cone_box, inverse_torus_action_fixed (X.weighted_matrix_condition_of_integer_weight (.inl annihilator_fg) (integer_weight_annihilator _))] using this
theorem update_smul_zeta (h : CoprimeSumHypotheses a b c d) :
    X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d)) • X.ζ (exi_101 q c d) = X.ζ (exi_101 q c d) := by
  rw [X.smul_zeta_eq _ (.inl annihilator_fg), paired_matrix_action_mul, map_annihilator_eq h.cd, updated_index_fixed_of_le _ (annihilator_le_hyp h.ac h.ad)]
theorem congruent_up_to_unit_of_level (h : CoprimeSumHypotheses a b c d) (hi : i ≤ m) : con_103 p (ι := WeightedSequenceRelations p)
    (fun D x => X.a (update_index_pair a (lie_preservation_equations b)) • X.restrict_transformed_coordinates i a b (-1) D x.1.1 ⊞₂
      X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d))
    fun D x => X.restrict_transformed_coordinates i a b 1 D x.1.2 ⊞₂ X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d) := by
  have z := fun q => con_103.exists_root_reflection_matrix (p := p) fun _ (_ : WeightedSequenceRelations p) => X.ζ (exi_101 q c d)
  have s₁ := ((restrict_transformed_coordinates_comp X (i := i) h isUnit_one.neg fun x : WeightedSequenceRelations p => x.1.1).smul fun _ _ =>
    X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d))).symm.box (z (p ^ (m + 1 - i))) |>.box (z 1)
  have s₂ := (restrict_transformed_coordinates_comp X (i := i) h isUnit_one fun x : WeightedSequenceRelations p => x.1.2).box (z (p ^ (m + 1 - i)))
    |>.box (z 1)
  refine (con_103.ideal_morphism_transport fun D x => ?_).trans (s₁.trans ((con_103.ideal_morphism_transport fun D x => ?_).trans
    (((congruent_up_to_unit_of_coprime X (q := p ^ i) h).box (z 1)).trans
      ((con_103.ideal_morphism_transport fun D x => normalized_ratio_sum_identity X h hi _).trans s₂))))
  · rw [restricted_coordinate_action X h]
  · have e := congrArg (X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d)) • ·)
      (normalized_ratio_sum_identity X h hi (s := -1) (D := D) x.1.1)
    simp only [lattice_automorphism_subgroup.smul_metric_cone_box, update_smul_zeta X h] at e
    exact e.symm
def exists_unit_action_representation (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : WeightedIrreducibilityBounds p m) (n : Sig_100 Ω) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧
    n.exi_145 = X.ζ (hyp 1 a) ∧
    x = unit_action_hom (n.tor p D t)⁻¹ • X.ζ B

theorem restricted_coordinates_condition (h : CoprimeSumHypotheses a b c d) (t : (padic_matrix_set_transform p)ˣ) : exists_unit_action_representation X a c d (X.restrict_transformed_coordinates i a b s D t) :=
  ⟨_, _, X.padic_value_prime_zpow a, D, t, ⟨linearized_chart_fg _, le_inf (other_chart_le_hyperplane (by simp [h.ac])) (other_chart_le_hyperplane (by simp [h.ad]))⟩,
    ⟨normalized_coordinate_ratio_fg i a b s, le_inf (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm) (coordinate_ratio_le_hyp h.ad.symm h.norm_sq_mul_pow_le_sum_of_squares.symm)⟩,
    X.padic_value_prime_zpow_up a, X.prime_power_component_eq_zeta a, rfl⟩
theorem smul_restricted_coordinates (h : CoprimeSumHypotheses a b c d) (t : (padic_matrix_set_transform p)ˣ) :
    exists_unit_action_representation X a c d (X.a (update_index_pair a (lie_preservation_equations b)) • X.restrict_transformed_coordinates i a b s D t) := by
  have hm : aeval_preserves_congruence (update_index_pair a (lie_preservation_equations b)) (normalized_coordinate_ratio i a b s) = normalized_coordinate_ratio i a b (s + 1) := by
    simpa using normalized_ratio_translate (i := i) h.norm_bound_operator_action s 1
  refine ⟨aeval_preserves_congruence (update_index_pair a (lie_preservation_equations b)) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)), normalized_coordinate_ratio i a b (s + 1), X.translate_level_set (update_index_pair a (lie_preservation_equations b)) (X.padic_value_prime_zpow a), D, t,
    ⟨(linearized_chart_fg _).map _, ?_⟩, ⟨normalized_coordinate_ratio_fg _ _ _ _, le_inf (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm)
      (coordinate_ratio_le_hyp h.ad.symm h.norm_sq_mul_pow_le_sum_of_squares.symm)⟩, ?_, ?_, ?_⟩
  · rw [linearized_chart_equivariant]
    exact le_inf (other_chart_le_hyperplane (by simp [transvection_apply_1, Finsupp.erase_apply, h.ac, h.ac.symm, h.eval_eq_zero_of_aeval_eq_zero_of_indep]))
      (other_chart_le_hyperplane (by simp [transvection_apply_1, Finsupp.erase_apply, h.ad, h.ad.symm, h.norm_sq_mul_pow_le_sum_of_squares]))
  · change X.act.adjoint_sub_eq_smul_imaginary_unit _ (X.padic_value_prime_zpow a).up = _
    rw [X.padic_value_prime_zpow_up, X.modular_action_equivariance _ _ (.inl (linearized_chart_fg _))]
  · change X.act.adjoint_sub_eq_smul_imaginary_unit _ (X.padic_value_prime_zpow a).exi_145 = _
    rw [X.prime_power_component_eq_zeta, X.modular_action_equivariance _ _ (.inr (hyp_satisfies_condition 1 a)), updated_index_fixed_of_le _ le_rfl]
  · rw [EquivariantPrimeFamily.restrict_transformed_coordinates, action_inverse_torus_translate, X.smul_zeta_eq _ (.inl (normalized_coordinate_ratio_fg _ _ _ _)), hm]
variable {X} {x : Ω.F}

theorem hyperplane_intersection_stabilizer : FiniteIndexStabilizerSubgroup (hyp 1 c ⊓ hyp 1 d : WeightedIrreducibilityBounds p m) :=
  (hyp_satisfies_condition 1 c).and (hyp_satisfies_condition 1 d)
theorem exists_unit_action_representation.the_104 (h : CoprimeSumHypotheses a b c d) (hx : exists_unit_action_representation X a c d x) :
    (X.weighted_monomial_mem annihilator_fg hyperplane_intersection_stabilizer (weighted_bound_inf h.cd)).weighted_witt_matrix_condition x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, exi_145, rfl⟩ := hx
  have k := fun N hN e =>
    X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.weighted_condition_of_is_compl (annihilator_fg (q := 1)) hyperplane_intersection_stabilizer (weighted_bound_inf h.cd) (N := N) hN (.inr e)
  refine Sig_100.com_120.the_104 (Sig_100.com_120.exi_104 (Sig_100.compatible_weighted_locus (m := n) ?_ ?_ _)) (k _ (.inl hB) hB')
  · rw [up]
    exact k _ (.inl hA) hA'
  · rw [exi_145]
    exact X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.weighted_matrix_of_le_or_le annihilator_fg hyperplane_intersection_stabilizer (weighted_bound_inf h.cd) (.inr (hyp_satisfies_condition 1 a))
      (.inl (annihilator_le_hyp h.ac h.ad))
theorem exists_unit_action_representation.over (h : CoprimeSumHypotheses a b c d) (hx : exists_unit_action_representation X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | fiber_irreducibility_condition 1 l N} x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, exi_145, rfl⟩ := hx
  intro l hl
  have hl' : hyp 1 c ⊓ hyp 1 d ≤ (hyp 1 l : WeightedIrreducibilityBounds p m) ∧ l ≠ a := by
    simp at hl
    rcases hl with rfl | rfl <;> simp [h.ac.symm, h.ad.symm]
  refine EquivariantPrimeFamily.Over.exists_adjoin_coeffs_of_valuation_cover (EquivariantPrimeFamily.admissible_valuation_transfer.exi_104 (EquivariantPrimeFamily.admissible_valuation_transfer.fif_100 (N := n) ?_ ?_ _))
    (EquivariantPrimeFamily.Over.zeta (.inl ⟨hB, hB'.trans hl'.1⟩))
  · rw [up]
    exact EquivariantPrimeFamily.Over.zeta (.inl ⟨hA, hA'.trans hl'.1⟩)
  · rw [exi_145]
    exact EquivariantPrimeFamily.Over.zeta (.inr ⟨hyp_satisfies_condition 1 a, (mem_hyp_one_iff_1 (v := lie_preservation_equations l)).2 (by simp [hl'.2])⟩)
theorem zeta_annihilator_sum (h : CoprimeSumHypotheses a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F}
    (hx : ∀ D l, exists_unit_action_representation X a c d (x D l))
    (hy : ∀ D l, exists_unit_action_representation X a c d (y D l))
    (r : con_103 p (fun D l => x D l ⊞₂ X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d))
      fun D l => y D l ⊞₂ X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d)) : con_103 p x y := by
  have o := X.compatible_of_is_compl annihilator_fg hyperplane_intersection_stabilizer (weighted_bound_inf h.cd)
  have k := X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.weighted_condition_of_is_compl annihilator_fg hyperplane_intersection_stabilizer (weighted_bound_inf h.cd)
    (N := exi_101 (p ^ (m + 1 - i)) c d) (.inl annihilator_fg) (.inl unit_annihilator_bound)
  obtain ⟨e, he⟩ := con_103.presentation_support_restriction o (fun D l => o.weighted_matrix_condition_add_2 ((hx D l).the_104 h) k)
    (fun D l => o.weighted_matrix_condition_add_2 ((hy D l).the_104 h) k) r
  refine ⟨e, he.mono fun D hD l => EquivariantPrimeFamily.zeta_sup_base_change 1 {c, d} (j := fun _ => i)
    (fun _ _ => hi.trans m.le_succ)
    ((hx D l).over h) ((hy D l).over h) ?_⟩
  rw [← homogeneous_base_change_apply]
  exact hD l
variable (X) in
theorem prime_measure_condition_of_ne (hi : i ≤ m) (h : a ≠ b) : X.restricted_coordinates_congruent_up_to_unit i a b := by
  obtain ⟨c, d, f⟩ := exists_coprime_sum_witnesses h
  exact zeta_annihilator_sum f hi (fun D l => smul_restricted_coordinates X f _) (fun D l => restricted_coordinates_condition X f _) (congruent_up_to_unit_of_level X f hi)
end Ari_102.Pri_101.ResidueCoordinateRatios
