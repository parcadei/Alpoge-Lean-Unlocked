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

theorem torus_unit_fixes {n : Sig_100 Ω} {y : Ω.F} (h : n.weighted_witt_matrix_condition y) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : unit_action_hom (n.tor p D t) • y = y :=
  uni_112 fun a => Sig_100.sta_104 (h a) _

theorem inverse_torus_action_fixed {n : Sig_100 Ω} {y : Ω.F} (h : n.weighted_witt_matrix_condition y) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : unit_action_hom (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, torus_unit_fixes h]

theorem action_inverse_torus_translate (g : fib_100 p m) (n : Sig_100 Ω) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) (y : Ω.F) :
    X.a g • unit_action_hom (n.tor p D t)⁻¹ • y = unit_action_hom ((X.translate_level_set g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.torsion_action_translate, mul_smul]

theorem action_inverse_torus_box {g : fib_100 p m} (h : fiber_exponent_relation g k k) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) (y : Ω.F) :
    X.a g • unit_action_hom ((X.sq_box_card_le_pow k).tor p D t)⁻¹ • y = unit_action_hom ((X.sq_box_card_le_pow k).tor p D t)⁻¹ • X.a g • y := by
  rw [action_inverse_torus_translate, X.translate_level_set_eq h]

theorem fiber_exponent_relation_mul {g g' : fib_100 p m} (h : fiber_exponent_relation g k k) (h' : fiber_exponent_relation g' k k) : fiber_exponent_relation (g * g') k k := fun w => by
  rw [paired_matrix_action_mul, h' w, h w]

abbrev exists_rescaled_parameter_bounds (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem fibre_index_rescaling (h : CoprimeSumHypotheses a b c d) : fiber_exponent_relation (residue_fiber_index q a b c d) (exists_rescaled_parameter_bounds a c) (exists_rescaled_parameter_bounds a c) :=
  fiber_exponent_relation_mul (update_preserves_fiber_exponents (by simp [h.ac, h.ac.symm]) q)
    (update_preserves_fiber_exponents (by simp [h.norm_bound_operator_action.symm, h.eval_eq_zero_of_aeval_eq_zero_of_indep, h.ad.symm, h.cd.symm]) q)

theorem normalized_ratio_weighted_support (h : a ≠ b) (hs : IsUnit s) : X.weighted_support_condition (Finsupp.single a 1) (normalized_coordinate_ratio i a b s) := by
  obtain ⟨c, d, h⟩ := exists_coprime_sum_witnesses h
  have f₀ : X.weighted_support_condition (exists_rescaled_parameter_bounds a c) (normalized_coordinate_ratio 0 c d s) := .add
    (.weighted_support_of_integer_weight (.inl (normalized_coordinate_ratio_fg _ _ _ _)) (single_satisfies_weight_bound (coordinate_ratio_le_hyp h.ac h.ad))) (X.weighted_support_single h.cd hs)
  have f₁ := f₀.map (fibre_index_rescaling (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (normalized_coordinate_ratio_fg _ _ _ _))
  have fg := (aeval_fg_iff (g := residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (normalized_coordinate_ratio_fg 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((exists_rescaled_parameter_bounds a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [map_normalized_coordinate_ratio h, e] at f₂

def aeval_sum_eq_zero_iff (a c : ℕ) (N : WeightedIrreducibilityBounds p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : Ω.F := unit_action_hom ((X.sq_box_card_le_pow (exists_rescaled_parameter_bounds a c)).tor p D t)⁻¹ • X.ζ N

theorem restrict_transformed_coordinates_comp (h : CoprimeSumHypotheses a b c d) (hs : IsUnit s) (t : ι → (padic_matrix_set_transform p)ˣ) :
    con_103 p (fun D x => aeval_sum_eq_zero_iff X a c (normalized_coordinate_ratio i a b s) D (t x)) fun D x => X.restrict_transformed_coordinates i a b s D (t x) := by
  have k : (X.sq_box_card_le_pow (Finsupp.single c 1)).weighted_witt_matrix_condition (X.ζ (normalized_coordinate_ratio i a b s)) :=
    X.weighted_matrix_condition_of_integer_weight (.inl (normalized_coordinate_ratio_fg _ _ _ _)) (single_satisfies_weight_bound (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm))
  have := EquivariantPrimeFamily.torsion_unit_action_mul ((normalized_ratio_weighted_support X (i := i) h.norm_bound_operator_action hs).pro_100 ι) (signed_level_condition.prime_condition_of_weighted_matrix fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, torus_unit_fixes k] at this
  simp only [map_inv (Sig_100.tor _ _ _)] at this
  exact this

theorem restricted_coordinate_action (h : CoprimeSumHypotheses a b c d) (t : (padic_matrix_set_transform p)ˣ) :
    X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d)) • X.restrict_transformed_coordinates i a b s D t = X.a (update_index_pair a (lie_preservation_equations b)) • X.restrict_transformed_coordinates i a b s D t := by
  have g : fiber_exponent_relation (update_index_pair c (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using update_preserves_fiber_exponents (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, EquivariantPrimeFamily.restrict_transformed_coordinates, EquivariantPrimeFamily.padic_value_prime_zpow, action_inverse_torus_box X g, X.smul_zeta_eq _ (.inl (normalized_coordinate_ratio_fg _ _ _ _)),
    updated_index_fixed_of_le _ (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm)]

abbrev WeightedSequenceRelations (p : ℕ) [Fact p.Prime] : Type := {q : (padic_matrix_set_transform p)ˣ × (padic_matrix_set_transform p)ˣ // (q.1 : padic_matrix_set_transform p) + q.2 = 1}

theorem congruent_up_to_unit_of_coprime (h : CoprimeSumHypotheses a b c d) : con_103 p (ι := WeightedSequenceRelations p)
    (fun D x => X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d)) • aeval_sum_eq_zero_iff X a c (aeval_preserves_congruence (residue_fiber_index q a b c d) (normalized_coordinate_ratio 0 c d (-1))) D x.1.1)
    fun D x => aeval_sum_eq_zero_iff X a c (aeval_preserves_congruence (residue_fiber_index q a b c d) (normalized_coordinate_ratio 0 c d 1)) D x.1.2 := by
  have comm : update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d) = update_index_pair c (lie_preservation_equations d) * update_index_pair a (lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [group_mul_apply, transvection_apply_1, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : con_103 p (ι := WeightedSequenceRelations p)
      (fun D x => X.a (update_index_pair c (lie_preservation_equations d) * update_index_pair a (lie_preservation_equations b)) • aeval_sum_eq_zero_iff X c a (normalized_coordinate_ratio 0 c d (-1)) D x.1.1)
      fun D x => aeval_sum_eq_zero_iff X c a (normalized_coordinate_ratio 0 c d 1) D x.1.2 := by
    refine ((restrict_transformed_coordinates_comp X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [restricted_coordinate_action X h.symm]
    exact (X.distinct_initial_coordinates h.cd).trans (restrict_transformed_coordinates_comp X h.symm isUnit_one _).symm
  have move : ∀ s D t, aeval_sum_eq_zero_iff X a c (aeval_preserves_congruence (residue_fiber_index q a b c d) (normalized_coordinate_ratio 0 c d s)) D t =
      X.a (residue_fiber_index q a b c d) • aeval_sum_eq_zero_iff X c a (normalized_coordinate_ratio 0 c d s) D t := fun s D t => by
    rw [aeval_sum_eq_zero_iff, aeval_sum_eq_zero_iff, show exists_rescaled_parameter_bounds c a = exists_rescaled_parameter_bounds a c from add_comm _ _, action_inverse_torus_box X (fibre_index_rescaling h),
      X.smul_zeta_eq _ (.inl (normalized_coordinate_ratio_fg _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, update_pair_product h]
  simp only [map_mul X.a (residue_fiber_index q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (residue_fiber_index q a b c d)

theorem normalized_ratio_sum_identity (h : CoprimeSumHypotheses a b c d) (hi : i ≤ m) (t : (padic_matrix_set_transform p)ˣ) :
    aeval_sum_eq_zero_iff X a c (aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s)) D t ⊞₂ X.ζ (exi_101 1 c d) =
      aeval_sum_eq_zero_iff X a c (normalized_coordinate_ratio i a b s) D t ⊞₂ X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d) := by
  have fix : ∀ q, unit_action_hom ((X.sq_box_card_le_pow (exists_rescaled_parameter_bounds a c)).tor p D t)⁻¹ • X.ζ (exi_101 q c d) = X.ζ (exi_101 q c d) := fun q =>
    inverse_torus_action_fixed (X.weighted_matrix_condition_of_integer_weight (.inl annihilator_fg) (integer_weight_annihilator _)) D t
  have geometric_reduction_of_scalar_tower : Disjoint (normalized_coordinate_ratio i a b s) (exi_101 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (weighted_bound_inf h.cd).disjoint.symm.mono
      (le_inf (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm) (coordinate_ratio_le_hyp h.ad.symm h.norm_sq_mul_pow_le_sum_of_squares.symm)) unit_annihilator_bound
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), aeval_sum_eq_zero_iff, aeval_sum_eq_zero_iff, ← lattice_automorphism_subgroup.smul_metric_cone_box, ← lattice_automorphism_subgroup.smul_metric_cone_box, ← lattice_automorphism_subgroup.smul_metric_cone_box,
    ← X.chart_map_add (.inl (normalized_coordinate_ratio_fg _ _ _ _)) (.inl annihilator_fg) geometric_reduction_of_scalar_tower,
    X.exists_bihomogeneous_coordinates.mod _ _ (.inl (aeval_fg_iff.2 (normalized_coordinate_ratio_fg _ _ _ _))) (.inl annihilator_fg),
    X.exists_bihomogeneous_coordinates.mod (_ ⊔ _) _ (.inl ((normalized_coordinate_ratio_fg _ _ _ _).sup annihilator_fg)) (.inl annihilator_fg), coordinate_join_annihilator h, annihilator_prime_power h hi, unit_annihilator_eq h,
    sup_assoc, sup_eq_right.2 unit_annihilator_bound]

theorem update_smul_zeta (h : CoprimeSumHypotheses a b c d) : X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d)) • X.ζ (exi_101 q c d) = X.ζ (exi_101 q c d) := by
  rw [X.smul_zeta_eq _ (.inl annihilator_fg), paired_matrix_action_mul, map_annihilator_eq h.cd, updated_index_fixed_of_le _ (annihilator_le_hyp h.ac h.ad)]

theorem congruent_up_to_unit_of_level (h : CoprimeSumHypotheses a b c d) (hi : i ≤ m) : con_103 p (ι := WeightedSequenceRelations p)
    (fun D x => X.a (update_index_pair a (lie_preservation_equations b)) • X.restrict_transformed_coordinates i a b (-1) D x.1.1 ⊞₂ X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d))
    fun D x => X.restrict_transformed_coordinates i a b 1 D x.1.2 ⊞₂ X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d) := by
  have r := (congruent_up_to_unit_of_coprime X (q := p ^ i) h).box (con_103.exists_root_reflection_matrix fun _ _ => X.ζ (exi_101 1 c d))
  conv at r => enter [2, D, x]; rw [← update_smul_zeta X h, ← lattice_automorphism_subgroup.smul_metric_cone_box]
  simp only [normalized_ratio_sum_identity X h hi, lattice_automorphism_subgroup.smul_metric_cone_box, update_smul_zeta X h] at r
  have l := (restrict_transformed_coordinates_comp X (i := i) h isUnit_one.neg fun x : WeightedSequenceRelations p => x.1.1).smul
    fun _ _ => X.a (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d))
  simp only [restricted_coordinate_action X h] at l
  exact ((l.symm.box (.exists_root_reflection_matrix _)).box (.exists_root_reflection_matrix _)).trans
    (r.trans (((restrict_transformed_coordinates_comp X h isUnit_one _).box (.exists_root_reflection_matrix _)).box (.exists_root_reflection_matrix _)))

def exists_unit_action_representation (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : WeightedIrreducibilityBounds p m) (n : Sig_100 Ω) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.exi_145 = X.ζ (hyp 1 a) ∧
    x = unit_action_hom (n.tor p D t)⁻¹ • X.ζ B

theorem restricted_coordinates_condition (h : CoprimeSumHypotheses a b c d) (t : (padic_matrix_set_transform p)ˣ) : exists_unit_action_representation X a c d (X.restrict_transformed_coordinates i a b s D t) :=
  ⟨_, _, X.padic_value_prime_zpow a, D, t, ⟨linearized_chart_fg _, le_inf (other_chart_le_hyperplane (by simp [h.ac.symm])) (other_chart_le_hyperplane (by simp [h.ad.symm]))⟩,
    ⟨normalized_coordinate_ratio_fg _ _ _ _, le_inf (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm) (coordinate_ratio_le_hyp h.ad.symm h.norm_sq_mul_pow_le_sum_of_squares.symm)⟩,
    X.padic_value_prime_zpow_up a, X.prime_power_component_eq_zeta a, rfl⟩

theorem smul_restricted_coordinates (h : CoprimeSumHypotheses a b c d) (t : (padic_matrix_set_transform p)ˣ) : exists_unit_action_representation X a c d (X.a (update_index_pair a (lie_preservation_equations b)) • X.restrict_transformed_coordinates i a b s D t) := by
  refine ⟨aeval_preserves_congruence (update_index_pair a (lie_preservation_equations b)) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)), normalized_coordinate_ratio i a b (s + 1), X.translate_level_set (update_index_pair a (lie_preservation_equations b)) (X.padic_value_prime_zpow a), D, t,
    ⟨aeval_fg_iff.2 (linearized_chart_fg _), ?_⟩,
    ⟨normalized_coordinate_ratio_fg _ _ _ _, le_inf (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm) (coordinate_ratio_le_hyp h.ad.symm h.norm_sq_mul_pow_le_sum_of_squares.symm)⟩, ?_, ?_, ?_⟩
  · rw [linearized_chart_equivariant, transvection_apply_1]
    exact le_inf (other_chart_le_hyperplane (by simp [h.ac.symm, h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm]))
      (other_chart_le_hyperplane (by simp [h.ad.symm, h.norm_sq_mul_pow_le_sum_of_squares.symm]))
  · rw [← X.smul_zeta_eq _ (.inl (linearized_chart_fg _)), ← X.padic_value_prime_zpow_up]; rfl
  · rw [← updated_index_fixed_of_le (lie_preservation_equations b) (le_refl (hyp 1 a)), ← X.smul_zeta_eq _ (.inr (hyp_satisfies_condition _ _)), ← X.prime_power_component_eq_zeta]; rfl
  · rw [EquivariantPrimeFamily.restrict_transformed_coordinates, action_inverse_torus_translate, X.smul_zeta_eq _ (.inl (normalized_coordinate_ratio_fg _ _ _ _)), ← normalized_ratio_translate h.norm_bound_operator_action, one_smul]

variable {X} {x : Ω.F}

theorem hyperplane_intersection_stabilizer : FiniteIndexStabilizerSubgroup (hyp 1 c ⊓ hyp 1 d : WeightedIrreducibilityBounds p m) := (hyp_satisfies_condition _ _).log_quadratic_bound (hyp_satisfies_condition _ _)

theorem exists_unit_action_representation.the_104 (h : CoprimeSumHypotheses a b c d) (hx : exists_unit_action_representation X a c d x) :
    (X.weighted_monomial_mem annihilator_fg hyperplane_intersection_stabilizer (weighted_bound_inf h.cd)).weighted_witt_matrix_condition x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, exi_145, rfl⟩ := hx
  have le := fun {N} => X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.weighted_condition_of_is_compl (N := N) annihilator_fg hyperplane_intersection_stabilizer (weighted_bound_inf h.cd)
  refine Sig_100.com_120.the_104 (Sig_100.com_120.exi_104 (Sig_100.compatible_weighted_locus ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact exi_145 ▸ X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.weighted_matrix_of_le_or_le annihilator_fg hyperplane_intersection_stabilizer (weighted_bound_inf h.cd) (.inr (hyp_satisfies_condition _ _))
      (.inl (annihilator_le_hyp h.ac h.ad))

theorem exists_unit_action_representation.over (h : CoprimeSumHypotheses a b c d) (hx : exists_unit_action_representation X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | fiber_irreducibility_condition 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, exi_145, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (hyp 1 c ⊓ hyp 1 d : WeightedIrreducibilityBounds p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .exists_adjoin_coeffs_of_valuation_cover (.exi_104 (.fif_100 ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact exi_145 ▸ .zeta (.inr ⟨hyp_satisfies_condition _ _, mem_hyp_one_iff_1.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem zeta_annihilator_sum (h : CoprimeSumHypotheses a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F} (hx : ∀ D l, exists_unit_action_representation X a c d (x D l))
    (hy : ∀ D l, exists_unit_action_representation X a c d (y D l))
    (r : con_103 p (fun D l => x D l ⊞₂ X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d))
      fun D l => y D l ⊞₂ X.ζ (exi_101 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (exi_101 1 c d)) : con_103 p x y := by
  let n := X.weighted_monomial_mem annihilator_fg hyperplane_intersection_stabilizer (weighted_bound_inf h.cd)
  have z : n.weighted_witt_matrix_condition (X.ζ (exi_101 (p ^ (m + 1 - i)) c d)) :=
    X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.weighted_condition_of_is_compl annihilator_fg hyperplane_intersection_stabilizer (weighted_bound_inf h.cd) (.inl annihilator_fg) (.inl unit_annihilator_bound)
  obtain ⟨e, he⟩ := con_103.presentation_support_restriction n.adj_100 (fun D l => n.adj_100.weighted_matrix_condition_add_2 ((hx D l).the_104 h) z)
    (fun D l => n.adj_100.weighted_matrix_condition_add_2 ((hy D l).the_104 h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine EquivariantPrimeFamily.zeta_sup_base_change 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact homogeneous_base_change_apply (p := p) (m := m) c d i ▸ hD l

variable (X) in
theorem prime_measure_condition_of_ne (hi : i ≤ m) (h : a ≠ b) : X.restricted_coordinates_congruent_up_to_unit i a b := by
  obtain ⟨c, d, h⟩ := exists_coprime_sum_witnesses h
  exact zeta_annihilator_sum h hi (fun _ _ => smul_restricted_coordinates X h _) (fun _ _ => restricted_coordinates_condition X h _) (congruent_up_to_unit_of_level X h hi)

end Ari_102.Pri_101.ResidueCoordinateRatios
