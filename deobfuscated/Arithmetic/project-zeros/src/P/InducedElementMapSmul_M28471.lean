module

public import P.WeightedChartCondition_M85788
public import P.AlgebraicIndependentOfAdjoinEqTop_M28404
public import P.ExistsReindexDisjointDependencies_M76533
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsBoundedDegreeMap_M99968
public import P.EtaleSolutionProductRatio_M96269
public import P.ExistsUniformTraceBound_M39365
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.SquareCornerBounds_M94311
public import P.AevalPreservesCongruence_M00706
public import P.DistLeOfRareResidueError_M07926

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace residue_span_estimate

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def valuation_transfer_product {M : Fin_101.{0} (padic_matrix_set_transform p)} (L : weighted_polynomial_submodule_of_lattice_pairs p m → Sig_100 M) (D : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m → List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) → (Moc_101 M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then valuation_transfer_product L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * valuation_transfer_product L D (v + l.1) u

variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem bounded_degree_map_eq_of_sub_mem (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : X.exists_bounded_degree_map D v u = valuation_transfer_product X.arithmetic_function_family_of_intertwining D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [EquivariantPrimeFamily.exists_bounded_degree_map, valuation_transfer_product, ih]

theorem local_valuation_map_units {M M' : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : M.toint_102.Hom M'.toint_102} (hΦ : Fin_101.is_measure_preserving Φ) (L : weighted_polynomial_submodule_of_lattice_pairs p m → Sig_100 M)
    (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    Units.map (loc_106 Φ).toMonoidHom (valuation_transfer_product L D v u) = valuation_transfer_product (fun w => Sig_100.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [valuation_transfer_product]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, Sig_100.map_104, Sig_100.map_104, ih]

theorem weighted_list_mem_of_subset {M : Fin_101.{0} (padic_matrix_set_transform p)} (L L' : weighted_polynomial_submodule_of_lattice_pairs p m → Sig_100 M) (g : fib_100 p m) (P : AddSubmonoid (weighted_polynomial_submodule_of_lattice_pairs p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, valuation_transfer_product L D v u = valuation_transfer_product L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v wed_100
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem wed_100 (hu l List.mem_cons_self)
    simp only [List.map_cons, valuation_transfer_product]
    split_ifs
    · exact ih v wed_100
    · rw [hL v wed_100, hL _ hl, ih _ hl, map_add]

theorem homogeneous_sum_map_equivariant (g : fib_100 p m) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : norm_sum_le_homogeneous_card (u.map fun l => (g.1 l.1, l.2)) = g.1 (norm_sum_le_homogeneous_card u) := by
  rw [norm_sum_le_homogeneous_card, norm_sum_le_homogeneous_card, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem aggregate_mem_submodule {P : AddSubmonoid (weighted_polynomial_submodule_of_lattice_pairs p m)} {u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)} (h : ∀ l ∈ u, l.1 ∈ P) : norm_sum_le_homogeneous_card u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem transform_eq_unit_smul_transport (D : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : X.exists_uniform_valuation_bound_of_is_algebraic D u = unit_action_hom (X.exists_bounded_degree_map D 0 u) • (X.arithmetic_function_family_of_intertwining (norm_sum_le_homogeneous_card u)).up := by
  have h := X.transport_action_compatibility D 0 u
  rwa [update_index_pair_identity, map_one, one_smul, zero_add] at h

theorem valuation_transfer_intertwining {M : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : Ω.toint_102.Hom M.toint_102} (hΦ : Fin_101.is_measure_preserving Φ) (D : ℕ)
    (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    induced_element_map hΦ (X.exists_uniform_valuation_bound_of_is_algebraic D u) = unit_action_hom (valuation_transfer_product (fun w => Sig_100.map hΦ (X.arithmetic_function_family_of_intertwining w)) D 0 u) • (Sig_100.map hΦ (X.arithmetic_function_family_of_intertwining (norm_sum_le_homogeneous_card u))).up := by
  rw [transform_eq_unit_smul_transport, induced_map_units_smul, bounded_degree_map_eq_of_sub_mem, local_valuation_map_units]
  rfl

theorem induced_element_map_smul {M : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : Ω.toint_102.Hom M.toint_102} (hΦ : Fin_101.is_measure_preserving Φ) (g : fib_100 p m) (x : Ω.F) :
    induced_element_map hΦ (X.a g • x) = induced_element_map ((X.act.action_measure_preserving g).comp hΦ) x :=
  Mri_100.ext (funext fun _ => rfl)

theorem induced_map_comp {M M' M'' : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : M.toint_102.Hom M'.toint_102} {Ψ : M'.toint_102.Hom M''.toint_102}
    (hΦ : Fin_101.is_measure_preserving Φ) (hΨ : Fin_101.is_measure_preserving Ψ) (x : M.F) : induced_element_map (hΦ.comp hΨ) x = induced_element_map hΨ (induced_element_map hΦ x) :=
  Mri_100.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem fixed_of_two_coords_eq_zero {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) {w : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hlo_200 : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hlo_200 hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem congruence_fixes_hyperplane {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) : aeval_preserves_congruence s (hyp 1 0) = hyp 1 i := by
  rw [congruence_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (lie_preservation_equations _) = lie_preservation_equations l
      rw [hs, Equiv.swap_apply_self]

theorem coordinate_automorphism_compatibility {M : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom M.toint_102} (hφ : Fin_101.is_measure_preserving φ) (z : WeightedIrreducibilityBounds p m → M.F)
    (hz : ∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = z N) {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) {w : weighted_polynomial_submodule_of_lattice_pairs p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    induced_element_map ((X.act.action_measure_preserving s).comp hφ) (X.arithmetic_function_family_of_intertwining w).up = z (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i + w)) ∧
      induced_element_map ((X.act.action_measure_preserving s).comp hφ) (X.arithmetic_function_family_of_intertwining w).exi_145 = z (hyp 1 i) := by
  constructor
  · change induced_element_map _ (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + w.erase 0))) = _
    rw [← induced_element_map_smul, X.smul_zeta_eq s (.inl (Submodule.fg_span_singleton _)), map_span_eq_span_image, Set.image_singleton, map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), fixed_of_two_coords_eq_zero hs h0 hi, hs, Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change induced_element_map _ (X.ζ (hyp 1 0)) = _
    rw [← induced_element_map_smul, X.smul_zeta_eq s (.inr (FinitelySupportedSubmodules.hyp_stabilizer_finite_index 0)), congruence_fixes_hyperplane hs]
    exact hz _ (.inr (FinitelySupportedSubmodules.hyp_stabilizer_finite_index i))

omit [Fact p.Prime] in
theorem valuation_comparison_add (ι : ℕ ↪ ℕ) (a b : weighted_polynomial_submodule_of_lattice_pairs p m) : exists_valuation_comparison_family ι (a + b) = exists_valuation_comparison_family ι a + exists_valuation_comparison_family ι b := by
  funext ω
  simp [exists_valuation_comparison_family, PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum, Finsupp.sum_add_index', add_mul]

def reindexed_coordinate_submonoid (h : configuration_permutation_subgroup) (g : fib_100 p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (weighted_polynomial_submodule_of_lattice_pairs p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι w) = exists_valuation_comparison_family ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, definable_formula_forall_of_reindex, h_arg_5615, h_arg_538, ha⟩ ⟨exi_122, bi, h_arg_2460, h_arg_5799, hb⟩
    refine ⟨by simp [a0, exi_122], by simp [definable_formula_forall_of_reindex, bi], by simp [h_arg_5615, h_arg_2460], by simp [h_arg_538, h_arg_5799], ?_⟩
    rw [map_add, valuation_comparison_add, valuation_comparison_add, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [exists_valuation_comparison_family, PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum]

end residue_span_estimate

open residue_span_estimate in
theorem residue_span_estimate_holds : residue_span_estimate := by
  intro h_mem_1333 h_arg_14167 p _ _ W _ D S U lam m hU hUI h_loc_852 ι Ω κ X φ hφ h_mem_2460 h g s i E u hs mul_vec_mem_kernel hu five_dimensional_bracket hfix
  let K := (X.act.action_measure_preserving s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ reindexed_coordinate_submonoid h g ι i := hu
  have hL : ∀ w ∈ reindexed_coordinate_submonoid h g ι i, Sig_100.map (K.comp (W.ratio_multiplier_eq h)) (X.arithmetic_function_family_of_intertwining w) = Sig_100.map K (X.arithmetic_function_family_of_intertwining (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, wed_100⟩
    obtain ⟨up, exi_145⟩ := coordinate_automorphism_compatibility X hφ _ h_mem_2460 hs h0 hi
    obtain ⟨up', h_loc_14549⟩ := coordinate_automorphism_compatibility X hφ _ h_mem_2460 hs hg0 hgi
    refine Sig_100.ext ?_ ?_
    · change induced_element_map (K.comp (W.ratio_multiplier_eq h)) (X.arithmetic_function_family_of_intertwining w).up = induced_element_map K (X.arithmetic_function_family_of_intertwining (g.1 w)).up
      rw [induced_map_comp K (W.ratio_multiplier_eq h), up, up']
      have e := h_arg_14167 p W D S U lam m hU hUI h_loc_852 ι h (lie_preservation_equations i + w) (lie_preservation_equations i + g.1 w) (m + 1)
        (primitive_of_coordinate_one (l := i) (by simp [hi])) (primitive_of_coordinate_one (l := i) (by simp [hgi])) le_rfl
        (by rw [valuation_comparison_add, valuation_comparison_add, ← wed_100]; exact congrArg (· + prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι w)) five_dimensional_bracket)
      rwa [gluing_at_succ, gluing_at_succ] at e
    · change induced_element_map (K.comp (W.ratio_multiplier_eq h)) (X.arithmetic_function_family_of_intertwining w).exi_145 = induced_element_map K (X.arithmetic_function_family_of_intertwining (g.1 w)).exi_145
      rw [induced_map_comp K (W.ratio_multiplier_eq h), exi_145, h_loc_14549]
      exact hfix _ (h_mem_1333 p W D S U lam m ι i hU hUI h_loc_852).2
  rw [induced_element_map_smul, induced_element_map_smul, show h • induced_element_map K (X.exists_uniform_valuation_bound_of_is_algebraic E u) = induced_element_map (K.comp (W.ratio_multiplier_eq h)) (X.exists_uniform_valuation_bound_of_is_algebraic E u) from
    Mri_100.ext (funext fun _ => rfl), valuation_transfer_intertwining, valuation_transfer_intertwining, weighted_list_mem_of_subset _ (fun w => Sig_100.map K (X.arithmetic_function_family_of_intertwining w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    homogeneous_sum_map_equivariant, hL _ (aggregate_mem_submodule hu')]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
