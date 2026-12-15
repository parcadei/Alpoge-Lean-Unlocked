import Mathlib
import P.ExistsScaledComparisonMaps_M45174
import P.BoundedEliminantAdd_M94408
import P.WeierstrassArithmeticLaw_M59705
import P.FrameSeparatorEqSquare_M96382

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.V.WeierstrassPolynomials_3

noncomputable section

section NaturalScalarFamilyCondition

variable {K : Type} [Field K] [NumberField K]

theorem algebraic_closure_is_algebraic_rat (w : AlgebraicClosure K) : IsAlgebraic ℚ w := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact Algebra.IsAlgebraic.isAlgebraic w

theorem embedding_algebraic (ι : AlgebraicClosure K →+* ℂ) (w : AlgebraicClosure K) : IsAlgebraic ℚ (ι w) := by
  obtain ⟨p, hp0, hp⟩ := algebraic_closure_is_algebraic_rat w
  refine ⟨p, hp0, ?_⟩
  have := Polynomial.aeval_algHom_apply ι.toRatAlgHom w p
  rw [hp, map_zero] at this
  exact this

theorem exists_preimage_algebraic_complex (ι : AlgebraicClosure K →+* ℂ) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ w, ι w = z := by
  obtain ⟨p, hp0, hp⟩ := hz
  set q := p.map (algebraMap ℚ (AlgebraicClosure K)) with hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hroots := hsplit.roots_map ι
  have hqm : q.map ι = p.map (algebraMap ℚ ℂ) := by
    rw [hq, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hz' : z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def]
    exact hp
  rw [← hqm, hroots, Multiset.mem_map] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  exact ⟨w, hw⟩

end NaturalScalarFamilyCondition

section Transfer

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

def map_affine_points : (MarkedLabel l).toAffine.Point →+ (MarkedLabel (ι l)).toAffine.Point :=
  (residue_matrix_condition_6.C.weierstrass_arithmetic_law (AlgebraicClosure K) ℂ ι l).choose

theorem map_affine_points_injective_1 : Function.Injective (map_affine_points ι l) :=
  (residue_matrix_condition_6.C.weierstrass_arithmetic_law (AlgebraicClosure K) ℂ ι l).choose_spec.1

theorem map_affine_points_some (x y : AlgebraicClosure K) (h : (MarkedLabel l).toAffine.Nonsingular x y) :
    ∃ h' : (MarkedLabel (ι l)).toAffine.Nonsingular (ι x) (ι y), map_affine_points ι l (.some x y h) = .some _ _ h' :=
  (residue_matrix_condition_6.C.weierstrass_arithmetic_law (AlgebraicClosure K) ℂ ι l).choose_spec.2 x y h

theorem nonsingular_map_iff (x y : AlgebraicClosure K) :
    (MarkedLabel (ι l)).toAffine.Nonsingular (ι x) (ι y) ↔ (MarkedLabel l).toAffine.Nonsingular x y := by
  have hW : (MarkedLabel l).toAffine.map ι = (MarkedLabel (ι l)).toAffine := by
    ext <;> simp [MarkedLabel, exists_adjoin_generator_smul_sq]
  rw [← hW]
  exact (MarkedLabel l).toAffine.map_nonsingular ι.injective x y

theorem algebraic_point_mem_range (x y : ℂ) (h : (MarkedLabel (ι l)).toAffine.Nonsingular x y)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : Point.some x y h ∈ (map_affine_points ι l).range := by
  obtain ⟨a, rfl⟩ := exists_preimage_algebraic_complex ι x hx
  obtain ⟨b, rfl⟩ := exists_preimage_algebraic_complex ι y hy
  have hab := (nonsingular_map_iff ι l a b).mp h
  obtain ⟨h', e⟩ := map_affine_points_some ι l a b hab
  exact ⟨_, e⟩

theorem weierstrass_derivation_expansion (R : (MarkedLabel (ι l)).toAffine.Point) (hR : R ∈ (map_affine_points ι l).range) :
    IsAlgebraic ℚ (definable_exists_of_reindexing R) ∧ IsAlgebraic ℚ (residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder R) := by
  obtain ⟨Q, rfl⟩ := hR
  rcases Q with _ | ⟨x, y, h⟩
  · show IsAlgebraic ℚ (definable_exists_of_reindexing (map_affine_points ι l 0)) ∧ IsAlgebraic ℚ (residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder (map_affine_points ι l 0))
    rw [map_zero]; exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
  · obtain ⟨h', e⟩ := map_affine_points_some ι l x y h
    rw [e]; exact ⟨embedding_algebraic ι x, embedding_algebraic ι y⟩

theorem torsion_point_mem_range (T : (MarkedLabel (ι l)).toAffine.Point) (hT : addOrderOf T ≠ 0) :
    T ∈ (map_affine_points ι l).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨hx, hy⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_algebraic_relation (ι l) (embedding_algebraic ι l) x y h hT
    exact algebraic_point_mem_range ι l x y h hx hy

theorem algebraic_iff_mem_algebraic_closure (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  (mem_algebraicClosure_iff).symm

end Transfer

section component_and_linear_image_closure_bounds

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq (ι l)) = f (ι l)) (β : ℂ)

include hf in
theorem marked_point_mem_range (hβ : β ≠ 0) (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (T : (MarkedLabel (ι l)).toAffine.Point) (hT : T ∈ period_kernel_subgroup L (fundamental_period_pair L β hβ) (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l))) :
    T ∈ (map_affine_points ι l).range := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := weierstrass_map_additive (ι l) L hf
  have := marked_period_kernel_criterion (ι l) L (fundamental_period_pair L β hβ) log_height_add_le_of_finrank_le exists_det_difference_representation (lattice_le_of_mul_mem L β hβ h_loc_21710)
  apply torsion_point_mem_range ι l T
  have h1 := (isOfFinAddOrder_of_finite (⟨T, hT⟩ : period_kernel_subgroup L (fundamental_period_pair L β hβ) (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l))))
  have hk := h1.addOrderOf_pos
  have matrix_comparison_of_local_data := addOrderOf_nsmul_eq_zero (⟨T, hT⟩ : period_kernel_subgroup L (fundamental_period_pair L β hβ) (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)))
  have h3 : (addOrderOf (⟨T, hT⟩ : period_kernel_subgroup L (fundamental_period_pair L β hβ) (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)))) • T = 0 := by
    have := congrArg Subtype.val matrix_comparison_of_local_data; simpa using this
  exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hk, h3⟩).addOrderOf_pos.ne'

theorem algebraic_of_preserves_lattice (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : β ∈ algebraicClosure ℚ ℂ := by
  rw [← algebraic_iff_mem_algebraic_closure]
  exact ((is_integral_of_preserves_lattice L β h_loc_21710).tower_top (A := ℚ)).isAlgebraic

theorem scaled_comparison_mem_affine_range (hβ : β ≠ 0) (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (MarkedLabel l).toAffine.Point) :
    exists_scaled_comparison_maps (ι l) L hf β h_loc_21710 (map_affine_points ι l Q) ∈ (map_affine_points ι l).range := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, hsurj⟩ := weierstrass_map_additive (ι l) L hf
  set L' := fundamental_period_pair L β hβ with hL'
  have h_le_2234 := lattice_le_of_mul_mem L β hβ h_loc_21710
  have := marked_period_kernel_criterion (ι l) L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234
  have hA : ∀ R ∈ (map_affine_points ι l).range, definable_exists_of_reindexing R ∈ algebraicClosure ℚ ℂ ∧
      residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder R ∈ algebraicClosure ℚ ℂ := fun R hR => by
    obtain ⟨a, b⟩ := weierstrass_derivation_expansion ι l R hR
    exact ⟨(algebraic_iff_mem_algebraic_closure _).mp a, (algebraic_iff_mem_algebraic_closure _).mp b⟩
  have h_loc_1261 := marked_point_mem_range ι l L hf β hβ h_loc_21710
  have h_le_3501 := algebraic_of_preserves_lattice L β h_loc_21710
  have h_loc_24499 : exists_adjoin_generator_smul_sq (ι l) ∈ algebraicClosure ℚ ℂ := by
    simp only [exists_adjoin_generator_smul_sq]; exact neg_mem (add_mem (one_mem _) ((algebraic_iff_mem_algebraic_closure _).mp (embedding_algebraic ι l)))
  have hP : map_affine_points ι l Q ∈ (map_affine_points ι l).range := ⟨Q, rfl⟩
  obtain ⟨z, hz⟩ := hsurj (map_affine_points ι l Q)
  rw [← hz, period_pair_mul]
  by_cases h_loc_20203 : z ∈ L'.lattice
  · rw [(exists_det_difference_representation _).mpr ((mem_scaled_lattice_iff L β hβ z).mp h_loc_20203)]; exact ⟨0, map_zero _⟩
  have h_mem_2075 : z ∉ L.lattice := fun h => h_loc_20203 (h_le_2234 h)
  have h_loc_10657 : β * z ∉ L.lattice := fun h => h_loc_20203 ((mem_scaled_lattice_iff L β hβ z).mpr h)
  obtain ⟨h2, e2⟩ := weierstrass_marked_value_relation (ι l) L exists_det_difference_representation (β * z) h_loc_10657
  rw [e2]
  rw [← hz] at hP
  have h_le_7061 : ∀ T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)),
      point_of_period_pair L (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)) z + T ∈ (map_affine_points ι l).range :=
    fun T hT => add_mem hP (h_loc_1261 T hT)
  apply algebraic_point_mem_range
  · rw [algebraic_iff_mem_algebraic_closure]
    have e := period_point_lattice_criterion (ι l) L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234 z h_loc_20203
    have ex : shifted_weierstrass_value L (exists_adjoin_generator_smul_sq (ι l)) (β * z) = β⁻¹ ^ 2 * (PeriodPair.weierstrassP L' z - exists_adjoin_generator_smul_sq (ι l) / 3) +
        β⁻¹ ^ 2 * (exists_adjoin_generator_smul_sq (ι l) / 3) - exists_adjoin_generator_smul_sq (ι l) / 3 := by
      simp only [shifted_weierstrass_value]; rw [weierstrass_p_mul L β hβ z, ← hL']; ring
    rw [ex, e]
    have h3 : (3 : ℂ) ∈ algebraicClosure ℚ ℂ := by
      have : (3 : ℂ) = algebraMap ℚ ℂ 3 := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    refine sub_mem (add_mem (mul_mem (pow_mem (inv_mem h_le_3501) 2) (add_mem (hA _ hP).1
      (sum_mem fun T hT => sub_mem (hA _ (h_le_7061 T ?_)).1 (hA _ (h_loc_1261 T ?_)).1)))
      (mul_mem (pow_mem (inv_mem h_le_3501) 2) (div_mem h_loc_24499 h3))) (div_mem h_loc_24499 h3)
    · rw [mem_affine_subgroup_finset] at hT; exact hT.1
    · rw [mem_affine_subgroup_finset] at hT; exact hT.1
  · rw [algebraic_iff_mem_algebraic_closure]
    have e := period_point_lattice_comparison (ι l) L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234 z h_loc_20203
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at e
    have specialize_coefficients : period_pair_function L (β * z) = β⁻¹ ^ 3 * period_pair_function L' z := by
      simp only [period_pair_function]; rw [deriv_weierstrass_scaling L β hβ z, ← hL']; ring
    rw [specialize_coefficients, e]
    refine mul_mem (pow_mem (inv_mem h_le_3501) 3) (sum_mem fun T hT => (hA _ (h_le_7061 T ?_)).2)
    simpa using hT

def period_lattice_endomorphism (hβ : β ≠ 0) (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (MarkedLabel l).toAffine.Point →+ (MarkedLabel l).toAffine.Point :=
  AddMonoidHom.mk' (fun Q => (scaled_comparison_mem_affine_range ι l L hf β hβ h_loc_21710 Q).choose) (by
    intro P Q
    apply map_affine_points_injective_1 ι l
    have h1 := (scaled_comparison_mem_affine_range ι l L hf β hβ h_loc_21710 (P + Q)).choose_spec
    have h2 := (scaled_comparison_mem_affine_range ι l L hf β hβ h_loc_21710 P).choose_spec
    have h3 := (scaled_comparison_mem_affine_range ι l L hf β hβ h_loc_21710 Q).choose_spec
    calc _ = exists_scaled_comparison_maps (ι l) L hf β h_loc_21710 (map_affine_points ι l (P + Q)) := h1
      _ = exists_scaled_comparison_maps (ι l) L hf β h_loc_21710 (map_affine_points ι l P) + exists_scaled_comparison_maps (ι l) L hf β h_loc_21710 (map_affine_points ι l Q) := by
          rw [map_add, map_add]
      _ = map_affine_points ι l (scaled_comparison_mem_affine_range ι l L hf β hβ h_loc_21710 P).choose +
          map_affine_points ι l (scaled_comparison_mem_affine_range ι l L hf β hβ h_loc_21710 Q).choose := congrArg₂ (· + ·) h2.symm h3.symm
      _ = _ := (map_add _ _ _).symm)

theorem comparison_map_affine_compatibility (hβ : β ≠ 0) (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (MarkedLabel l).toAffine.Point) :
    map_affine_points ι l (period_lattice_endomorphism ι l L hf β hβ h_loc_21710 Q) = exists_scaled_comparison_maps (ι l) L hf β h_loc_21710 (map_affine_points ι l Q) :=
  (scaled_comparison_mem_affine_range ι l L hf β hβ h_loc_21710 Q).choose_spec

end component_and_linear_image_closure_bounds

section h_arg_13324

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

theorem map_affine_points_commutes (T : (MarkedLabel l).toAffine.Point) : definable_exists_of_reindexing (map_affine_points ι l T) = ι (definable_exists_of_reindexing T) := by
  rcases T with _ | ⟨x, y, h⟩
  · show definable_exists_of_reindexing (map_affine_points ι l 0) = ι 0; rw [map_zero, map_zero]; rfl
  · obtain ⟨h', e⟩ := map_affine_points_some ι l x y h
    rw [e]; rfl

theorem eval_map_parameter (c : AlgebraicClosure K) : (f (ι l)).eval (ι c) = ι ((f l).eval c) := by
  rw [eval_cubic_factored, eval_cubic_factored]; simp

theorem relation_map_eq_comp (c : AlgebraicClosure K) :
    (derivative (f (ι l))).eval (ι c) = ι ((derivative (f l)).eval c) := by
  rw [legendre_cubic_derivative_eval, legendre_cubic_derivative_eval]; simp [map_ofNat]

end h_arg_13324

section h_arg_14556

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq (ι l)) = f (ι l)) (β : ℂ) (hβ : β ≠ 0)
  (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)

def marked_point_subgroup : AddSubgroup (MarkedLabel l).toAffine.Point :=
  (period_kernel_subgroup L (fundamental_period_pair L β hβ) (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l))).comap (map_affine_points ι l)

include hf h_loc_21710 in
theorem finite_weierstrass_fiber : Finite (marked_point_subgroup ι l L β hβ) := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := weierstrass_map_additive (ι l) L hf
  have := marked_period_kernel_criterion (ι l) L (fundamental_period_pair L β hβ) log_height_add_le_of_finrank_le exists_det_difference_representation (lattice_le_of_mul_mem L β hβ h_loc_21710)
  exact Finite.of_injective (fun T : marked_point_subgroup ι l L β hβ =>
    (⟨map_affine_points ι l T, T.2⟩ : period_kernel_subgroup L (fundamental_period_pair L β hβ) (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l))))
    (fun a b h => Subtype.ext (map_affine_points_injective_1 ι l (congrArg Subtype.val h)))

def algebraic_closure_element : AlgebraicClosure K := (exists_preimage_algebraic_complex ι β ((algebraic_iff_mem_algebraic_closure β).mpr (algebraic_of_preserves_lattice L β h_loc_21710))).choose

theorem embedding_apply_lift : ι (algebraic_closure_element ι L β h_loc_21710) = β :=
  (exists_preimage_algebraic_complex ι β ((algebraic_iff_mem_algebraic_closure β).mpr (algebraic_of_preserves_lattice L β h_loc_21710))).choose_spec

def weierstrass_rational_function_3 [Finite (marked_point_subgroup ι l L β hβ)] : RatFunc (AlgebraicClosure K) :=
  algebraMap _ (RatFunc (AlgebraicClosure K)) ((algebraic_closure_element ι L β h_loc_21710)⁻¹ ^ 2) *
    (residue_matrix_condition_6.V.complex_vector_action l (marked_point_subgroup ι l L β hβ) + algebraMap _ (RatFunc (AlgebraicClosure K)) (exists_adjoin_generator_smul_sq l / 3)) -
      algebraMap _ (RatFunc (AlgebraicClosure K)) (exists_adjoin_generator_smul_sq l / 3)

def compatible_differential_systems [Finite (marked_point_subgroup ι l L β hβ)] : (AlgebraicClosure K)[X] :=
  ∏ T ∈ (finite_of_finite_affine_subgroup l (marked_point_subgroup ι l L β hβ)).toFinset, (X - C (definable_exists_of_reindexing T))

theorem period_endomorphism_descent [Finite (marked_point_subgroup ι l L β hβ)]
    [Finite (period_kernel_subgroup L (fundamental_period_pair L β hβ) (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)))]
    (h_loc_1261 : ∀ T ∈ period_kernel_subgroup L (fundamental_period_pair L β hβ) (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)), T ∈ (map_affine_points ι l).range)
    (g : (MarkedLabel (ι l)).toAffine.Point → ℂ) :
    ∑ T ∈ (finite_of_finite_affine_subgroup (ι l) (period_kernel_subgroup L (fundamental_period_pair L β hβ) (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)))).toFinset, g T =
      ∑ T ∈ (finite_of_finite_affine_subgroup l (marked_point_subgroup ι l L β hβ)).toFinset, g (map_affine_points ι l T) := by
  symm
  apply Finset.sum_bij (fun T _ => map_affine_points ι l T)
  · intro T hT
    rw [mem_affine_subgroup_finset] at hT ⊢
    refine ⟨hT.1, fun h0 => hT.2 (map_affine_points_injective_1 ι l (by rw [h0, map_zero]))⟩
  · intro a _ b _ h; exact map_affine_points_injective_1 ι l h
  · intro T hT
    rw [mem_affine_subgroup_finset] at hT
    obtain ⟨T', rfl⟩ := h_loc_1261 T hT.1
    refine ⟨T', ?_, rfl⟩
    rw [mem_affine_subgroup_finset]
    refine ⟨hT.1, fun h0 => hT.2 (by rw [h0, map_zero])⟩
  · intro _ _; rfl

theorem exists_lift_of_nonvanishing_eval [Finite (marked_point_subgroup ι l L β hβ)] (x y : AlgebraicClosure K)
    (h : (MarkedLabel l).toAffine.Nonsingular x y)
    (hb : ((weierstrass_rational_function_3 ι l L β hβ h_loc_21710).denom * compatible_differential_systems ι l L β hβ).eval x ≠ 0) :
    ∃ (y' : AlgebraicClosure K) (h' : (MarkedLabel l).toAffine.Nonsingular
      (((weierstrass_rational_function_3 ι l L β hβ h_loc_21710).num * compatible_differential_systems ι l L β hβ).eval x /
        ((weierstrass_rational_function_3 ι l L β hβ h_loc_21710).denom * compatible_differential_systems ι l L β hβ).eval x) y'),
      period_lattice_endomorphism ι l L hf β hβ h_loc_21710 (.some x y h) = .some _ _ h' := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, hsurj⟩ := weierstrass_map_additive (ι l) L hf
  set L' := fundamental_period_pair L β hβ with hL'
  have h_le_2234 := lattice_le_of_mul_mem L β hβ h_loc_21710
  have := marked_period_kernel_criterion (ι l) L L' log_height_add_le_of_finrank_le exists_det_difference_representation h_le_2234
  set ConjugatePeriodLattice := period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)) with h_mem_990
  have h_loc_1261 := marked_point_mem_range ι l L hf β hβ h_loc_21710
  rw [eval_mul] at hb
  obtain ⟨hdx, hne_103⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨h1, e1⟩ := map_affine_points_some ι l x y h
  obtain ⟨z, hz⟩ := hsurj (map_affine_points ι l (.some x y h))
  have h_mem_2075 : z ∉ L.lattice := by
    intro hm
    rw [(exists_det_difference_representation z).mpr hm, e1] at hz
    cases hz
  obtain ⟨h_loc_21736, h_loc_19995⟩ := weierstrass_marked_value_relation (ι l) L exists_det_difference_representation z h_mem_2075
  have hxz : shifted_weierstrass_value L (exists_adjoin_generator_smul_sq (ι l)) z = ι x := by
    have := hz; rw [e1, h_loc_19995] at this; simp only [Point.some.injEq] at this; exact this.1
  have h_loc_20203 : z ∉ L'.lattice := by
    intro hm
    apply hne_103
    rw [compatible_differential_systems, eval_prod]
    apply Finset.prod_eq_zero (i := Point.some x y h)
    · rw [mem_affine_subgroup_finset]
      refine ⟨?_, fun h0 => by cases h0⟩
      show map_affine_points ι l (.some x y h) ∈ ConjugatePeriodLattice
      rw [← hz]; exact (mem_period_kernel_iff_1 (ι l) L L' log_height_add_le_of_finrank_le _).mpr ⟨z, hm, rfl⟩
    · simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have h_loc_10657 : β * z ∉ L.lattice := fun hm => h_loc_20203 ((mem_scaled_lattice_iff L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := weierstrass_marked_value_relation (ι l) L exists_det_difference_representation (β * z) h_loc_10657
  have hspec := comparison_map_affine_compatibility ι l L hf β hβ h_loc_21710 (.some x y h)
  rw [← hz, period_pair_mul, e2] at hspec
  have hlo_102 : ∀ T ∈ (finite_of_finite_affine_subgroup l (marked_point_subgroup ι l L β hβ)).toFinset,
      x - algebraMap (AlgebraicClosure K) (AlgebraicClosure K) (definable_exists_of_reindexing T) ≠ 0 := by
    rw [compatible_differential_systems, eval_prod, Finset.prod_ne_zero_iff] at hne_103
    intro T hT
    have := hne_103 T hT
    simpa using this
  have h_mem_1431 := lattice_translation_identity l (marked_point_subgroup ι l L β hβ) x hlo_102
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_mem_1431
  have h_loc_9898 := h_mem_1431.eval_binary_homogeneous_form.1
  obtain ⟨p, q, hq, h_loc_5661, wed_100, -⟩ := h_mem_1431
  have tan_101 : q ≠ 0 := by rintro rfl; simp at hq
  set h_loc_7685 := algebraic_closure_element ι L β h_loc_21710 with h_le_3678
  have h_loc_14595 : weierstrass_rational_function_3 ι l L β hβ h_loc_21710 = algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K))
      (C (h_loc_7685⁻¹ ^ 2) * (p + C (exists_adjoin_generator_smul_sq l / 3) * q) - C (exists_adjoin_generator_smul_sq l / 3) * q) /
        algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K)) q := by
    rw [weierstrass_rational_function_3, h_loc_5661]
    have := rat_func_map_ne_zero tan_101
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have h_loc_16249 := eval_ratfunc_div (RingHom.id (AlgebraicClosure K)) x
    (C (h_loc_7685⁻¹ ^ 2) * (p + C (exists_adjoin_generator_smul_sq l / 3) * q) - C (exists_adjoin_generator_smul_sq l / 3) * q) q hq
  rw [← h_loc_14595] at h_loc_16249
  have hab : ((weierstrass_rational_function_3 ι l L β hβ h_loc_21710).num * compatible_differential_systems ι l L β hβ).eval x /
      ((weierstrass_rational_function_3 ι l L β hβ h_loc_21710).denom * compatible_differential_systems ι l L β hβ).eval x = h_loc_7685⁻¹ ^ 2 *
        (RatFunc.eval (RingHom.id _) x (residue_matrix_condition_6.V.complex_vector_action l (marked_point_subgroup ι l L β hβ)) + exists_adjoin_generator_smul_sq l / 3) - exists_adjoin_generator_smul_sq l / 3 := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ hne_103]
    have spe_100 : RatFunc.eval (RingHom.id _) x (weierstrass_rational_function_3 ι l L β hβ h_loc_21710) =
        (weierstrass_rational_function_3 ι l L β hβ h_loc_21710).num.eval x / (weierstrass_rational_function_3 ι l L β hβ h_loc_21710).denom.eval x := rfl
    rw [← spe_100, h_loc_16249, h_loc_9898, wed_100]
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at hq ⊢
    field_simp
  have hSC : ∀ T ∈ ConjugatePeriodLattice, point_of_period_pair L (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)) z ≠ residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep (ι l) ℂ T := by
    intro T hT he
    rw [adic_pushout_point_eq_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_period_kernel_iff_1 (ι l) L L' log_height_add_le_of_finrank_le T).mp hT
    have := (marked_period_lattice_kernel (ι l) L log_height_add_le_of_finrank_le exists_det_difference_representation z w).mp he
    exact h_loc_20203 (by have h3 := L'.lattice.add_mem (h_le_2234 this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, h_loc_7217⟩ := nonzero_of_avoids_subgroup (ι l) ConjugatePeriodLattice (point_of_period_pair L (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)) z) hSC
  have h_loc_21668 := lattice_translation_identity (ι l) ConjugatePeriodLattice (definable_exists_of_reindexing (point_of_period_pair L (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)) z)) (fun T hT => (h_loc_7217 T hT).1)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_loc_21668
  have h_loc_22423 := h_loc_21668.eval_binary_homogeneous_form.1
  have ha := (weierstrass_rational_condition (ι l) L L' hf h_le_2234).2 z h_loc_20203
  rw [← (period_point_remainder (ι l) L exists_det_difference_representation z h_mem_2075).1, h_loc_22423] at ha
  rw [(period_point_remainder (ι l) L exists_det_difference_representation z h_mem_2075).1, hxz] at ha
  rw [period_endomorphism_descent ι l L β hβ h_loc_1261] at ha
  simp only [map_affine_points_commutes, relation_map_eq_comp, eval_map_parameter] at ha
  have h_loc_8422 : shifted_weierstrass_value L (exists_adjoin_generator_smul_sq (ι l)) (β * z) = ι (h_loc_7685⁻¹ ^ 2 *
      (RatFunc.eval (RingHom.id _) x (residue_matrix_condition_6.V.complex_vector_action l (marked_point_subgroup ι l L β hβ)) + exists_adjoin_generator_smul_sq l / 3) - exists_adjoin_generator_smul_sq l / 3) := by
    rw [h_loc_9898]
    simp only [map_sub, map_mul, map_add, map_pow, map_inv₀, map_div₀, map_sum, map_ofNat]
    rw [h_le_3678, embedding_apply_lift ι L β h_loc_21710]
    have finite_prime_condition_of_max_valuation_diff : ι (exists_adjoin_generator_smul_sq l) = exists_adjoin_generator_smul_sq (ι l) := by simp [exists_adjoin_generator_smul_sq]
    rw [finite_prime_condition_of_max_valuation_diff]
    simp only [shifted_weierstrass_value]
    rw [weierstrass_p_mul L β hβ z, ← hL']
    rw [show PeriodPair.weierstrassP L' z = (PeriodPair.weierstrassP L' z - exists_adjoin_generator_smul_sq (ι l) / 3) + exists_adjoin_generator_smul_sq (ι l) / 3
      by ring, ha]
    try ring
  rcases hQ : period_lattice_endomorphism ι l L hf β hβ h_loc_21710 (.some x y h) with _ | ⟨x₀, y₀, h₀⟩
  · rw [hQ] at hspec
    change map_affine_points ι l 0 = _ at hspec
    rw [map_zero] at hspec
    cases hspec
  · rw [hQ] at hspec
    obtain ⟨h₀', e₀⟩ := map_affine_points_some ι l x₀ y₀ h₀
    rw [e₀] at hspec
    simp only [Point.some.injEq] at hspec
    have hx0 : x₀ = ((weierstrass_rational_function_3 ι l L β hβ h_loc_21710).num * compatible_differential_systems ι l L β hβ).eval x /
        ((weierstrass_rational_function_3 ι l L β hβ h_loc_21710).denom * compatible_differential_systems ι l L β hβ).eval x := by
      apply ι.injective
      rw [hspec.1, h_loc_8422, hab]
    subst hx0
    exact ⟨y₀, h₀, rfl⟩

theorem exists_point_map_ne_nsmul (h_loc_13390 : ∀ n : ℤ, β ≠ n) (n : ℤ) :
    ∃ P, period_lattice_endomorphism ι l L hf β hβ h_loc_21710 P ≠ n • P := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, hsurj⟩ := weierstrass_map_additive (ι l) L hf
  have hm1 : (β - n) * L.ω₁ ∈ L.lattice := by
    rw [sub_mul]
    refine sub_mem (h_loc_21710 _ L.ω₁_mem_lattice) ?_
    rw [← zsmul_eq_mul]; exact L.lattice.smul_mem n L.ω₁_mem_lattice
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hm1
  have h_loc_2765 : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    rcases mul_eq_zero.mp hab.symm with h | h
    · exact h_loc_13390 n (by linear_combination h)
    · exact period_pair_fst_ne_zero L h
  set p : ℕ := a.natAbs + b.natAbs + 1 with hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  set w := L.ω₁ / p with hw
  have h_le_1649 : (β - n) * w ∉ L.lattice := by
    intro hm
    obtain ⟨a', b', h'⟩ := PeriodPair.mem_lattice.mp hm
    have e : ((a - p * a' : ℤ) : ℂ) * L.ω₁ + ((b - p * b' : ℤ) : ℂ) * L.ω₂ = 0 := by
      have : (p : ℂ) * ((β - n) * w) = (β - n) * L.ω₁ := by rw [hw]; field_simp
      push_cast
      linear_combination hab - this - (p : ℂ) * h'
    obtain ⟨complex_linear_part_basis, antilinear_part_eq⟩ := period_integer_relation_trivial L _ _ e
    have ha : a.natAbs = p * a'.natAbs := by
      rw [show a = p * a' by omega, Int.natAbs_mul]; simp
    have hb : b.natAbs = p * b'.natAbs := by
      rw [show b = p * b' by omega, Int.natAbs_mul]; simp
    have ha' : a'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ a.natAbs := ha ▸ h1
      have h3 : a.natAbs < p := by rw [hp]; omega
      omega
    have hb' : b'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ b.natAbs := hb ▸ h1
      have h3 : b.natAbs < p := by rw [hp]; omega
      omega
    apply h_loc_2765
    exact ⟨Int.natAbs_eq_zero.mp (by rw [ha, ha', mul_zero]),
      Int.natAbs_eq_zero.mp (by rw [hb, hb', mul_zero])⟩
  have h_loc_20120 : p • point_of_period_pair L (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)) w = 0 := by
    have := map_nsmul (marked_curve_uniformization (ι l) L log_height_add_le_of_finrank_le) p w
    simp only [marked_curve_uniformization, AddMonoidHom.mk'_apply] at this
    rw [← this, nsmul_eq_mul, hw, mul_div_cancel₀ _ hp0]
    exact (exists_det_difference_representation _).mpr L.ω₁_mem_lattice
  have h_loc_11950 : addOrderOf (point_of_period_pair L (exists_adjoin_generator_smul_sq (ι l)) (MarkedLabel (ι l)) w) ≠ 0 :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, by omega, h_loc_20120⟩).addOrderOf_pos.ne'
  obtain ⟨ArithmeticAnalyticParametrization, hPK⟩ := torsion_point_mem_range ι l _ h_loc_11950
  refine ⟨ArithmeticAnalyticParametrization, fun heq => h_le_1649 ?_⟩
  have h2 := congrArg (map_affine_points ι l) heq
  rw [comparison_map_affine_compatibility, hPK, map_zsmul, hPK, period_pair_mul] at h2
  have h3 := map_zsmul (marked_curve_uniformization (ι l) L log_height_add_le_of_finrank_le) n w
  simp only [marked_curve_uniformization, AddMonoidHom.mk'_apply] at h3
  rw [← h3, zsmul_eq_mul, marked_period_lattice_kernel (ι l) L log_height_add_le_of_finrank_le exists_det_difference_representation] at h2
  rw [sub_mul]; exact h2

end h_arg_14556

section h_arg_6650

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem exists_frame_of_nontrivial_level (l : AlgebraicClosure K)
    (IterateGrowthBounds : WeierstrassCurve.VariableChange (AlgebraicClosure K))
    (h_loc_14091 : IterateGrowthBounds • W.baseChange (AlgebraicClosure K) = MarkedLabel l) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) :
    ∃ fr : F.Frame W, fr.lam = l := by
  set u : AlgebraicClosure K := (IterateGrowthBounds.u : AlgebraicClosure K) with hu
  have hu0 : u ≠ 0 := IterateGrowthBounds.u.ne_zero
  set r := IterateGrowthBounds.r with hr
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  have E2 := congrArg WeierstrassCurve.b₂ h_loc_14091
  have finitary_prime_condition := congrArg WeierstrassCurve.b₄ h_loc_14091
  have E6 := congrArg WeierstrassCurve.b₆ h_loc_14091
  rw [WeierstrassCurve.variableChange_b₂] at E2
  rw [WeierstrassCurve.variableChange_b₄] at finitary_prime_condition
  rw [WeierstrassCurve.variableChange_b₆] at E6
  have backward_orbit_bound : (MarkedLabel l).b₂ = 4 * exists_adjoin_generator_smul_sq l := by simp [WeierstrassCurve.b₂, MarkedLabel]
  have h_loc_13484 : (MarkedLabel l).b₄ = 2 * l := by simp [WeierstrassCurve.b₄, MarkedLabel]
  have h_loc_22512 : (MarkedLabel l).b₆ = 0 := by simp [WeierstrassCurve.b₆, MarkedLabel]
  rw [backward_orbit_bound] at E2
  rw [h_loc_13484] at finitary_prime_condition
  rw [h_loc_22512] at E6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, Units.val_inv_eq_inv_val] at E2 finitary_prime_condition E6
  rw [← hu, ← hr, ← hφ] at E2 finitary_prime_condition E6
  have submodule_independence : φ W.b₂ = 4 * exists_adjoin_generator_smul_sq l * u ^ 2 - 12 * r := by
    field_simp at E2; linear_combination E2
  have finsupp_identity : φ W.b₄ = 2 * l * u ^ 4 - r * φ W.b₂ - 6 * r ^ 2 := by
    field_simp at finitary_prime_condition; linear_combination finitary_prime_condition
  have h_loc_13110 : φ W.b₆ = -(2 * r * φ W.b₄ + r ^ 2 * φ W.b₂ + 4 * r ^ 3) := by
    field_simp at E6; linear_combination E6
  have root : ∀ ρ : AlgebraicClosure K, ρ * (ρ - 1) * (ρ - l) = 0 →
      4 * (r + u ^ 2 * ρ) ^ 3 + φ W.b₂ * (r + u ^ 2 * ρ) ^ 2 + 2 * φ W.b₄ * (r + u ^ 2 * ρ) +
        φ W.b₆ = 0 := by
    intro ρ hρ
    rw [h_loc_13110, finsupp_identity, submodule_independence]
    simp only [exists_adjoin_generator_smul_sq]
    linear_combination (4 * u ^ 6) * hρ
  let e : Fin 3 → AlgebraicClosure K := ![r + u ^ 2 * 0, r + u ^ 2 * 1, r + u ^ 2 * l]
  have scaled_root_bound : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0 := by
    intro i
    simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow,
      aeval_C, aeval_X, map_ofNat]
    fin_cases i
    · exact root 0 (by ring)
    · exact root 1 (by ring)
    · exact root l (by ring)
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hij ⊢
    all_goals first
      | rfl
      | exact absurd (by linear_combination hij) hu2
      | exact absurd (by linear_combination -hij) hu2
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 hlo_200)
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 hlo_200)
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 (sub_ne_zero.mpr level_ne_one))
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 (sub_ne_zero.mpr level_ne_one))
  refine ⟨⟨e, u, scaled_root_bound, hinj, by simp [e]⟩, ?_⟩
  simp only [F.Frame.lam, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem affine_coordinate_nonvanishing_criterion (fr : F.Frame W)
    (ψ : (MarkedLabel fr.lam).toAffine.Point →+ (MarkedLabel fr.lam).toAffine.Point)
    (hn : ∀ n : ℤ, ∃ P, ψ P ≠ n • P) (a b : (AlgebraicClosure K)[X]) (analytic_polynomial_condition_of_special_linear : b ≠ 0)
    (hx : ∀ (x y : AlgebraicClosure K) (h : (MarkedLabel fr.lam).toAffine.Nonsingular x y), b.eval x ≠ 0 →
      ∃ (y' : AlgebraicClosure K) (h' : (MarkedLabel fr.lam).toAffine.Nonsingular (a.eval x / b.eval x) y'),
        ψ (.some x y h) = .some _ _ h') : weierstrass_curve_condition_2 W := by
  obtain ⟨hns, log_height_add_le_of_finrank_le, hbij⟩ := residue_matrix_condition_6.C.weierstrass_modular_condition_2 K W fr
  set e := AddEquiv.ofBijective (AddMonoidHom.mk' fr.field_range_le_of_ratios_generate log_height_add_le_of_finrank_le) hbij with he
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
      e (.some x y h) = .some (fr.X x) (fr.Y x y) (hns x y h) := by
    intro x y h
    change fr.field_range_le_of_ratios_generate (.some x y h) = _
    classical
    show (if h' : (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (MarkedLabel fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (hns x y h)]
  have hom : fr.exists_integral_adjoint_separator ≠ 0 := by
    rw [F.Frame.exists_integral_adjoint_separator]; exact residue_matrix_condition_6.C.WeierstrassPolynomial_2.frame_difference_ne_zero_1 fr
  set σ : (AlgebraicClosure K)[X] := C fr.exists_integral_adjoint_separator⁻¹ * (X - C (fr.e 0)) with hσ
  have h_loc_12867 : ∀ x, σ.eval x = fr.X x := by
    intro x; simp only [hσ, eval_mul, eval_C, eval_sub, eval_X, F.Frame.X]; ring
  refine ⟨e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom), ?_, ?_⟩
  · intro n
    obtain ⟨P, hP⟩ := hn n
    refine ⟨e.symm P, fun h => hP ?_⟩
    have := congrArg e h
    simpa [map_zsmul] using this
  · refine ⟨C fr.exists_integral_adjoint_separator * a.comp σ + C (fr.e 0) * b.comp σ, b.comp σ, ?_, ?_⟩
    · intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h0 | ⟨-, h0⟩
      · exact analytic_polynomial_condition_of_special_linear h0
      · have := congrArg natDegree h0
        rw [hσ, natDegree_C, natDegree_C_mul (inv_ne_zero hom), natDegree_X_sub_C] at this
        exact one_ne_zero this
    · intro x y h hbx
      rw [eval_comp, h_loc_12867] at hbx
      obtain ⟨y', h', hψ⟩ := hx (fr.X x) (fr.Y x y) (hns x y h) hbx
      set Q := e.symm (.some _ _ h') with hQ
      have h_loc_117 : e Q = .some _ _ h' := by rw [hQ, AddEquiv.apply_symm_apply]
      have hφ : (e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom)) (.some x y h) = Q := by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, exists_ad_nilpotent_eigenvector_of_row_pairings, hψ, hQ]
      rw [hφ]
      rcases h_loc_969 : Q with _ | ⟨x₀, y₀, h₀⟩
      · rw [h_loc_969] at h_loc_117
        change e 0 = _ at h_loc_117
        rw [map_zero] at h_loc_117
        cases h_loc_117
      · rw [h_loc_969, exists_ad_nilpotent_eigenvector_of_row_pairings] at h_loc_117
        simp only [Point.some.injEq] at h_loc_117
        have hx0 : x₀ = (C fr.exists_integral_adjoint_separator * a.comp σ + C (fr.e 0) * b.comp σ).eval x / (b.comp σ).eval x := by
          rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_comp, h_loc_12867]
          have h_loc_24386 : x₀ = fr.exists_integral_adjoint_separator * fr.X x₀ + fr.e 0 := by
            unfold F.Frame.X; field_simp; ring
          rw [h_loc_24386, h_loc_117.1]
          field_simp
        subst hx0
        exact ⟨y₀, h₀, rfl⟩

end h_arg_6650

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

theorem weierstrass_polynomial_expansion : residue_matrix_condition_6.WeierstrassPolynomials_1.U.has_weierstrass_expansion := by
  intro K _ _ W _ l h_loc_1720 ι L hf β h_loc_21710 h_loc_13390
  obtain ⟨IterateGrowthBounds, h_loc_14091⟩ := h_loc_1720
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := weierstrass_map_additive (ι l) L hf
  obtain ⟨hlo_200, level_ne_one⟩ := period_pair_kernel_criterion (ι l) L log_height_add_le_of_finrank_le exists_det_difference_representation
  have h_le_8110 : l ≠ 0 := fun h => hlo_200 (by rw [h, map_zero])
  have h_le_5284 : l ≠ 1 := fun h => level_ne_one (by rw [h, map_one])
  obtain ⟨fr, hfr⟩ := exists_frame_of_nontrivial_level W l IterateGrowthBounds h_loc_14091 h_le_8110 h_le_5284
  subst hfr
  have hβ : β ≠ 0 := by have := h_loc_13390 0; simpa using this
  have := finite_weierstrass_fiber ι fr.lam L hf β hβ h_loc_21710
  refine affine_coordinate_nonvanishing_criterion W fr (period_lattice_endomorphism ι fr.lam L hf β hβ h_loc_21710)
    (exists_point_map_ne_nsmul ι fr.lam L hf β hβ h_loc_21710 h_loc_13390)
    ((weierstrass_rational_function_3 ι fr.lam L β hβ h_loc_21710).num * compatible_differential_systems ι fr.lam L β hβ)
    ((weierstrass_rational_function_3 ι fr.lam L β hβ h_loc_21710).denom * compatible_differential_systems ι fr.lam L β hβ) ?_
    (exists_lift_of_nonvanishing_eval ι fr.lam L hf β hβ h_loc_21710)
  exact mul_ne_zero (RatFunc.denom_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _))

end residue_matrix_condition_6.WeierstrassPolynomials_1
