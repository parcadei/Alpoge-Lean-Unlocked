module
public import P.Value_M67789
public import P.LocalFactorCongruence_M51870
public import P.ExistsBallDifferentiableScaledChart_M21397
public import P.MonicMapSubX_M48354

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

abbrev genus_dimension (g : ℕ) : ℕ := 8 * (8 * g - 8) ^ 4

abbrev FiniteSetWithZeroAndFinset (g d : ℕ) : Type := Fin 3 → Fin (dimension_degree_bound g d) → Fin (genus_dimension g + 1)

def ApproximateRootTranslations.finite_ball_tower_compatibility {g d : ℕ} (X : ApproximateRootTranslations g d) (e : Fin (dimension_degree_bound g d) → X.K) {l : HeightOneSpectrum (𝓞 X.F)}
    (r : LocalFieldTower X.K X.exists_seq_lift_with_algebraic_extension X.L l) (la la' : FiniteSetWithZeroAndFinset g d) : Prop :=
  ∃ (e' : Fin (dimension_degree_bound g d) → r.carrier_1) (G G' : r.constant_field[X][Y]),
    (∀ a, e' a = r.reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (e a / rat_func_derivation X.F X.x r.coord ^ 4))) ∧
    SmoothPlanePresentation (((4 : ℕ) : ℤ) • relative_derivation_at r.constant_field (r.reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L r.coord)))
      (monomial_triple e' la) G ∧
    SmoothPlanePresentation (((4 : ℕ) : ℤ) • relative_derivation_at r.constant_field (r.reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L r.coord)))
      (monomial_triple e' la') G' ∧
    ∀ P : PadicComplexValuation r.constant_field r.carrier_1,
      (P.1 (triple_invariant (monomial_triple e' la)) ≤ 1 ∧ P.1 (aeval (triple_invariant (monomial_triple e' la)) (outer_coeff (8 * g - 8) G)) = 1) ∨
        iterated_derivative_bound (triple_invariant (monomial_triple e' la')) (ternary_expression (monomial_triple e' la')) G' P

variable {s : WeightedBasisData} {d : ℕ}

structure LocalPolynomialData (la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d) (X : ApproximateRootTranslations s.σ.g d) (e : Fin (dimension_degree_bound s.σ.g d) → X.K) where
  G : s.σ.Γ → X.F[X][Y]
  π : X.F[X]
  a : Fin s.β.r → X.F
  pair : HeightOneSpectrum (𝓞 X.F) → s.σ.Γ × s.σ.Γ
  smooth_coordinates_of_affine_open : ∀ c, X.labelled_polynomial_condition e (la c) (G c)
  covers : X.field_coordinate_relations e (la (s.σ.base 0)) (la (s.σ.base 1)) (G (s.σ.base 0)) (G (s.σ.base 1))
  simple : ∀ P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L,
    P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (monomial_triple e (la s.σ.subfield_degree_condition_holds_1) 0)) + X.polarization_single_add_sub P ≤ 1
  monic : coeff_eq_one_and_nat_degree_le s.β.d π
  two_le : 2 ≤ s.β.r
  injective : Function.Injective a
  branch : ∀ t : X.L, t = algebraMap X.K X.L (aeval (triple_invariant (monomial_triple e (la s.σ.subfield_degree_condition_holds_1))) π) →
    ∀ P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L, P.1 (algebraMap X.K X.L (triple_invariant (monomial_triple e (la s.σ.subfield_degree_condition_holds_1)))) ≤ 1 →
      (∀ i, P.ev t ≠ algebraMap X.F X.exists_seq_lift_with_algebraic_extension (a i)) → P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap X.exists_seq_lift_with_algebraic_extension X.L (P.ev t)) = 1
  exists_integral_tuple_of_valuation_bound : ∀ l (hl : l ∉ X.S), X.finite_ball_tower_compatibility e (X.place l hl) (la (pair l).1) (la (pair l).2)

private theorem ApproximateRootTranslations.rat_func_derivation_reciprocal_1 {g d : ℕ} (X : ApproximateRootTranslations g d) {T : X.K} (hT : Transcendental X.F T) :
    rat_func_derivation X.F T X.x * rat_func_derivation X.F X.x T = 1 := by
  apply (algebraMap X.K X.L).injective
  have hTs := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L hT
  have h := rat_func_derivation_chain_rule hTs (algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L X.transcendental) (algebraMap X.K X.L T)
  rw [rat_func_derivation_self_1 hTs] at h
  rw [map_mul, map_one, map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L hT, map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L X.transcendental]
  exact h.symm

private theorem indexed_polynomial_ne_zero_1 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (r : admissible_support_index ι → F)
    (v : polynomial_index_space ι) : polynomial_of_indexed_coefficients r v ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  unfold FramePoleData.indexed_coefficient_poly
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    have h0 := congrArg (fun p => coeff p 0) h
    simp at h0

def WeightedBasisData.j_invariant_height_bound (s : WeightedBasisData) : ℕ := s.σ.eight_times_genus_sub_one ^ 2 + s.β.r

def WeightedBasisData.unimodular_tuple_pair_height_weight (s : WeightedBasisData) : ℕ :=
  Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ * ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound)

namespace LocalPolynomialData

variable {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d} {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e)

abbrev x_coord (_C : LocalPolynomialData la X e) (c : s.σ.Γ) : X.K := triple_invariant (monomial_triple e (la c))

abbrev affine_y (_C : LocalPolynomialData la X e) (c : s.σ.Γ) : X.K := ternary_expression (monomial_triple e (la c))

abbrev regular_away_from_pole_criterion (c : s.σ.Γ) : X.K := aevalAeval (C.x_coord c) (C.affine_y c) (derivative (C.G c))

def normalized_coordinate_value : s.polynomial_family_index_1 → X.K
  | .inl c => C.x_coord c
  | .inr v => (aeval (C.x_coord s.σ.subfield_degree_condition_holds_1) C.π - algebraMap X.F X.K (C.a v.1.2.1)) /
      algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1)

def frame_pole_value : s.polynomial_family_index_1 → X.K
  | .inl c => C.regular_away_from_pole_criterion c ^ s.σ.eight_times_genus_sub_one
  | .inr v => aeval (C.normalized_coordinate_value (.inr v)) (polynomial_of_indexed_coefficients (FramePoleData.cross_ratio C.a) v)

private theorem genus_factor_pos : 0 < s.σ.eight_times_genus_sub_one := by
  have := s.σ.two_le
  unfold ValuativeRankOneBounds.eight_times_genus_sub_one
  omega

private theorem degree_condition_coordinate (c : s.σ.Γ) : coeff_eq_one_and_nat_degree_le s.σ.eight_times_genus_sub_one (C.G c) := by
  have e : (C.G c).natDegree = s.σ.eight_times_genus_sub_one := (C.smooth_coordinates_of_affine_open c).nat_degree_eq s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition.monic.coeff_natDegree

private theorem map_coordinate_sub_ne_zero (v : polynomial_index_space (Fin s.β.r)) :
    algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1) ≠ 0 :=
  (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne v.2.1.symm))

private theorem edge_coordinate_polynomial (v : polynomial_index_space (Fin s.β.r)) : aeval (C.x_coord s.σ.subfield_degree_condition_holds_1) C.π =
    aeval (C.normalized_coordinate_value (.inr v)) (Polynomial.C (C.a v.1.2.2 - C.a v.1.2.1) * Polynomial.X + Polynomial.C (C.a v.1.2.1)) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  simp only [normalized_coordinate_value]
  rw [mul_div_cancel₀ _ (C.map_coordinate_sub_ne_zero v), sub_add_cancel]

private theorem mem_adjoin_projected_coordinate (v : polynomial_index_space (Fin s.β.r)) :
    X.F⟮C.normalized_coordinate_value (.inr v)⟯ = X.F⟮aeval (C.x_coord s.σ.subfield_degree_condition_holds_1) C.π⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · simp only [normalized_coordinate_value]
    exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  · rw [C.edge_coordinate_polynomial v, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _)

theorem normalized_coordinate_transcendental (η : s.polynomial_family_index_1) : Transcendental X.F (C.normalized_coordinate_value η) := by
  cases η with
  | inl c => exact (C.smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition.transcendental
  | inr v =>
    have H := (C.smooth_coordinates_of_affine_open s.σ.subfield_degree_condition_holds_1).coordinate_data_of_field_condition.transcendental_aeval_of_positive_degree s.β.d_pos C.monic
    rw [C.edge_coordinate_polynomial v] at H
    exact (transcendental_aeval_iff.1 H).1

theorem finrank_normalized_coordinate (η : s.polynomial_family_index_1) : finrank X.F⟮C.normalized_coordinate_value η⟯ X.K = s.σ.eight_times_genus_sub_one * s.polynomial_index_degree η := by
  cases η with
  | inl c =>
    change finrank X.F⟮C.x_coord c⟯ X.K = s.σ.eight_times_genus_sub_one * 1
    rw [mul_one, ← (C.smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition.natDegree_eq]
    exact (C.smooth_coordinates_of_affine_open c).nat_degree_eq s.σ.two_le
  | inr v =>
    change finrank X.F⟮C.normalized_coordinate_value (.inr v)⟯ X.K = s.σ.eight_times_genus_sub_one * s.β.d
    rw [C.mem_adjoin_projected_coordinate v]
    exact (C.smooth_coordinates_of_affine_open s.σ.subfield_degree_condition_holds_1).coordinate_data_of_field_condition.finrank_over_polynomial_value (C.degree_condition_coordinate _) genus_factor_pos s.β.d_pos C.monic

theorem finite_dimensional_normalized_coordinate (η : s.polynomial_family_index_1) : FiniteDimensional X.F⟮C.normalized_coordinate_value η⟯ X.K := by
  have hd : 0 < s.polynomial_index_degree η := by cases η <;> simp [WeightedBasisData.polynomial_index_degree, s.β.d_pos]
  exact Module.finite_of_finrank_pos (by rw [C.finrank_normalized_coordinate]; exact Nat.mul_pos genus_factor_pos hd)

theorem frame_pole_value_ne_zero (η : s.polynomial_family_index_1) : C.frame_pole_value η ≠ 0 := by
  cases η with
  | inl c => exact pow_ne_zero _ (C.smooth_coordinates_of_affine_open c).local_factor_congruence.2.1
  | inr v => exact fun h => C.normalized_coordinate_transcendental (.inr v) ⟨_, indexed_polynomial_ne_zero_1 _ v, h⟩

theorem normalized_derivation_mul_eq_one (η : s.polynomial_family_index_1) :
    rat_func_derivation X.F (C.normalized_coordinate_value η) X.x ≠ 0 ∧ rat_func_derivation X.F (C.normalized_coordinate_value η) X.x * rat_func_derivation X.F X.x (C.normalized_coordinate_value η) = 1 := by
  have h := X.rat_func_derivation_reciprocal_1 (C.normalized_coordinate_transcendental η)
  exact ⟨left_ne_zero_of_mul_eq_one h, h⟩

def valuation_comparison_of_linear_forms (η : s.polynomial_family_index_1) : Frame X.F X.K where
  T := C.normalized_coordinate_value η
  μ := C.frame_pole_value η * rat_func_derivation X.F (C.normalized_coordinate_value η) X.x
  transcendental := C.normalized_coordinate_transcendental η
  finite := C.finite_dimensional_normalized_coordinate η
  mu_ne_zero_1 := mul_ne_zero (C.frame_pole_value_ne_zero η) (C.normalized_derivation_mul_eq_one η).1

def prime_support_indices (l : HeightOneSpectrum (𝓞 X.F)) : Set (admissible_support_index (Fin s.β.r)) :=
  FramePoleData.absolute_value_quadruples (FinitePlace.mk l).1 C.a 1

def infinite_place_support (v : InfinitePlace X.F) : Set (admissible_support_index (Fin s.β.r)) :=
  FramePoleData.absolute_value_quadruples v.1 C.a (Fintype.card (Fin s.β.r) + 1)

def support_index_locus (Q : Set (admissible_support_index (Fin s.β.r))) : Set s.polynomial_family_index_1 := Sum.inr '' {v | admissible_polynomial_support Q v}

theorem finite_place_frame_bound_1 (hT : FramePoleHypotheses) (l : HeightOneSpectrum (𝓞 X.F)) (i : Fin s.β.r) :
    FramePoleData.SublatticeShiftAndTailConditions (C.prime_support_indices l) Finset.univ i := by
  have hna : IsNonarchimedean (FinitePlace.mk l).1 := fun x y => by
    simpa [FinitePlace.coe_apply] using (FinitePlace.mk l).add_le x y
  exact hT.finite_abs_value_bound (Fin s.β.r) X.F _ C.a C.injective hna i

theorem infinite_place_frame_bound (hT : FramePoleHypotheses) (v : InfinitePlace X.F) (i : Fin s.β.r) :
    FramePoleData.SublatticeShiftAndTailConditions (C.infinite_place_support v) Finset.univ i :=
  hT.finite_abs_value_condition_1 (Fin s.β.r) X.F v.1 C.a C.injective i

open Classical in
def presentation_relation (hT : FramePoleHypotheses) : LocalFrameFamily X.F X.K s.polynomial_family_index_1 where
  frame := C.valuation_comparison_of_linear_forms
  number_field_extension_identity l := if l ∈ X.S then support_index_locus (C.prime_support_indices l) else {.inl (C.pair l).1}
  dedekind_extension_identity v := support_index_locus (C.infinite_place_support v)
  fibers_nonempty l := by
    split_ifs
    · obtain ⟨v, wed_100⟩ := exists_pole_witness (C.finite_place_frame_bound_1 hT l ⟨0, by have := C.two_le; omega⟩)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
      exact ⟨_, v, wed_100, rfl⟩
    · exact Set.singleton_nonempty _
  fiber_nonempty_1 v := by
    obtain ⟨w, hw⟩ := exists_pole_witness (C.infinite_place_frame_bound hT v ⟨0, by have := C.two_le; omega⟩)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
    exact ⟨_, w, hw, rfl⟩

def transformed_coordinate_bound (f : chart_finite_index s.σ.g → X.K) (η : s.polynomial_family_index_1) : dimension_indexed_polynomial_indices s.σ.g → X.K
  | .inl i => (C.valuation_comparison_of_linear_forms η).triv i.1.1 (f i)
  | .inr true => C.frame_pole_value η
  | .inr false => C.affine_y (s.standard_chart η)

structure GaloisRestrictionWitness (f : chart_finite_index s.σ.g → X.K) (b : BranchCoordinateData s X.F) : Prop where
  polynomial_condition_of_genus_bound : b.IsNormalizedClassScaling
  exists_local_hypersurface_presentation : ∀ c, b.exists_local_hypersurface_presentation c = C.G c
  poly : PolynomialDegreeParameters.finite_family_polynomial b.branch = C.π
  value : b.value_1 = C.a
  auxiliary_variable_polynomial_transform : ∀ c i, aevalAeval (C.x_coord c) (C.affine_y c) (b.auxiliary_variable_polynomial_transform c (s.basis i)) * rat_func_derivation X.F X.x (C.x_coord c) ^ i.1.1 =
    f i * C.regular_away_from_pole_criterion c ^ (i.1.1 * s.σ.eight_times_genus_sub_one)
  exists_chart_for_parameter_fiber : ∃ t : X.F, t ≠ 0 ∧ ∀ c c' j,
    aevalAeval (C.x_coord c) (C.affine_y c) (b.auxiliary_variable_polynomial_transform c (s.σ.s c' j)) * rat_func_derivation X.F X.x (C.x_coord c) ^ 4 =
      t • monomial_triple e (la c') j * C.regular_away_from_pole_criterion c ^ (4 * s.σ.eight_times_genus_sub_one)

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
