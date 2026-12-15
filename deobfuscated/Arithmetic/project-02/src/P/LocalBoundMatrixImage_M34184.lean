import P.ExistsBihomogeneousCoordinates_M21824

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor
open ValuedFieldSums

namespace FunctionFieldScheme

theorem exists_finite_generators_affine_image {X : Scheme.{0}} (b : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType b] (O : X.Opens) (h : IsAffineOpen O)
    {L : Type} [Field L] (ρ : Γ(X, O) →+* L) : ∃ s : Finset Γ(X, O), ∀ C : Subring L, (∀ q : ℚ, (q : L) ∈ C) →
      (∀ x ∈ s, ρ x ∈ C) → ∀ x, ρ x ∈ C := by
  have f : (b.appLE ⊤ O le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType b inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨O, h⟩ le_top
  let _ := (b.appLE ⊤ O le_top).hom.toAlgebra
  obtain ⟨s, hs⟩ := f.out
  refine ⟨s, fun C hq hC x => ?_⟩
  have hx : x ∈ Algebra.adjoin Γ(Spec (.of ℚ), ⊤) (s : Set Γ(X, O)) := hs.ge trivial
  induction hx using Algebra.adjoin_induction with
  | mem x m => exact hC x m
  | algebraMap r =>
    obtain ⟨q, rfl⟩ := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective r
    have := eq_ratCast ((ρ.comp (algebraMap Γ(Spec (.of ℚ), ⊤) Γ(X, O))).comp
      (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.toRingHom) q
    exact (show ρ _ = _ from this) ▸ hq q
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q

def local_bound_matrix_image {K L : Type} [Field K] [Field L] [Algebra K L] (d : Derivation K L L) : Subring L where
  carrier := {x | d x = 0}
  mul_mem' p q := by simp_all
  one_mem' := by simp
  add_mem' p q := by simp_all
  zero_mem' := by simp
  neg_mem' p := by simp_all

end FunctionFieldScheme

theorem valuation_bounds_of_extension (h : LogarithmicValuationHypotheses) : valuation_coefficient_bound := by
  classical
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.general_position K L Φ d S
  obtain ⟨y, n⟩ := exists_balanced_affine_rescaling S hU
  obtain ⟨T, affine_combination_mem_target, h_loc_15320⟩ := (g y n.1).2.2.2
  have co := (exists_bihomogeneous_coordinates Φ.toEtaleMarkedSchemeFamily).2.1
  have ul := bound_index.witt_integrality Φ.X
  have ev : ∀ᶠ z in nhds y, is_unit_at z (Φ.log_abs_eq_neg_weight_mul_ord y / Φ.log_abs_eq_neg_weight_mul_ord z) ∧ ∀ f ∈ T, f ∈ localRing_1 z :=
    (co y).and ((eventually_all_finset T).2 fun f m => (ul.1 f).1.mem_nhds (affine_combination_mem_target f m))
  obtain ⟨_, ⟨O, vanishing_of_homogeneous_saturation, rfl⟩, self_adjoint_lie_projection_option, sub⟩ := Φ.X.isBasis_affineOpens.mem_nhds_iff.1 ev
  have valuation_matrix_structure : genericPoint Φ.X ∈ O := ((genericPoint_spec Φ.X).specializes (Set.mem_univ _)).mem_open O.2 self_adjoint_lie_projection_option
  have mem_valuation_subring := n.1.mem_open O.2 self_adjoint_lie_projection_option
  obtain ⟨ρ, hρ⟩ := hom O valuation_matrix_structure mem_valuation_subring
  obtain ⟨s, hs⟩ := FunctionFieldScheme.exists_finite_generators_affine_image (Φ.π ≫ Φ.b) O vanishing_of_homogeneous_saturation ρ
  obtain ⟨-, sec, fr⟩ := bound_index.sections' ℚ Φ.X (Φ.π ≫ Φ.b) O valuation_matrix_structure
  have reg := fun a z m => (ul.2.2 O valuation_matrix_structure a z m).1
  refine ⟨s.image ρ, γ y, ?_, ?_, fun U' r m => ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    exact normalized_relation_descent (n.2 _ (reg a y self_adjoint_lie_projection_option)) (hρ a)
  · by_contra! z
    have all : ∀ a, d (ρ a) = 0 := hs (FunctionFieldScheme.local_bound_matrix_image d) (fun q => by
      rw [← map_ratCast (algebraMap K L)]; exact d.map_algebraMap _) fun x m => z _ (Finset.mem_image_of_mem _ m)
    obtain ⟨f, matrix_coordinate_polynomial_of_nondegenerate, e, sl, valuation_eq_of_uniformization⟩ := exists_projector_unit S
    obtain ⟨f', hf⟩ := ex matrix_coordinate_polynomial_of_nondegenerate
    obtain ⟨e', he⟩ := ex valuation_eq_of_uniformization.2.1
    obtain ⟨_, ⟨_, a, rfl⟩, a0, definable_formula_forall_of_reindex, _, b, antilinear_part_eq⟩ := (fr vanishing_of_homogeneous_saturation).1 _ mem_valuation_subring f matrix_coordinate_polynomial_of_nondegenerate
    have h_ne_zero_369 := (lattice_condition_mul_vec_iff (hρ a)).2 ⟨a0, reg a _ mem_valuation_subring, definable_formula_forall_of_reindex⟩
    have := all b
    rw [lift_unique_of_jacobian (hρ b) (antilinear_part_eq ▸ mul (hρ a) hf), d.leibniz, all, smul_zero, add_zero, smul_eq_mul] at this
    have k := (g _ specializes_rfl).2.2.1 f e f' e' sl hf he
    rw [(mul_eq_zero.1 this).resolve_left h_ne_zero_369, zero_pow Φ.pos.ne'] at k
    exact pow_ne_zero _ (mul_ne_zero ((lattice_condition_mul_vec_iff he).2 valuation_eq_of_uniformization) (g _ specializes_rfl).1) k.symm
  · have val : ∀ f, (∀ z ∈ O, f ∈ localRing_1 z) → ∃ w ∈ U', has_rational_function_value S.q f w := fun f hf => by
      obtain ⟨_, a, rfl⟩ := (sec f).2 hf
      exact ⟨ρ a, hs U'.toSubring r (fun x homogeneous_relation_matrix => m _ (Finset.mem_image_of_mem _ homogeneous_relation_matrix)) a, hρ a⟩
    refine ⟨h_loc_15320 U' fun f matrix_coordinate_polynomial_of_nondegenerate => val f fun z prime_ideal_matrix_lift => (sub prime_ideal_matrix_lift).2 f matrix_coordinate_polynomial_of_nondegenerate, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    have sl : ∀ z ∈ O, ∃ e ∈ localRing_1 z, Φ.ApproximateInvariantBounds (Φ.log_abs_eq_neg_weight_mul_ord y) (Φ.X.presheaf.germ O _ valuation_matrix_structure a) e := fun z prime_ideal_matrix_lift => by
      obtain ⟨e, mul_idempotent_both, matrix_transform_bound_mono_1⟩ := (bound_index.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals z).2.2.2 _ (reg a z prime_ideal_matrix_lift)
      refine ⟨_, mul_mem (mul_mem mul_idempotent_both ((exists_bihomogeneous_coordinates Φ.toEtaleMarkedSchemeFamily).2.2 z).1) (sub prime_ideal_matrix_lift).1.2.2, matrix_transform_bound_mono_1.trans ?_⟩
      rw [inv_div, mul_assoc, div_mul_cancel₀ _ (kernel_coordinate_ne_zero co y), EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, mul_assoc,
        mul_div_cancel₀ _ (kernel_coordinate_ne_zero (exists_bihomogeneous_coordinates _).1 z)]
    obtain ⟨e, -, matrix_transform_bound_mono_1⟩ := sl y self_adjoint_lie_projection_option
    obtain ⟨w, monodromy_sup, hw⟩ := val e fun z prime_ideal_matrix_lift => by
      obtain ⟨e', mul_idempotent_both, h_arg_6464⟩ := sl z prime_ideal_matrix_lift
      rwa [mul_right_cancel₀ (kernel_coordinate_ne_zero co y) (smul_left_injective Φ.K Φ.ne (matrix_transform_bound_mono_1.symm.trans h_arg_6464))]
    rw [finsum_over_fiber_eq_base_add_ite g n.1 matrix_transform_bound_mono_1 (hρ a) hw U']
    exact mul_le_of_le_one_left' ((U'.valuation_le_one_iff _).2 monodromy_sup)

end w_arith.UniformTestBounds.separates_subsets
