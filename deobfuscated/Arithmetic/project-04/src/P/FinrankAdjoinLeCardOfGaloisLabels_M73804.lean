import P.Core_M92971
import P.ContDiffAtSmulFderivApply_M99259
import P.ExistsMonicDivisionDegreeBound_M46121
import P.ContDiffAtSmulFderivApply_M91081
set_option autoImplicit false
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 FieldCoordinates_2 IntegralPolynomials.EffectiveForm_1
open Module (finrank)
open PolynomialExtensions_1 (ad_action_eq_commutator)
open ArithmeticPolynomials_5 (Le flat_local_transfer_1 exists_alg_hom_of_relations box_integer_coordinates growth_comp_le)
open ArithmeticPolynomials_5.B.Z (bounded_option_coeff exceptional_mono_genus aeval_rename_option_1)
open Fintype (card)
open scoped Classical
noncomputable section
namespace IntegralPolynomialRelations_3.K

namespace IntermediateNumberField_1
theorem minpoly_degree_le_annihilator_degree (k F : Type) {L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree := by
  have i : IsIntegral F c := IsAlgebraic.isIntegral ⟨q, q0, h⟩
  have := adjoin.finiteDimensional i
  have : FiniteDimensional k F⟮c⟯ := Module.Finite.trans F _
  have : IsScalarTower k F⟮c⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have a : (minpoly k (AdjoinSimple.gen F c)).natDegree ≤ finrank k F⟮c⟯ := minpoly.natDegree_le _
  have b : minpoly k c = minpoly k (AdjoinSimple.gen F c) :=
    minpoly.algebraMap_eq (algebraMap F⟮c⟯ L).injective (AdjoinSimple.gen F c)
  rw [← Module.finrank_mul_finrank k F F⟮c⟯, adjoin.finrank i, ← b] at a
  exact a.trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c q0 h)))
theorem finite_conjugates_of_integral_tuple {k L : Type} [Field k] [Field L] [Algebra k L] (F : IntermediateField k L) [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree :=
  minpoly_degree_le_annihilator_degree k F c q q0 h

variable {τ : Type} {g : ℕ} {w : τ → base_field} {H : MvPolynomial (Option τ) ℤ}
theorem bounded_pow (hb : Bounded_1 g H) : height_polynomial_bound g (optionEquivLeft ℤ τ H) :=
  ⟨by rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree _ _).trans hb.1, bounded_option_coeff hb⟩
theorem nz (hw : ¬ Exceptional_1 g w) (h0 : H ≠ 0) (hb : Bounded_1 g H) :
    (optionEquivLeft ℤ τ H).map (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] base_field).toRingHom ≠ 0 := fun h => by
  refine hw ⟨(optionEquivLeft ℤ τ H).coeff (optionEquivLeft ℤ τ H).natDegree,
    Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0), bounded_option_coeff hb _, ?_⟩
  have := Polynomial.coeff_map (p := optionEquivLeft ℤ τ H) (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] base_field).toRingHom
    (optionEquivLeft ℤ τ H).natDegree
  rw [h, Polynomial.coeff_zero] at this
  exact this.symm
theorem lie_102 [Fintype τ] (hw : ¬ Exceptional_1 g w) (c : card τ ≤ g) :
    ∃ s : Finset base_field, s.card ≤ ArithmeticPolynomials_5.T 12 g ∧ ∀ a, a ∈ s ↔ Alg_102 g w a := by
  have c0 := ArithmeticPolynomials_5.B.PolynomialElimination_1.scalar_tower_polynomial_comparison (Option τ) g
  have f := Set.finite_of_encard_le_coe c0
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_option] at c0
  have t0 : g + (card τ + 1) ≤ ArithmeticPolynomials_5.T 2 g := flat_local_transfer_1 2 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 le_rfl)).add ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 c)).add Le.exists_exponential_counting_parameters))
  have t : ArithmeticPolynomials_5.T 8 (g + (card τ + 1)) ≤ ArithmeticPolynomials_5.T 11 g := box_integer_coordinates (growth_comp_le t0)
  refine ⟨(f.toFinset.biUnion fun H => ((optionEquivLeft ℤ τ H).map
    (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] base_field).toRingHom).roots.toFinset).filter (Alg_102 g w),
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (flat_local_transfer_1 1 11 ((Le.measure_singleton_eq_zero (c0.trans t)).mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 11 le_rfl))))),
    fun a => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (bounded_pow (f.mem_toFinset.1 m)).1))
  · obtain ⟨H, h0, hb, he⟩ := h
    refine Finset.mem_biUnion.2 ⟨H, f.mem_toFinset.2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (nz hw h0 hb), Polynomial.IsRoot.def, Polynomial.eval_map]
    exact (aeval_rename_option_1 a w H).trans he
theorem finrank_adjoin_le_card_of_galois_labels (F : IntermediateField ℚ base_field) [FiniteDimensional ℚ F] (hw : ¬ Exceptional_1 g w) (m : ∀ t, w t ∈ F) {a : base_field}
    (h : Alg_102 g w a) : (minpoly ℚ a).natDegree ≤ finrank ℚ F * g := by
  obtain ⟨H, h0, hb, he⟩ := h
  have e : (algebraMap F base_field).comp (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom =
      (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] base_field).toRingHom := ringHom_ext' (RingHom.ext_int _ _) fun i => by
    show algebraMap F base_field (aeval (fun t => (⟨w t, m t⟩ : F)) (X i : MvPolynomial τ ℤ)) = aeval w (X i : MvPolynomial τ ℤ)
    rw [aeval_X, aeval_X]; rfl
  refine (finite_conjugates_of_integral_tuple F a ((optionEquivLeft ℤ τ H).map (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom)
    (fun z => nz hw h0 hb ?_) ?_).trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le.trans (bounded_pow hb).1))
  · rw [← e, ← Polynomial.map_map, z, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, e]
    exact (aeval_rename_option_1 a w H).trans he
theorem normalized_coordinates_of_degree_bound (F : IntermediateField ℚ base_field) (fd : FiniteDimensional ℚ F) (r : finrank ℚ F ≤ ArithmeticPolynomials_5.T 12 g) {a : base_field} (u : a ∈ F)
    (h : ad_action_eq_commutator a ≤ g) : NormalizedWeightCoordinates (ArithmeticPolynomials_5.T 20 g) a := by
  haveI exists_extension_matrix_data : NumberField F := { to_finiteDimensional := fd }
  have hq : ∀ x : F, ad_action_eq_commutator x.1 = Height.logHeight₁ x / finrank ℚ F := PolynomialExtensions_1.exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1 ⟨F, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have ev : ∀ (x : F) (p : Polynomial ℤ), Polynomial.aeval x.1 p = (Polynomial.aeval x p).1 :=
    Polynomial.aeval_algHom_apply (algebraMap F base_field).toIntAlgHom
  obtain ⟨p, a0, a1, a2, a3⟩ := NumberFieldExtensions_1.adjoin_generator_comparison (K := F) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
  exact exceptional_mono_genus (NumberFieldExtensions_1.normalized_coordinates_of_size_bounds ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩)
    (flat_local_transfer_1 1 19 ((Le.measure_singleton_eq_zero le_rfl).add Le.exists_exponential_counting_parameters))
end IntermediateNumberField_1
open IntermediateNumberField_1
theorem dedekind_number_field_property_14 : uniform_card_bound_of_log_height_le := by
  have i : ∀ a : base_field, IsIntegral ℚ a := fun a => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine ⟨fun g a d h => (normalized_coordinates_of_degree_bound ℚ⟮a⟯ (adjoin.finiteDimensional (i a)) (exists_alg_hom_of_relations 12 ((adjoin.finrank (i a)).trans_le d))
    (mem_adjoin_simple_self ℚ a) h).mono (bounded_power_estimate (le_upper_bound 0 g)), fun Ω τ _ _ _ _ G M g hG hy => ?_⟩
  obtain ⟨exists_extension_matrix_data, r, -⟩ := (FieldCoordinates_2.exists_exponential_counting_parameters g).2.2.2.2.2.2
  have fd : FiniteDimensional ℚ (LevelFieldConditions g) := exists_extension_matrix_data.to_finiteDimensional
  by_cases c : card τ ≤ g
  swap
  · exact ⟨⟨LevelFieldConditions g, fd⟩, r.trans (bounded_power_estimate (le_upper_bound 1 g)), fun a h => absurd h.1 c⟩
  have polynomial_coordinate_error : g ≤ G := (le_upper_bound 1 g).trans hG
  have hw : ¬ Exceptional_1 g fun t => M.val (M.y t) := fun h => M.gen (exceptional_mono_genus h polynomial_coordinate_error)
  obtain ⟨s, sc, hs⟩ := lie_102 hw c
  have V := FieldCoordinates_2.PolynomialSubmodules_1.val Ω τ G M
  have key : ∀ a, PolynomialExpressionBound M.y g a → Alg_102 g (fun t => M.val (M.y t)) (M.val a) := fun a h => by
    obtain ⟨H, h0, hb, he⟩ := h.2
    have e := ((V.2.1 (Option τ) (fun o => o.elim a M.y) fun o => by cases o; exacts [(V.1 g a polynomial_coordinate_error h).1, M.pt _]).2 H).2
    have e' : (fun o : Option τ => o.elim (M.val a) fun t => M.val (M.y t)) = fun l : Option τ => M.val (l.elim a M.y) := by
      funext o; cases o <;> rfl
    refine ⟨H, h0, hb, ?_⟩
    rw [e']
    exact e.symm.trans ((congrArg M.val he).trans (M.spec 0 0 (by simp)))
  have q : ∀ z ∈ s, ∃ q : Polynomial ℚ, q ≠ 0 ∧ q.natDegree ≤ ArithmeticPolynomials_5.T 15 g * g ∧ Polynomial.aeval z q = 0 := fun z m =>
    ⟨minpoly ℚ z, minpoly.ne_zero (i z), (finrank_adjoin_le_card_of_galois_labels (LevelFieldConditions g) hw hy ((hs z).1 m)).trans (Nat.mul_le_mul_right _ r), minpoly.aeval ℚ z⟩
  have t : (ArithmeticPolynomials_5.T 15 g * g) ^ s.card ≤ ArithmeticPolynomials_5.T 18 g :=
    flat_local_transfer_1 3 15 (((Le.measure_singleton_eq_zero le_rfl).mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 15 le_rfl))).pow (Le.measure_singleton_eq_zero (box_integer_coordinates sc)))
  have t2 : 2 * g + 2 ≤ ArithmeticPolynomials_5.T 2 g := flat_local_transfer_1 2 0 ((Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 le_rfl))).add Le.exists_exponential_counting_parameters)
  have matrix_submodule_bound_combined : 2 * g + 2 ≤ U 1 g := t2.trans (bounded_power_estimate (le_upper_bound 0 g))
  refine ⟨⟨adjoin ℚ (s : Set base_field), finiteDimensional_adjoin fun z _ => i z⟩,
    ((NumberFieldExtensions_1.finrank_add_one_of_cyclic_ker s q).trans t).trans (bounded_power_estimate (le_upper_bound 1 g)), fun a h => ⟨subset_adjoin ℚ _ ((hs _).2 (key a h)), ?_⟩⟩
  obtain ⟨H, h0, hb, he⟩ := key a h
  refine ((FieldCoordinates_2.log_height_le_finrank_mul_2.2 τ g fun t => M.val (M.y t)).2 _ _ (bounded_pow hb) (nz hw h0 hb) ((aeval_rename_option_1 _ _ H).trans he)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast matrix_submodule_bound_combined) ?_)
  exact add_nonneg (Finset.sum_nonneg fun l _ => (FieldCoordinates_2.log_height_le_finrank_mul_2.1 _ 0).1) zero_le_one
end IntegralPolynomialRelations_3.K
