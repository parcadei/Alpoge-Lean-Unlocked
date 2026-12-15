import P.EffectiveReductionBounds_M29186
import P.ExistsNonzeroMinorAndLargerVanish_M49334

noncomputable section
open MvPolynomial
open IntermediateField (adjoin algebra_adjoin_le_adjoin mem_adjoin_range_iff)
namespace ProjectiveVarieties_1.K
open polynomial_differentiation_condition_1

theorem base_of_valuation_conditions : D.DedekindValuationHypotheses → B.valuation_unit_test_condition → special_linear_absolute_valuation_condition → ExtensionData.Base := by
  intro o fb aeval_mem_span_of_quotient_span N n d K _ _ A _ I fg cont_diff_at_smul_fderiv_apply cut gt
  have := isNoetherianRing_of_fg fg
  obtain ⟨s, hs, rfl⟩ := exists_finite_bihomogeneous_relations cut
  obtain ⟨T, rfl⟩ := fg
  have top : adjoin ℚ (T : Set K) = ⊤ := top_le_iff.1 fun z _ => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin ℚ (T : Set K)) z
    exact div_mem (algebra_adjoin_le_adjoin _ _ a.2) (algebra_adjoin_le_adjoin _ _ b.2)
  have e : exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap _ K) (Subtype.val : s → _))) = (exists_nsmul_mem_lattice_span (gen (Subtype.val : s → _))).map (map (algebraMap _ K)) := by
    rw [exists_congruent_lift_of_small_coordinates]
    exact (lattice_span_map_le _).antisymm ((o.sat N _ _).2.2.2.2.2.2 K _).1
  have c : ∀ p : is_polynomial_map N (Algebra.adjoin ℚ (T : Set K)), map (algebraMap K (AlgebraicClosure K)) (map (algebraMap _ K) p) = map (algebraMap _ _) p :=
    fun p => by rw [map_map, ← IsScalarTower.algebraMap_eq]
  have e' : exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K (AlgebraicClosure K)) (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap _ K) (Subtype.val : s → _)))) =
      (exists_nsmul_mem_lattice_span (gen (Subtype.val : s → _))).map (map (algebraMap _ (AlgebraicClosure K))) := by
    rw [exists_congruent_lift_of_small_coordinates, (o.field N K _ _).2.1, e, Ideal.map_map]
    exact congrArg (Ideal.map · _) (RingHom.ext c)
  have b : eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K (AlgebraicClosure K)) (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap _ K) (Subtype.val : s → _)) = eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap _ _) (Subtype.val : s → _) := _root_.funext fun j => c j
  have f₀ := pro_100 o.sat o.gen cont_diff_at_smul_fderiv_apply o.local_ratio_and_ne_zero _ e hs
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.finite_prime_condition_9 N n d K _ _ f₀ (by rw [b] at e' ⊢; exact (linear_dependence_of_minpoly_degree_bound o.sat cont_diff_at_smul_fderiv_apply _ e').1)
  obtain ⟨pt, -, -, ex⟩ := o.finite_field_condition_10 N d K R _ _ x f₀.1 g₀
  obtain ⟨R₁, _, _, j, l⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  have g₁ := ((ex _ _).2 R₁ j ge l).1
  obtain ⟨p, m, τ, π, ist_101, ite_101, ite_102, fou_104⟩ := fb N n d K R R₁ _ T Subtype.val _ x j (by rwa [Subtype.range_coe]) f₀ pt t₀ ge
    (gt R x ⟨fun f k h => e ▸ g₀.1.2 f k h, g₀.2⟩) l
  have sub : ∀ O : ValuationSubring K, SmoothHypersurfaces_1.Over ℚ O → (T : Set K) ⊆ O → ∀ a ∈ Algebra.adjoin ℚ (T : Set K), a ∈ O := fun O h t =>
    Algebra.adjoin_le (S := ⟨O.toSubring.toSubsemiring, h⟩) t
  obtain ⟨M, f, pair_eq_code_of_equality, h⟩ := aeval_mem_span_of_quotient_span K p m {(T : Set K)} τ π ⟨T, top⟩ (Set.finite_singleton _) (forall_eq.2 ⟨T.finite_toSet, top⟩) ist_101 ite_101 fun O hO => by
    obtain ⟨q, z, t, a, r⟩ := fou_104 O hO
    refine ⟨q, z, t, fun i => ⟨(a i).1, ?_⟩, r⟩
    rintro ⟨_, rfl, y⟩
    exact (a i).2 ⟨fun i => y i.2, eval_eq_zero_of_aeval_eq_zero_of_indep ((algebraMap (Algebra.adjoin ℚ (T : Set K)) K).codRestrict O fun a => sub O hO y a a.2) Subtype.val, _root_.funext fun j => map_map _ _ _,
      fun k _ φ x w => (exi_111 o.sat o.gen cont_diff_at_smul_fderiv_apply _ k φ x w).1⟩
  obtain ⟨t, χ, t1, t2, matrix_submodule_bound_combined⟩ := o.exists_quotient_derivation_det n p _ R₁ _ (l.2.2.trans t₀) ite_102
  have u : map (algebraMap K (AlgebraicClosure K)) (map (aeval τ : _ →ₐ[ℚ] K).toRingHom χ) = _ := (map_map _ _ χ).trans (congrArg (map · χ)
    (ringHom_ext' (Subsingleton.elim _ _) fun i => (congrArg _ (aeval_X τ i)).trans (aeval_X (algebraMap K (AlgebraicClosure K) ∘ τ) i).symm))
  refine ⟨p, M, τ, f, map (aeval τ : _ →ₐ[ℚ] K).toRingHom χ, ist_101, pair_eq_code_of_equality, fun z => t2 (u.symm.trans (by rw [z, map_zero])),
    fun α => (mem_adjoin_range_iff _ _ _).2 ⟨χ.coeff α, 1, by rw [coeff_map, map_one, div_one]; rfl⟩,
    ⟨R₁, _, _, j ∘ x, t, ⟨fun f k h => e' ▸ g₁.1.2 f k h, g₁.2⟩, t1, (congrArg _ u).trans matrix_submodule_bound_combined⟩, fun O hO => ?_⟩
  obtain ⟨ρ, ⟨q, z, t, a, r⟩, w⟩ := h O hO
  exact ⟨ρ, ⟨q, z, t, fun i => ⟨(a i).1, fun y => (a i).2 ⟨_, rfl, Algebra.subset_adjoin.trans y⟩⟩, r⟩, mul_one f ▸ w 0, fun a => w a.succ⟩

end ProjectiveVarieties_1.K
