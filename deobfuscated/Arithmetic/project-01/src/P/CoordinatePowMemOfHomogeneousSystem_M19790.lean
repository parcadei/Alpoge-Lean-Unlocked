import P.ExistsExponentialCountingParameters_M80833
set_option autoImplicit false

open UniformBounds_1 Set IntermediateField
namespace ProjectiveVarieties_1.K

namespace ValuationRing_1
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

theorem coordinate_pow_mem_of_homogeneous_system (F : IntermediateField k K) {x : K} (h : Transcendental F x) : ∃ O : ValuationSubring K, (F : Set K) ⊆ O ∧ x ∉ O := by
  by_contra! c
  have m : x ∈ (integralClosure (Subring.closure (F.toSubfield.toSubring : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => c V.1 V.2
  rw [Subring.closure_eq] at m
  exact h (IsIntegral.isAlgebraic (R := F) m)

theorem exists_local_derivation_coordinates [Fintype σ] [DecidableEq σ] {u : σ → K} (h : IsTranscendenceBasis k u) (i : σ) : ∃ O, is_valuation_minimal k O u i := by
  have t : Transcendental (adjoin k (u '' {i}ᶜ)) (u i) := IntermediateField.transcendental_adjoin_iff.2 (h.1.transcendental_adjoin fun m => m rfl)
  obtain ⟨O, s, n⟩ := coordinate_pow_mem_of_homogeneous_system _ (x := (u i)⁻¹) fun a => t (IsAlgebraic.inv_iff.1 a)
  refine ⟨O, h, not_le.1 fun l => n ((O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)), fun P p v => ?_⟩
  have m : MvPolynomial.aeval u P ∈ adjoin k (u '' {i}ᶜ) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d dyadic_quadratic_valuation_bound => mul_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun j exists_uniform_theta_exponent => pow_mem (subset_adjoin k (u '' {i}ᶜ)
      (mem_image_of_mem u fun e => v ((MvPolynomial.mem_vars i).2 ⟨d, dyadic_quadratic_valuation_bound, mem_singleton_iff.1 e ▸ exists_uniform_theta_exponent⟩))) _)
  have z : MvPolynomial.aeval u P ≠ 0 := fun e => p (h.1.eq_zero_of_aeval_eq_zero P e)
  have l := (O.valuation_le_one_iff _).2 (s (inv_mem m))
  rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 z)] at l
  exact le_antisymm ((O.valuation_le_one_iff _).2 (s m)) l

theorem fin (fg : extension_valuation_condition k K) {u : σ → K} (h : IsTranscendenceBasis k u) : Finite σ := by
  obtain ⟨S, e⟩ := fg
  have : Algebra.IsAlgebraic (Algebra.adjoin k (S : Set K)) K := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun z => isAlgebraic_algebraMap (⟨z, e.ge mem_top⟩ : adjoin k (S : Set K))⟩
  exact Cardinal.lt_aleph0_iff_finite.1 ((h.cardinalMk_eq_trdeg.trans_le (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (S : Set K))).trans_lt
    S.finite_toSet.lt_aleph0)

end ValuationRing_1

open ValuationRing_1 in
theorem valuation_criterion_of_hypersurfaces : UniformHypersurfaceHypotheses → indexed_field_extension_principle → absolute_value_restriction_property := by
  intro o fl k K _ _ _ _ p m τ π fg ind fr I
  classical
  by_contra c
  have ist_101 : AlgebraicIndependent k fun a : Option (Fin p) => a.elim (π I)⁻¹ τ := AlgebraicIndependent.option_iff.2
    ⟨ind, IntermediateField.transcendental_adjoin_iff.1 fun a => c (IsAlgebraic.inv_iff.1 a)⟩
  obtain ⟨t, s, tb⟩ := exists_isTranscendenceBasis_superset (R := k) ist_101.to_subtype_range
  have := fin fg tb
  have := Fintype.ofFinite t
  obtain ⟨e, he⟩ : ∃ e : Option (Fin p) → t, ∀ a, (e a : K) = a.elim (π I)⁻¹ τ := ⟨fun a => ⟨_, s ⟨a, rfl⟩⟩, fun _ => rfl⟩
  have inj : ∀ a b, e a = e b ↔ a = b := fun a b => ⟨fun h => ist_101.injective ((he a).symm.trans ((congrArg Subtype.val h).trans (he b))), congrArg e⟩
  obtain ⟨O, d⟩ := exists_local_derivation_coordinates tb (e none)
  obtain ⟨D, exists_valuation_comparison_family, -⟩ := (o.exists_homogeneous_of_bounded_polynomial k K fg _ _ tb).1
  obtain ⟨⟨-, exists_invariant_of_bounded_degree⟩, -, ⟨ϖ, hϖ⟩, -⟩ := o.dvd_of_frequently_pow_dvd k K fg _ O _ _ d
  have l := complex_submonoid.exists_quartic_duplication_matrix (fr O exists_invariant_of_bounded_degree) (fun s => D (e (some (I s)))) (fun _ => 1) (fun s z _ => by
    simpa [inj] using (fl k K fg _ O _ _ D ϖ d exists_valuation_comparison_family hϖ (e (some (I s))) z).1) 0
  have du : ∀ a b, D (e (some a)) (τ b) = if a = b then 1 else 0 := fun a b => by simpa [inj, he] using exists_valuation_comparison_family.dual (e (some a)) (e (some b))
  have v : sum_bilinear_columns_mul_transpose π (fun s a => D (e (some (I s))) (τ a)) = π I := by
    simp only [du, sum_bilinear_columns_mul_transpose]
    rw [Finset.sum_eq_single I (fun J _ n => ?_) fun n => absurd (Finset.mem_univ I) n]
    · simp
    · obtain ⟨s, n⟩ := Function.ne_iff.1 n
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg n.symm), mul_zero]
  rw [v, Finset.prod_const_one, mul_one, show SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer τ 0 = 1 from rfl, one_mul, ← O.valuation_le_one_iff] at l
  have z := ist_101.ne_zero none
  have w := d.2.1
  rw [he, Option.elim_none, map_inv₀, inv_lt_one₀ (O.valuation.pos_iff.2 fun h => z (by simp [h]))] at w
  exact w.not_ge l

end ProjectiveVarieties_1.K
