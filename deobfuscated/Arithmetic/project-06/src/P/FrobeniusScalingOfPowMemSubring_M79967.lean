module
public import P.PartialDerivativeRelations_M81788
public import P.ValuationControlOfSeriesEvaluation_M33355
public import P.ExistsIntegralTupleNonvanishing_M69650
public import P.PrimeNormPlaceExtension_M14656

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace PrimeValuations.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ : residue_ring_mod_nat p}

theorem fiber_count_rigidity (hE : Ext) (hC : FilteredMatrixExpansion) (hI : elliptic_descent_condition) (hp : 37 ≤ p) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {τ : ℍ} {j : K} (hj : ι j = modular_discriminant τ) (S : ComplexityInterpretation ι τ φ) (ce : admissible_field_set p τ) : ∃ (T : Type) (_ : Fintype T) (Q : T → DifferentialGeneratingSystem)
    (U : T → Sub p), Fintype.card T ≤ 2 * finrank ℚ K ∧
    (∀ t, PolynomialListBounds (if φ.det = 0 then 3 else 2) (U t) ∧ ∃ σ : ℂ ≃+* ℂ, σ (modular_discriminant τ) = modular_discriminant (Q t).τ) ∧
    (∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (modular_discriminant τ) = modular_discriminant (Q t).τ ∧ (∀ a, a ≠ 0 → ρ (invariant_form_matrix p a τ) = invariant_form_matrix p (N *ᵥ a) (Q t).τ) ∧
      ρ (prime_complex_parameter p) = prime_complex_parameter p ^ N.det.val) ∧
    ∑ t, (1 + encard_ge_of_short_vector (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (U t) τ (Q t).τ) ≤
      150 * (finrank ℚ K + exists_integral_regular_representation φ * √(finrank ℚ K)) := by
  obtain ⟨P, rfl⟩ := D.valuation_comparison_of_linear_forms τ
  obtain ⟨W, V, twm_100, -, hW, -, local_orbit_comparison⟩ := la hp S.ne S.tr 0
  choose rep hrep using combined_arithmetic_conditions.1.1
  have ex : ∀ (σ : ℂ ≃+* ℂ) (P : DifferentialGeneratingSystem) (t : ℍ), WithoutComplexMultiplication_1 P.τ → σ (modular_discriminant P.τ) = modular_discriminant t → ∃ (Q : DifferentialGeneratingSystem) (M : residue_ring_mod_nat p), Q.τ = t ∧
      Bou_100 σ P Q p M ∧ σ (prime_complex_parameter p) = prime_complex_parameter p ^ M.det.val := fun σ P t c e => by
    obtain ⟨Q, a, b, d⟩ := D.lie_representation_subquotient P e
    obtain ⟨M, h⟩ := ((hC σ P).2 Q c b d).2 p (by omega)
    exact ⟨Q, M, a, h⟩
  choose σ hσ using (hE K ι).1
  choose Q M complex_auxiliary_function_1 r _ using fun κ => ex (σ κ) P (rep (κ j)) S.cm (by rw [← hj, hσ, hrep])
  have u := fun κ => (r κ).2.2.1
  have u' : ∀ {A B : residue_ring_mod_nat p}, IsUnit A.det → IsUnit B.det → IsUnit (A⁻¹ * B).det := fun a b => by
    rw [det_mul]; exact (isUnit_nonsing_inv_det _ a).mul b
  have tr : ∀ {A B C : residue_ring_mod_nat p}, IsUnit B.det → NormalizedWeightCoordinates φ (A⁻¹ * B) → NormalizedWeightCoordinates φ (B⁻¹ * C) → NormalizedWeightCoordinates φ (A⁻¹ * C) := fun b x y => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ b] using factorial_exp_bound_prod x y
  let s : Setoid (K →+* ℂ) := ⟨fun a b => (Q a).τ = (Q b).τ ∧ NormalizedWeightCoordinates φ ((M a)⁻¹ * M b),
    fun a => ⟨rfl, 1, by simp [nonsing_inv_mul _ (u a)]⟩, fun {a b} h => ⟨h.1.symm, by
      simpa only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (u a)] using normalized_weight_coordinates_inv S.ne (u' (u a) (u b)) h.2⟩,
    fun a b => ⟨a.1.trans b.1, tr (u _) a.2 b.2⟩⟩
  have cd : Fintype.card (Quotient s) ≤ finrank ℚ K := (Fintype.card_quotient_le s).trans_eq (Embeddings.card K ℂ)
  refine ⟨Quotient s × W, inferInstance, fun t => Q t.1.out, fun t => aeval_preserves_congruence (M t.1.out) 1 t.2, ?_,
    fun t => ⟨polynomial_list_bounds_preserved (u _).ne_zero (by simp) (hW _ t.2.2).1, _, D.map_modular_discriminant (r _)⟩, fun ρ => ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_coe, mul_comm]; exact Nat.mul_le_mul twm_100 cd
  · let κ := ρ.toRingHom.comp ι
    obtain ⟨def_101, ist_100⟩ : s.r (Quotient.mk s κ).out κ := Quotient.mk_out κ
    have fx : ∀ x, (ρ.trans (σ κ).symm) (ι x) = ι x := fun x => (RingEquiv.symm_apply_eq _).2 (hσ κ x).symm
    obtain ⟨P₁, P₁', M₁, c, e1, e2, r1, n1⟩ := S.fix _ fx
    obtain ⟨P₃, M₃, spe_100, add_le_mul_add_div, -⟩ := ex (σ κ) P₁' (Q κ).τ (e2 ▸ S.cm) (e2 ▸ D.map_modular_discriminant (r κ))
    have z : ∀ x, ρ x = σ κ ((ρ.trans (σ κ).symm) x) := fun x => by simp
    have mul_pow_add_sq_le : Bou_100 ρ P₁ P₃ p (M₃ * M₁) := ⟨by rw [z, r1.1, add_le_mul_add_div.1], by rw [z, r1.2.1, add_le_mul_add_div.2.1],
      by rw [det_mul]; exact add_le_mul_add_div.2.2.1.mul r1.2.2.1, fun a ha => by
        rw [z, r1.2.2.2 a ha, add_le_mul_add_div.2.2.2 _ fun x => ha (eq_zero_of_mulVec_eq_zero r1.2.2.1.ne_zero x), mulVec_mulVec]⟩
    obtain ⟨P', N, integral_polynomial_hypothesis_of_aux_conditions, polynomial_comparison, ζ⟩ := ex ρ P P₃.τ S.cm (e1 ▸ D.map_modular_discriminant mul_pow_add_sq_le)
    have nm : NormalizedWeightCoordinates φ ((M κ)⁻¹ * N) := by
      have n1 : NormalizedWeightCoordinates φ M₁ := ⟨c, n1⟩
      rcases correspondence_matrix_eq_or_neg hC hI (e1 ▸ S.cm) mul_pow_add_sq_le polynomial_comparison e1.symm integral_polynomial_hypothesis_of_aux_conditions with rfl | rfl <;>
        rcases correspondence_matrix_eq_or_neg hC hI S.cm (r κ) add_le_mul_add_div e2 spe_100 with rfl | rfl <;>
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, nonsing_inv_mul_cancel_left _ _ (u κ), n1, coefficient_complexity_neg n1]
    obtain ⟨U, hU, m⟩ := (local_orbit_comparison _ (u' (u _) polynomial_comparison.2.2.1).ne_zero (tr (u κ) ist_100 nm)).1
    refine ⟨(.mk s κ, ⟨U, hU⟩), N, ?_, ?_, fun a ha => ?_, ζ⟩
    · simpa only [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ (u _)] using
        (mem_transport_iff_symm_mem (h := 1) (u (Quotient.mk s κ).out).ne_zero (by simp)).2 m
    · rw [def_101, ← spe_100, ← integral_polynomial_hypothesis_of_aux_conditions, D.map_modular_discriminant polynomial_comparison]
    · rw [def_101, ← spe_100, ← integral_polynomial_hypothesis_of_aux_conditions, recover_coordinates_by_evaluation, recover_coordinates_by_evaluation, ← polynomial_comparison.1, ← polynomial_comparison.2.1, ← polynomial_comparison.2.2.2 a ha]; simp [map_ofNat]
  · have q := (regular_representation_power φ).1
    have d1 : 1 ≤ √(finrank ℚ K) := one_le_sqrt.2 (Nat.one_le_cast.2 finrank_pos)
    rw [Fintype.sum_prod_type_right]
    refine (sum_le_card_nsmul _ _ (75 * (finrank ℚ K + exists_integral_regular_representation φ * √(finrank ℚ K))) fun U _ => ?_).trans ?_
    · choose b m h1 h2 using fun t : Quotient s => exists_index_of_tensor_line (u t.out) (hW _ U.2).2.1 (hW _ U.2).2.2 (τ' := (Q t.out).τ) S.cm
      have k : ∀ c, ∑ t with b t = c, 1 / √(m t) ≤ 3 * √(finrank ℚ K) := fun c => by
        rw [← sum_filter_of_ne (p := fun t => m t ≠ 0) fun t _ h z => h (by simp [z]),
          ← sum_image (f := fun n : ℕ => 1 / √n) fun t ht t' ht' e => ?_]
        · refine (sum_inv_sqrt_le _).trans ?_
          have := sqrt_le_sqrt ((Nat.cast_le (α := ℝ)).2 ((card_image_le (f := m)).trans
            ((card_le_univ ((univ.filter (b · = c)).filter (m · ≠ 0))).trans cd)))
          linarith
        · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
          obtain ⟨X, a1, a2, a3⟩ := h2 t ht.2
          obtain ⟨X', evr_100, blm_100, def_100⟩ := h2 t' ht'.2
          rw [ht'.1, ← ht.1, ← e] at def_100
          obtain ⟨x, y⟩ := modular_conjugate_matrix_comparison S.ne S.tr S.cm ce (D.map_modular_discriminant (r _)) (D.map_modular_discriminant (r _)) (u _) (u _) a1 evr_100 a2 blm_100 a3 def_100
          rw [complex_auxiliary_function_1, complex_auxiliary_function_1, hrep, hrep] at x
          have x : (Q t.out).τ = (Q t'.out).τ := by rw [complex_auxiliary_function_1, complex_auxiliary_function_1, x]
          exact Quotient.out_equiv_out.1 ⟨x, y x⟩
      refine (sum_le_sum fun t _ => add_le_add_right (h1 t) 1).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
      rw [← sum_fiberwise univ b, Fintype.sum_bool]
      have : (Fintype.card (Quotient s) : ℝ) ≤ finrank ℚ K := Nat.cast_le.2 cd
      nlinarith [k true, k false, Nat.cast_nonneg (α := ℝ) (finrank ℚ K)]
    · rw [nsmul_eq_mul, card_univ, Fintype.card_coe, ← mul_assoc]
      have : (W.card : ℝ) ≤ 2 := by exact_mod_cast twm_100
      gcongr; linarith

theorem injective_discriminant_hecke_translate {l : ℕ} (hl : l.Prime) {τ : ℍ} (c : WithoutComplexMultiplication_1 τ) : Function.Injective fun B => modular_discriminant (hecke_translate l B τ) := by
  intro B B' e
  obtain ⟨g, e⟩ := (combined_arithmetic_conditions.1.2 _ _).1 e
  have k := hecke_representative_spec_1 hl.pos
  have := Fact.mk hl
  have s := D.adjoint_compatibility_of_pos_def c (D.hypersurface_equations_of_squarefree_det ((k B' τ).2 ▸ (D.derivation_finset_prod l).squarefree)) (k B' τ).1 (e ▸ prescribed_local_factors_mul_1 (prescribed_local_factors_smul_2 g _) (k B τ).1)
    (by rw [det_mul, g.2, one_mul, (k B τ).2, (k B' τ).2])
  have s := s.imp (congrArg (dist_le_of_rare_residue_error l)) (congrArg (dist_le_of_rare_residue_error l))
  rw [reduce_prime_pow_mul] at s
  generalize dist_le_of_rare_residue_error l g.1 = G at s
  rcases B with _ | a <;> rcases B' with _ | b <;> simp [exists_uniform_residue_bound, hecke_representative, dist_le_of_rare_residue_error, mul_apply] at s ⊢
  · grind
  · exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by grind)) a.2 b.2)

theorem cocycle_eval_ne_zero {τ : ℍ} (c : WithoutComplexMultiplication_1 τ) : modular_discriminant τ ≠ 0 ∧ modular_discriminant τ ≠ 1728 := by
  have e := combined_arithmetic_conditions.2.2.2.2.2 τ
  have : Nat.card {g : SL(2, ℤ) // g • τ = τ} ≤ 2 := (Set.ncard_le_ncard (s := {g : SL(2, ℤ) | g • τ = τ}) (t := {1, -1})
    fun g h => (D.adjoint_compatibility_of_pos_def c (D.hypersurface_equations_of_squarefree_det (by simp)) (D.local_projective_coordinates_single τ) (by simpa only [h.out] using prescribed_local_factors_smul_2 g τ) (by simp)).imp
      Subtype.ext Subtype.ext).trans ((Set.ncard_insert_le _ _).trans (by simp))
  rw [e] at this
  constructor <;> intro z <;> simp [z] at this

theorem is_algebraic_of_mul_le_span_pow {z : ℂ} (h : ∀ O : ValuationSubring ℂ, (∀ x, IsIntegral ℚ x → x ∈ O) → z ∈ O) : IsIntegral ℚ z := by
  by_contra c
  have : IsIntegrallyClosedIn (integralClosure ℚ ℂ).toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℚ ℂ) ℂ)
  obtain ⟨O, a, b⟩ := (integralClosure ℚ ℂ).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn c
  exact b (h O a)

theorem field {Z : Set ℂ} (f : Z.Finite) (h : ∀ z ∈ Z, IsIntegral ℚ z) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Z ⊆ L := by
  let g := ∏ z ∈ f.toFinset, minpoly ℚ z
  have := IntermediateField.adjoin_rootSet_isSplittingField (p := g) (IsAlgClosed.splits (g.map (algebraMap ℚ ℂ)))
  have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (g.rootSet ℂ)) g
  refine ⟨IntermediateField.adjoin ℚ (g.rootSet ℂ), Polynomial.IsSplittingField.finiteDimensional _ g, ⟨⟩, fun z hz => IntermediateField.subset_adjoin _ _
    (Polynomial.mem_rootSet.2 ⟨prod_ne_zero_iff.2 fun z hz => minpoly.ne_zero (h z (by simpa using hz)), ?_⟩)⟩
  rw [map_prod]
  exact prod_eq_zero (f.mem_toFinset.2 hz) (minpoly.aeval _ _)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))

theorem integral_series_of_derivative_unit {z : L} (h : ∀ σ, preserves_valuation_subring w σ → σ z = z) (v : w.valuation L z < 1) :
    w.valuation L z ≤ w.valuation L (F.exists_nonzero_twisted_power_sum w) := by
  let K := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[ℚ] L))
  have n := (F.not_dvd_iff_inertia_condition w K).2 fun σ a x => x.2 ⟨σ, (F.preserves_valuation_subring_iff_inertia w σ).1 a⟩
  rw [F.lie_word_valuation_family, F.prime_dvd_map_iff_under_dvd] at n
  obtain ⟨z, rfl⟩ : ∃ y : K, algebraMap K L y = z := ⟨⟨z, fun σ => h _ ((F.preserves_valuation_subring_iff_inertia w _).2 σ.2)⟩, rfl⟩
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hl := F.twisted_power_sum_prime w
  have := Fact.mk hl
  rw [← map_natCast (algebraMap K L)]
  simp only [← HeightOneSpectrum.valuation_liesOver L (w.under (𝓞 K)) w] at v ⊢
  refine pow_le_pow_left' ?_ _
  have v := lt_of_not_ge fun c => v.not_ge (one_le_pow_of_one_le' c _)
  have k : ¬(w.under (𝓞 K)).valuation K (F.exists_nonzero_twisted_power_sum w) ≤ WithZero.exp (-(2 : ℕ) : ℤ) := fun c => n (by
    rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_le_pow_iff_dvd] at c
    simpa using pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(F.exists_nonzero_twisted_power_sum w : ℤ)}) (w.asIdeal.under (𝓞 K)) 2
      (by simpa using hl.ne_zero) (by rwa [Ideal.map_span, Set.image_singleton, map_natCast]))
  generalize (w.under (𝓞 K)).valuation K z = a at v
  generalize (w.under (𝓞 K)).valuation K _ = b at k
  rcases eq_or_ne a 0 with rfl | a0
  · exact zero_le
  rcases eq_or_ne b 0 with rfl | exi_122
  · exact absurd zero_le k
  rw [← WithZero.exp_log a0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at v
  rw [← WithZero.exp_log exi_122, WithZero.exp_le_exp] at k
  rw [← WithZero.exp_log a0, ← WithZero.exp_log exi_122, WithZero.exp_le_exp]
  omega

theorem frobenius_scaling_of_pow_mem_subring : ∃ σ : L ≃ₐ[ℚ] L, (∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ F.exists_nonzero_twisted_power_sum w) < 1) ∧
    ∀ x, w.valuation L x ≤ 1 → (∀ ρ, preserves_valuation_subring w ρ → ρ x = x) → w.valuation L (σ x - x ^ F.exists_nonzero_twisted_power_sum w) ≤ w.valuation L (F.exists_nonzero_twisted_power_sum w) := by
  have hl := F.twisted_power_sum_prime w
  obtain ⟨σ, h⟩ := prime_norm_place_extension (K := ℚ) (w.under (𝓞 ℚ)) _ hl (by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem (w.under (𝓞 ℚ)).asIdeal).2
      (show (F.exists_nonzero_twisted_power_sum w : 𝓞 ℚ) ∈ _ from Ideal.mem_comap.2 (by rw [map_natCast]; exact (F.nat_cast_mem_of_log_bound w _).2 dvd_rfl)))
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_self, pow_one] at this
    exact ((Nat.dvd_prime hl).1 this).resolve_left (HeightOneSpectrum.one_lt_absNorm _).ne') w rfl
  have a : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x) ≤ 1 := fun x hx => by
    simpa using Valuation.map_add_le _ (h x hx).le (show w.valuation L (x ^ F.exists_nonzero_twisted_power_sum w) ≤ 1 by
      rw [map_pow]; exact pow_le_one' hx _)
  refine ⟨σ, h, fun x hx f => integral_series_of_derivative_unit w (fun ρ r => ?_) (h x hx)⟩
  have := f (σ⁻¹ * ρ * σ) fun y hy => by
    by_contra! c
    have k := a _ ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ c))
    have n : σ ((σ⁻¹ * ρ * σ) y - y) ≠ 0 := fun z => by rw [(map_eq_zero σ).1 z] at c; simp at c
    rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n)] at k
    exact (r _ (a y hy)).not_ge (by simpa using k)
  rw [map_sub, map_pow, f ρ r, show ρ (σ x) = σ x by simpa using congrArg σ this]

end
end PrimeValuations.I
