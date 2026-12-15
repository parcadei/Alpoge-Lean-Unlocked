import P.EquivariantRadialContraction_M02876

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E
namespace ProjectiveVarieties_1.W
theorem h_loc_11657.valuation_of_independent_coordinates {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : IsDiscreteValuationRing (v.valuation K).valuationSubring :=
  inferInstance
theorem h_loc_11657.exists_computable_growth_exponent (up : valuation_subfield_condition) : ∃ U : ℕ → ℕ, Computable U ∧ ∀ (a b : ℕ) (c κ : ℕ → ℕ → ℕ → ℕ), EffectiveCase_1.BoundedFiltration a b c →
    (∀ N d r, 1 ≤ r → ∃ σ, N + d ≤ σ ∧ U σ ≤ κ N d r ∧ c N (U σ) r ≤ κ N d r) → ShafarevichVarieties_2.BoundedFiltration a b κ := by
  obtain ⟨U, hU, h⟩ := up
  refine ⟨U, hU, fun a b c κ w k N n d K _ _ S => ?_⟩
  obtain ⟨σ, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := k N d (finrank ℚ K) finrank_pos
  have c0 : 0 ≤ SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _))
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have l := mul_le_mul_of_nonneg_right (Nat.cast_le.2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection) c0
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := w N n (U σ) K S
  exact ⟨T, t1.trans (Real.exp_le_exp.2 l), fun J m => (t2 J m).imp fun G g => ⟨g.1, fun f x => ⟨(g.2 f x).1.totalDegree_le.trans mul_106, fun α => ((g.2 f x).2 α).trans l⟩⟩,
    fun I m ln g => matrix_submodule_bound_combined I (h σ N n d a b K I shifted_commutator_sandwich_eq_zero m).1 ln fun v x => (h σ N n d a b K I shifted_commutator_sandwich_eq_zero m).2 _ (h_loc_11657.valuation_of_independent_coordinates v) (g v x)⟩
theorem valuation_extension_of_positive_bound : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → number_field_ideal_hypothesis_1 → valuation_subfield_condition → GeometricAuxiliaryHypotheses := by
  intro _ k cm up
  obtain ⟨U, hU, h⟩ := h_loc_11657.exists_computable_growth_exponent up
  have c : ∀ g, Computable g → Computable fun σ => g (σ + U σ) + U σ := fun g x => ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1
  constructor <;> rintro ⟨G, hG, w⟩ <;> obtain ⟨g, x, m, l⟩ := cm G hG
  · exact ⟨_, c g x, fun a a0 => h a 0 _ _ (w a a0) fun N d r r1 => ⟨N + d + a, le_self_add, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
      Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩⟩
  · exact ⟨_, c g x, fun a b a0 exi_122 => h a b _ _ (w a b a0 exi_122) fun N d r _ => ⟨N + d + a + b + r, by omega, le_add_self, ((l _).trans (m (by omega))).trans le_self_add⟩⟩
end ProjectiveVarieties_1.W
