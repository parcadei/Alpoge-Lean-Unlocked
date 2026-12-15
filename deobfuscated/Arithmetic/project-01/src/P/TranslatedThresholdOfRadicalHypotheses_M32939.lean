import P.PolynomialSizeBounds_M82975
import P.ExistsNormalizedGenericPoint_M76942

noncomputable section

open MvPolynomial NumberField Module

namespace SmoothHypersurfaces_1

theorem translated_threshold_of_radical_hypotheses : bounded_weighted_eval_of_theta_compatibility → TranslatedThresholdFamily := fun st n d r d3 => by
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := NoetherianPrimeIdeals.exists_ring_model_of_galois_rat_func (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : bounded_family_indices n d → F), finrank ℚ F = r → 0 < N →
    ThetaValueCompatibility N (weighted_eval_linear y) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 → bounded_number_field_polynomial c N (weighted_eval_linear y)) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 r⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun K _ _ e N F is_compatible_lie_extension hF g => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : bounded_family_indices n d → K, weighted_eval_linear y = F := ⟨_, NoetherianPrimeIdeals.gram_form_eq_quadratic_of_sum hF⟩
  obtain ⟨q, m, a, a'⟩ := mul_vec_eq_zero_of_det_ne_zero K y
  obtain ⟨L, _, _, _, γ, l, z⟩ := hc q m K N y e is_compatible_lie_extension g a a'
  have le := b ⟨q, m, rfl⟩
  have t : (1 : ℝ) ≤ N * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 is_compatible_lie_extension) (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have w := mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg
  exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => ⟨(z α).1.imp fun _ h => ⟨h.1, h.2.1.trans w, h.2.2⟩, fun ι => ((z α).2 ι).trans w⟩⟩

end SmoothHypersurfaces_1
