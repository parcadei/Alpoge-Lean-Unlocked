module
public import P.LogParameterIntegrality_M95130
public import P.PolynomialBoundSpec_M16620

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def degree_and_integral_coeff_bounds (P : ℚ[X]) (e H : ℕ) : Prop :=
  P.natDegree ≤ e ∧ ∀ i, ∃ z : ℤ, |z| ≤ (H : ℤ) ∧ (z : ℚ) = P.coeff i

def rational_polynomial_bounds (P : ℚ[X]) (e H : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ H ∧ degree_and_integral_coeff_bounds (Polynomial.C (m : ℚ) * P) e H

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem degree_and_integral_coeff_bounds.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : degree_and_integral_coeff_bounds P e H) (he : e ≤ e') (hH : H ≤ H') :
    degree_and_integral_coeff_bounds P e' H' := by
  refine ⟨h.1.trans he, fun i => ?_⟩
  obtain ⟨z, hz, hq⟩ := h.2 i
  exact ⟨z, hz.trans (by exact_mod_cast hH), hq⟩

theorem rational_polynomial_bounds.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : rational_polynomial_bounds P e H) (he : e ≤ e') (hH : H ≤ H') :
    rational_polynomial_bounds P e' H' := by
  obtain ⟨m, hm0, h_loc_17746, hz⟩ := h
  exact ⟨m, hm0, h_loc_17746.trans hH, hz.mono he hH⟩

theorem degree_and_integral_coeff_bounds.rational_bounds_of_degree_height {P : ℚ[X]} {e H : ℕ} (h : degree_and_integral_coeff_bounds P e H) (hH : 1 ≤ H) : rational_polynomial_bounds P e H :=
  ⟨1, one_pos, hH, by simpa using h⟩

theorem degree_height_bound_of_int_coeff (f : ℤ[X]) {H : ℕ} (h : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    degree_and_integral_coeff_bounds (f.map (Int.castRingHom ℚ)) f.natDegree H :=
  ⟨natDegree_map_le, fun i => ⟨f.coeff i, h i, by simp⟩⟩

theorem field_bound_mono_1 {F : Type} [Field F] [NumberField F] {δ δ' B : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ δ')
    (h : number_field_height_condition_11 F δ B) : number_field_height_condition_11 F δ' B := by
  intro y hy0 hy1
  have hy := h y hy0 hy1
  have hn : 0 ≤ logarithmicRadical_1 y + B := by
    by_contra hneg
    have : (1 + δ) * (logarithmicRadical_1 y + B) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith [ht_nonneg_of_number_field y]
  exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) hn)

theorem polynomial_estimate_mono_const {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (hC : C ≤ C')
    (h : rat_polynomial_number_field_condition F f ε C) : rat_polynomial_number_field_condition F f ε C' :=
  fun x hx => (h x hx).trans (by linarith)

theorem polynomial_estimate_mono_exponent {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε ε' C : ℝ} (hε : ε ≤ ε')
    (h : rat_polynomial_number_field_condition F f ε C) : rat_polynomial_number_field_condition F f ε' C := by
  intro x hx
  exact (mul_le_mul_of_nonneg_right (by linarith) (ht_nonneg_of_number_field x)).trans (h x hx)

theorem separable_invariant_le_nat_degree {f : ℚ[X]} (hf : f.Separable) :
    rational_polynomial_size f ≤ f.natDegree := by
  classical
  have hP0 : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have h_loc_4613 : {z : ℂ | aeval z f = 0} = ↑(f.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  have hcard : {z : ℂ | aeval z f = 0}.ncard = f.natDegree := by
    rw [h_loc_4613, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hf.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rw [rational_polynomial_size, ← hcard]
  exact Set.ncard_le_ncard (fun z hz => hz.1) (h_loc_4613 ▸ Finset.finite_toSet _)

theorem rational_polynomial_bounds.exists_bounded_denominator_valuation_aeval_le_one {P : ℚ[X]} {e H : ℕ} (h : rational_polynomial_bounds P e H) :
    ∃ n : ℕ, 0 < n ∧ n ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x P) ≤ 1 := by
  obtain ⟨m, hm0, h_loc_17746, exists_weighted_homogeneous_monic_relation, hcoeff⟩ := h
  refine ⟨m, hm0, h_loc_17746, fun F _ _ x v hm hx => ?_⟩
  have hvm : v.valuation F (m : F) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F), v.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hm
  have hint : aeval x (Polynomial.C (m : ℚ) * P) ∈ (v.valuation F).integer := by
    rw [aeval_eq_sum_range]
    refine Subring.sum_mem _ fun i _ => ?_
    obtain ⟨z, -, hz⟩ := hcoeff i
    rw [← hz, algebra_compatible_smul F, map_intCast, smul_eq_mul]
    refine Subring.mul_mem _ ?_ (Subring.pow_mem _ hx _)
    rw [Valuation.mem_integer_iff, ← map_intCast (algebraMap (𝓞 F) F)]
    exact v.valuation_le_one _
  rw [Valuation.mem_integer_iff, map_mul, aeval_C, map_natCast, map_mul, hvm, one_mul] at hint
  exact hint

end Corollaries_1
