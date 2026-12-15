import P.HomogeneousSystemOfIntegralExtension_M88846
import Mathlib.Analysis.Complex.Cardinality
noncomputable section
namespace w_arith.EffectiveForm_1
namespace SubfieldCoordinates
open MvPolynomial V.SchemeSetting_1 SearchHeights_1

theorem val_174 {R : Type} [CommRing R] (v : ℕ → R) (c : Sea_100) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← val_map_ring_hom (aeval (R := ℤ) v)]; simp only [aeval_X]

theorem exists_common_denominator_of_transcendental (r : MvPolynomial ℕ ℚ) : ∃ n : ℕ, n ≠ 0 ∧ ∃ R : MvPolynomial ℕ ℤ,
    ∀ v : ℕ → ℂ, (n : ℂ) * aeval v r = aeval v R := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_nz, C a.num, fun v => ?_⟩
    have e : (a : ℂ) = a.num / a.den := Rat.cast_def a
    have hd : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    simp only [aeval_C, map_intCast, eq_intCast]
    rw [show algebraMap ℚ ℂ a = (a : ℂ) from rfl, e]
    field_simp
  | add p q hp hq =>
    obtain ⟨n₁, h₁, R₁, e₁⟩ := hp
    obtain ⟨n₂, h₂, R₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, mul_ne_zero h₁ h₂, (n₂ : MvPolynomial ℕ ℤ) * R₁ + (n₁ : MvPolynomial ℕ ℤ) * R₂, fun v => ?_⟩
    simp only [map_add, map_mul, map_natCast, ← e₁ v, ← e₂ v]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨n, h, R, e⟩ := hp
    exact ⟨n, h, R * X i, fun v => by simp only [map_mul, aeval_X, ← e v]; ring⟩

theorem exists_valuation_extension_adjoin (x : ℕ → ℂ) (z : ℂ) (hz : z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ P Q : MvPolynomial ℕ ℤ, aeval x Q ≠ 0 ∧ z * aeval x Q = aeval x P := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).mp hz
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨n, hn, R, projection_relations_vanish⟩ := exists_common_denominator_of_transcendental r
  obtain ⟨m, hm, S, logarithmic_error_bound_1⟩ := exists_common_denominator_of_transcendental s
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine ⟨(m : MvPolynomial ℕ ℤ) * R, (n : MvPolynomial ℕ ℤ) * S, ?_, ?_⟩
  · simp only [map_mul, map_natCast, ← logarithmic_error_bound_1]
    exact mul_ne_zero hn' (mul_ne_zero hm' hs)
  · simp only [map_mul, map_natCast, ← projection_relations_vanish, ← logarithmic_error_bound_1]
    field_simp

theorem exists_common_aeval_denominator (x : ℕ → ℂ) (l : List ℂ) (hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ D : MvPolynomial ℕ ℤ, aeval x D ≠ 0 ∧ ∀ z ∈ l, ∃ P : MvPolynomial ℕ ℤ, z * aeval x D = aeval x P := by
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons z l ih =>
    obtain ⟨D, hD, hP⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨P, Q, hQ, e⟩ := exists_valuation_extension_adjoin x z (hl z (by simp))
    refine ⟨Q * D, by simp [hQ, hD], fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨P * D, by simp only [map_mul]; rw [← mul_assoc, e]⟩
    · obtain ⟨P', e'⟩ := hP w hw
      exact ⟨Q * P', by simp only [map_mul]; rw [mul_left_comm, e']⟩

theorem exists_vanishing_and_nonvanishing_parameter (hc : bombieri_lang_height_bound_2) (x : ℕ → ℂ) (t : ℂ) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
      ∃ p : Sea_100, p.val (bound_of_adjoint_spectral_condition t x) = 0 ∧ ∃ t', p.val (bound_of_adjoint_spectral_condition t' x) ≠ 0 := by
  constructor
  · rintro ⟨g, hg, hgt⟩
    obtain ⟨D, hD, hP⟩ := exists_common_aeval_denominator x ((List.range (g.natDegree + 1)).map fun k => (g.coeff k : ℂ))
      fun z hz => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
        exact (g.coeff k).2
    have hP' : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (g.coeff k : ℂ) * aeval x D = aeval x P := by
      intro k
      by_cases hk : k < g.natDegree + 1
      · exact hP _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    choose P hP using hP'
    let G : MvPolynomial ℕ ℤ := ∑ k ∈ Finset.range (g.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k
    have hG : ∀ s : ℂ, aeval (bound_of_adjoint_spectral_condition s x) G = aeval x D * Polynomial.aeval s g := by
      intro s
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      simp only [G, map_sum, map_mul, map_pow, aeval_rename, aeval_X]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 : (bound_of_adjoint_spectral_condition s x ∘ Nat.succ) = x := rfl
      have e0 : bound_of_adjoint_spectral_condition s x 0 = s := rfl
      rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    obtain ⟨r, hr, -⟩ := (hc [] []).2.2.2.2.2.2 G
    have com_102 : ∀ v : ℕ → ℂ, r.val v = aeval v G := fun v => by rw [val_174, hr]
    refine ⟨r, by rw [com_102, hG, hgt, mul_zero], ?_⟩
    by_contra szp_100
    simp only [not_exists, not_not] at szp_100
    apply hg
    have h0 : g.map (algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ) = 0 := Polynomial.funext fun s => by
      have h1 := szp_100 s
      rw [com_102, hG] at h1
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.eval_zero]
      exact (mul_eq_zero.mp h1).resolve_left hD
    exact Polynomial.map_injective _ (algebraMap _ ℂ).injective (by rw [h0, Polynomial.map_zero])
  · rintro ⟨p, hp, t', ht'⟩
    refine ⟨(exists_homogeneous_dot_product (p.val X)).map (aeval (R := ℤ) (homogeneous_system_of_integral_extension x)).toRingHom, fun h0 => ht' ?_, ?_⟩
    · rw [val_174, ← aeval_mapped_homogenization, h0, map_zero]
    · rw [aeval_mapped_homogenization, ← val_174]
      exact hp

theorem exists_transcendental_outside_countable (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) (int_109 : Z.Countable) :
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t := by
  have hK : Cardinal.mk (IntermediateField.adjoin ℚ (Set.range x)) ≤ Cardinal.aleph0 := by
    refine (IntermediateField.cardinalMk_adjoin_le ℚ _).trans ?_
    have : Countable (Set.range x) := (Set.countable_range x).to_subtype
    simp only [sup_le_iff, le_refl, and_true]
    exact ⟨Cardinal.mkRat.le, Cardinal.mk_le_aleph0⟩
  have hA : {t : ℂ | IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t}.Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    exact (Algebraic.cardinalMk_le_max _ ℂ).trans (max_le hK le_rfl)
  obtain ⟨t, ht⟩ : (Z ∪ {t : ℂ | IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t})ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    exact not_countable_complex (h ▸ int_109.union hA)
  exact ⟨t, fun h => ht (Or.inl h), fun h => ht (Or.inr h)⟩

end SubfieldCoordinates
end w_arith.EffectiveForm_1
