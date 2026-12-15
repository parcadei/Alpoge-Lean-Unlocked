import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace polynomial_presentation_1

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def exists_column_choice_for_det_product (T : Subalgebra R K) (x : K) (hx : x ∈ T) : Subalgebra R K where
  carrier := {f | ∃ n : ℕ, x ^ n * f ∈ T}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show x ^ (n + m) * (a * b) = (x ^ n * a) * (x ^ m * b) by ring]
    exact T.mul_mem hn hm
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show x ^ (n + m) * (a + b) = x ^ m * (x ^ n * a) + x ^ n * (x ^ m * b) by ring]
    exact T.add_mem (T.mul_mem (T.pow_mem hx m) hn) (T.mul_mem (T.pow_mem hx n) hm)
  algebraMap_mem' r := ⟨0, by simp [T.algebraMap_mem r]⟩

lemma pow_le_span_bounded_monomials {T : Subalgebra R K} {x : K} (hx : x ∈ T) {f : K} {n N : ℕ} (hn : n ≤ N)
    (h : x ^ n * f ∈ T) : x ^ N * f ∈ T := by
  rw [show x ^ N * f = x ^ (N - n) * (x ^ n * f) by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]]
  exact T.mul_mem (T.pow_mem hx _) h

lemma mem_residue_set_of_plane_le (t : K) : t ∈ exists_seq_lift_with_algebraic_extension R t :=
  isIntegral_algebraMap (R := Algebra.adjoin R {t})
    (x := (⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩ : Algebra.adjoin R {t}))

lemma frame_valuation_bound_2 (x : K) (hx0 : x ≠ 0) {b : K} (hb : b ∈ exists_seq_lift_with_algebraic_extension R x⁻¹) :
    ∃ N : ℕ, x ^ N * b ∈ exists_seq_lift_with_algebraic_extension R x := by
  set P := Algebra.adjoin R {x}
  set P' := Algebra.adjoin R {x⁻¹}
  have hxP : x ∈ P := Algebra.subset_adjoin (Set.mem_singleton x)
  have hP' : P' ≤ exists_column_choice_for_det_product P x hxP := Algebra.adjoin_le (by
    rintro _ rfl
    exact ⟨1, by simp [hx0, P.one_mem]⟩)
  have hb' : IsIntegral P' b := hb
  obtain ⟨p, projection_intertwines_matrix, hpb⟩ := hb'
  have hc : ∀ i, ∃ N : ℕ, x ^ N * (p.coeff i : K) ∈ P := fun i => hP' (p.coeff i).2
  choose Nf h_loc_23878 using hc
  set N := ∑ i ∈ Finset.range (p.natDegree + 1), Nf i
  have hN : ∀ i, x ^ N * (p.coeff i : K) ∈ P := by
    intro i
    by_cases hi : i ≤ p.natDegree
    · exact pow_le_span_bounded_monomials hxP (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))) (h_loc_23878 i)
    · rw [p.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [P.zero_mem]
  refine ⟨N, ?_⟩
  set q : Polynomial K := (p.map (algebraMap P' K)).scaleRoots (x ^ N)
  have exists_weighted_homogeneous_monic_relation : (p.map (algebraMap P' K)).natDegree = p.natDegree := projection_intertwines_matrix.natDegree_map _
  have hq : q ∈ Polynomial.lifts (algebraMap P K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, exists_weighted_homogeneous_monic_relation]
    suffices h : (p.coeff i : K) * (x ^ N) ^ (p.natDegree - i) ∈ P from ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hk, show (p.coeff i : K) * (x ^ N) ^ (k + 1) = (x ^ N * p.coeff i) * (x ^ N) ^ k by
        ring]
      exact P.mul_mem (hN i) (P.pow_mem (P.pow_mem hxP N) k)
    · subst h
      simp [projection_intertwines_matrix.coeff_natDegree, P.one_mem]
    · rw [p.coeff_eq_zero_of_natDegree_lt h]
      simp [P.zero_mem]
  have hqm : q.Monic := (Polynomial.monic_scaleRoots_iff _).2 (projection_intertwines_matrix.map _)
  obtain ⟨q', h_loc_2510, -, h_monic_5⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hq hqm
  have hint : IsIntegral P (x ^ N * b) := by
    refine ⟨q', h_monic_5, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, h_loc_2510, Polynomial.scaleRoots_eval_mul,
      Polynomial.eval_map, hpb, mul_zero]
  exact hint

lemma mem_adjoin_inv_iff_mul_pow_mem (x : K) (hx0 : x ≠ 0) (f : K) :
    f ∈ exists_seq_lift_with_algebraic_extension R x ⊔ exists_seq_lift_with_algebraic_extension R x⁻¹ ↔ ∃ n : ℕ, x ^ n * f ∈ exists_seq_lift_with_algebraic_extension R x := by
  constructor
  · intro hf
    have hle : exists_seq_lift_with_algebraic_extension R x ⊔ exists_seq_lift_with_algebraic_extension R x⁻¹ ≤ exists_column_choice_for_det_product (exists_seq_lift_with_algebraic_extension R x) x (mem_residue_set_of_plane_le x) :=
      sup_le (fun g hg => ⟨0, by simpa using hg⟩) (fun g hg => frame_valuation_bound_2 x hx0 hg)
    exact hle hf
  · rintro ⟨n, hn⟩
    have hf : f = x⁻¹ ^ n * (x ^ n * f) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
    rw [hf]
    exact Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (le_sup_right (a := exists_seq_lift_with_algebraic_extension R x) (mem_residue_set_of_plane_le x⁻¹)) n)
      (le_sup_left (b := exists_seq_lift_with_algebraic_extension R x⁻¹) hn)

lemma open_immersion_of_clear_denominators (A C : Subalgebra R K) (h : A ≤ C) (x : K) (hx0 : x ≠ 0) (hx : x ∈ A)
    (hinv : x⁻¹ ∈ C) (hmem : ∀ f ∈ C, ∃ n : ℕ, x ^ n * f ∈ A) :
    AlgebraicGeometry.IsOpenImmersion (spec (Subalgebra.inclusion h).toRingHom) := by
  let _ : Algebra A C := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsLocalization.Away (⟨x, hx⟩ : A) C := by
    show IsLocalization (Submonoid.powers _) C
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (IsUnit.of_mul_eq_one (⟨x⁻¹, hinv⟩ : C)
        (Subtype.ext (mul_inv_cancel₀ hx0))).pow n
    · intro z
      obtain ⟨n, hn⟩ := hmem z z.2
      refine ⟨(⟨x ^ n * z, hn⟩, ⟨⟨x, hx⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      simp [RingHom.algebraMap_toAlgebra, mul_comm]
    · intro a b hab
      exact ⟨1, by rw [Subalgebra.inclusion_injective h hab]⟩
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (⟨x, hx⟩ : A)

end polynomial_presentation_1

theorem polynomial_presentation_1 : polynomial_aux_type := by
  intro R K _ _ _ φ hφ
  refine ⟨w_arith.SmoothCurve_1.polynomial_presentation_1.mem_adjoin_inv_iff_mul_pow_mem (R := R) φ hφ, ?_, ?_⟩
  · exact w_arith.SmoothCurve_1.polynomial_presentation_1.open_immersion_of_clear_denominators _ _ _ φ hφ
      (w_arith.SmoothCurve_1.polynomial_presentation_1.mem_residue_set_of_plane_le (R := R) φ)
      (le_sup_right (a := exists_seq_lift_with_algebraic_extension R φ) (w_arith.SmoothCurve_1.polynomial_presentation_1.mem_residue_set_of_plane_le (R := R) φ⁻¹))
      (fun f hf => (w_arith.SmoothCurve_1.polynomial_presentation_1.mem_adjoin_inv_iff_mul_pow_mem (R := R) φ hφ f).1 hf)
  · refine w_arith.SmoothCurve_1.polynomial_presentation_1.open_immersion_of_clear_denominators _ _ _ φ⁻¹ (inv_ne_zero hφ)
      (w_arith.SmoothCurve_1.polynomial_presentation_1.mem_residue_set_of_plane_le (R := R) φ⁻¹) ?_ ?_
    · rw [inv_inv]
      exact le_sup_left (b := exists_seq_lift_with_algebraic_extension R φ⁻¹) (w_arith.SmoothCurve_1.polynomial_presentation_1.mem_residue_set_of_plane_le (R := R) φ)
    · intro f hf
      have key := (w_arith.SmoothCurve_1.polynomial_presentation_1.mem_adjoin_inv_iff_mul_pow_mem (R := R) φ⁻¹ (inv_ne_zero hφ) f).1
      rw [inv_inv, sup_comm] at key
      exact key hf

end w_arith.SmoothCurve_1
