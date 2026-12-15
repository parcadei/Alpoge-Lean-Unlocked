module
public import P.SmallPolynomialMatrixLift_M96245

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open MvPolynomial Matrix w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33
open scoped Nat

private theorem bounded_rename_of_injective_1 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem aeval_map_int_coefficients {c ι B : Type} [CommRing B] (w : ι → B)
    (P : MvPolynomial (c ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ w)) (map_int_coefficients B P) = specialise_1 c w P := by
  rw [aeval_def, eval₂_map, specialise_1, coe_eval₂Hom]
  congr 1

private theorem specialize_rename_eq_zero {c ι B : Type} [CommRing B] (w : ι → B)
    (exists_det_difference_representation : ker_specialise_eq_map_ker_aeval) {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    specialise_1 c w (rename Sum.inr F) = 0 := by
  rw [← RingHom.mem_ker, exists_det_difference_representation c ι B w]
  exact Ideal.mem_map_of_mem _ hF

private theorem specialize_zero_of_saturated_span {c ι κ B : Type} [CommRing B] {n : ℕ} {w : ι → B}
    {h : κ → MvPolynomial ι ℤ} (hn : IsUnit (n : B))
    (hrel : ∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h))
    {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    map_int_coefficients B (rename (Sum.inr (α := c)) F) ∈ ideal_of_integer_polynomials B fun j ↦ rename Sum.inr (h j) := by
  obtain ⟨e, he⟩ := hrel F hF
  have hmem := Ideal.mem_map_of_mem (map_int_coefficients B)
    (Ideal.mem_map_of_mem (rename (Sum.inr (α := c))) he)
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp, map_nsmul, map_nsmul,
    nsmul_eq_mul] at hmem
  have hu : IsUnit ((n : MvPolynomial (c ⊕ ι) B) ^ e) := by
    simpa only [map_natCast] using (hn.map (C : B →+* MvPolynomial (c ⊕ ι) B)).pow e
  rw [Nat.cast_pow] at hmem
  exact (Ideal.unit_mul_mem_iff_mem _ hu).1 hmem

theorem polynomial_specialization_principle : polynomial_specialization_condition_112 := by
  intro h_loc_20170 exists_det_difference_representation G hG c ι κ B _ _ _ _ N n g a b w h A hgen hN hn hunit hκ hh hrel hA
  obtain ⟨m, A', hA', h_mem_503, hlift⟩ := hG g (c ⊕ ι) (Fin a) (Fin b) κ A
    (fun j ↦ rename Sum.inr (h j)) hA hκ fun j ↦
      bounded_rename_of_injective_1 Sum.inr_injective (hh j).2
  refine ⟨m, A', hA', fun v ↦ ⟨fun wed_100 ↦ ?_, ?_⟩⟩
  · choose k P hP using fun l ↦ h_loc_20170 c ι B N w hgen (v l)
    set K := ∑ l, k l
    set x : Fin b → MvPolynomial (c ⊕ ι) ℤ := fun l ↦ (N : MvPolynomial (c ⊕ ι) ℤ) ^ (K - k l) * P l
    have hx : specialise_1 c w ∘ x = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      simp only [x, Function.comp_apply, map_mul, map_pow, map_natCast, ← hP, ← mul_assoc,
        ← pow_add, Pi.smul_apply, smul_eq_mul]
      rw [Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))]
    have hAx : ∀ i, map_int_coefficients B ((A *ᵥ x) i) ∈ ideal_of_integer_polynomials B fun j ↦ rename Sum.inr (h j) := by
      intro i
      have hi : (A *ᵥ x) i ∈ RingHom.ker (specialise_1 c w) := by
        rw [RingHom.mem_ker, RingHom.map_mulVec, hx, mulVec_smul, wed_100, smul_zero, Pi.zero_apply]
      rw [exists_det_difference_representation c ι B w] at hi
      have hle : (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
          (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ) ≤
          (ideal_of_integer_polynomials B fun j ↦ rename Sum.inr (h j)).comap (map_int_coefficients B) :=
        Ideal.map_le_iff_le_comap.2 fun F hF ↦ specialize_zero_of_saturated_span hn hrel hF
      exact hle hi
    obtain ⟨z, hz⟩ := hlift B hunit (map_int_coefficients B ∘ x) fun i ↦ by
      rw [← RingHom.map_mulVec]
      exact hAx i
    set ψ : MvPolynomial (c ⊕ ι) B →+* MvPolynomial c B :=
      (aeval (Sum.elim X (C ∘ w)) : MvPolynomial (c ⊕ ι) B →ₐ[B] MvPolynomial c B).toRingHom
    have hψ : A'.map (specialise_1 c w) *ᵥ (ψ ∘ z) = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      have is_unit_of_matrix_base_change : (A'.map (map_int_coefficients B)).map ψ = A'.map (specialise_1 c w) := by
        rw [Matrix.map_map]
        exact congrArg A'.map (funext fun P ↦ aeval_map_int_coefficients w P)
      rw [← is_unit_of_matrix_base_change, ← RingHom.map_mulVec, hz, ← hx]
      exact aeval_map_int_coefficients w (x l)
    obtain ⟨u, hu⟩ := ((hN.map (C : B →+* MvPolynomial c B)).pow K)
    refine ⟨(↑u⁻¹ : MvPolynomial c B) • (ψ ∘ z), ?_⟩
    rw [mulVec_smul, hψ, smul_smul, ← map_natCast (C : B →+* MvPolynomial c B) N, ← hu,
      Units.inv_mul, one_smul]
  · rintro ⟨z, rfl⟩
    have house_zero_2 : (A * A').map (specialise_1 c w) = 0 := by
      have hle : Ideal.span (Set.range fun j ↦ rename Sum.inr (h j)) ≤
          RingHom.ker (specialise_1 c w) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨l, rfl⟩
        exact specialize_rename_eq_zero w exists_det_difference_representation (hh l).1
      exact Matrix.ext fun i j ↦ RingHom.mem_ker.1 (hle (h_mem_503 i j))
    rw [mulVec_mulVec, ← Matrix.map_mul, house_zero_2, zero_mulVec]

end w_arith.AbelianHeights_1.ExplicitInequalities_1
