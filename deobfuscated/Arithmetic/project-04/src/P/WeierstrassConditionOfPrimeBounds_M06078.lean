module
public import P.KroneckerReductionCurvePair_M60600
public import P.PrimeFourthRootHeightBound_M53344
public import P.HeightSubModularConstant_M75586
public import P.GaloisInvariantEstimate_M59035
public import P.PrimeNormComparison_M03569
public import P.GaloisTorsionComparison_M83530
public import P.PeriodPairSeparationOfNoHom_M06979
public import P.ModularDiscriminantEqJInv_M29589
public import P.ExistsTorsionRepresentation_M57173
public import P.HeightAlgebraMap_M65979

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma exists_prime_above_2 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q⟩, hQq.over.symm⟩

private lemma j_order_of_local_units {K : Type} [Field K] [NumberField K] (j : K) :
    ∃ u u' : K, u ≠ 0 ∧ u' ≠ 0 ∧ ht u + ht u' ≤ 2 * ht j + Real.log 3456 ∧
      ∀ q : HeightOneSpectrum (𝓞 K), finite_place_order q u = 0 → finite_place_order q u' = 0 →
        j = 0 ∨ j = 1728 ∨ (finite_place_order q j = 0 ∧ finite_place_order q (j - 1728) = 0) := by
  by_cases hj : j = 0 ∨ j = 1728
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, fun _ _ _ => hj.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    have h₁ := ht_nonneg_of_number_field j
    have h₂ : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    rw [height_singleton_le, add_zero]
    linarith
  · push Not at hj
    refine ⟨j, j - 1728, hj.1, sub_ne_zero.mpr hj.2, ?_, fun q h₁ h₂ => Or.inr (Or.inr ⟨h₁, h₂⟩)⟩
    linarith [height_sub_modular_constant_1 j]

theorem weierstrass_condition_of_prime_bounds (hT : KroneckerReductionHypotheses) (h_loc_11712 : NumberFieldBoundParameters) (h_loc_22416 : elliptic_reduction_condition_3)
    (h_loc_7162 : modular_integrality_condition) (hL : dedekind_prime_ideal_condition_2) : weierstrass_prime_fourth_root_bound := by
  classical
  intro F _ _ W₁ W₂ p h hΔ₁ h_loc_5479 h_loc_4955 hp hc hh
  have : Fact p.Prime := ⟨hp⟩
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD : 1 ≤ (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
  have h_loc_7229 : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have log_height_linear_family : 0 ≤ h := hh ▸ add_nonneg (ht_nonneg_of_number_field _) (ht_nonneg_of_number_field _)
  have exh_100 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
  obtain ⟨u₁, u₁', hu₁, h_arg_2993, h_surj_20, h_arg_9056⟩ := j_order_of_local_units (jInv_1 W₁)
  obtain ⟨finite_index_system_data, u₂', hu₂, h_arg_3223, h_surj, h_arg_2490⟩ := j_order_of_local_units (jInv_1 W₂)
  have hx : ∀ k, (![u₁, u₁', finite_index_system_data, u₂'] : Fin 4 → F) k ≠ 0 := by
    intro k; fin_cases k <;> assumption
  have hsum : ∑ k, ht ((![u₁, u₁', finite_index_system_data, u₂'] : Fin 4 → F) k) ≤ 4 * h + 4 * Real.log 3456 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  rcases prime_fourth_root_height_bound_1 h_loc_7162 _ hx h log_height_linear_family hsum p hp with h_arg_6256 |
    ⟨h_le_8525, l, q, hl, h_mem_945, mul_map_div_of_fixed, h_le_1946, hle_127, h_loc_12444, hq, h_loc_11950⟩
  · exact h_arg_6256
  obtain ⟨σ₀⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, h_ne_zero_699, polynomial_condition_6, -, -, -, he, hτ, -, hlift⟩ :=
    h_loc_11712 F W₁ W₂ σ₀ p hΔ₁ h_loc_5479 h_le_8525
  subst h_ne_zero_699 polynomial_condition_6
  have hΔ : ∀ i, (W i).Δ ≠ 0 := by
    intro i; fin_cases i; exacts [hΔ₁, h_loc_5479]
  have h_le_1906 : l % 3 = 1 := by omega
  have h_lt_43 : l % 4 = 1 := by omega
  have hj : ∀ i, (jInv_1 (W i) = 0 ∧ l % 3 = 1) ∨ (jInv_1 (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv_1 (W i) ≠ 0 ∧ jInv_1 (W i) ≠ 1728 ∧ finite_place_order q (jInv_1 (W i)) = 0 ∧
        finite_place_order q (jInv_1 (W i) - 1728) = 0) := by
    intro i
    have key : jInv_1 (W i) = 0 ∨ jInv_1 (W i) = 1728 ∨
        (finite_place_order q (jInv_1 (W i)) = 0 ∧ finite_place_order q (jInv_1 (W i) - 1728) = 0) := by
      fin_cases i
      exacts [h_arg_9056 q (h_loc_11950 0) (h_loc_11950 1), h_arg_2490 q (h_loc_11950 2) (h_loc_11950 3)]
    by_cases h0 : jInv_1 (W i) = 0
    · exact Or.inl ⟨h0, h_le_1906⟩
    by_cases h1 : jInv_1 (W i) = 1728
    · exact Or.inr (Or.inl ⟨h1, h_lt_43⟩)
    rcases key with h_loc_23187 | h_loc_21736 | hu
    exacts [absurd h_loc_23187 h0, absurd h_loc_21736 h1, Or.inr (Or.inr ⟨h0, h1, hu⟩)]
  obtain ⟨ρ₀, h_le_1312⟩ := exists_torsion_representation (L := L) (W 0) p (e 0) (he 0)
  obtain ⟨ρ₁, h_le_7006⟩ := exists_torsion_representation (L := L) (W 1) p (e 1) (he 1)
  obtain ⟨ψ, h_arg_12597, hψ⟩ := galois_torsion_comparison (W 0) (W 1) hΔ₁ h_loc_5479 p (e 0) (e 1)
    (he 0) (he 1) ρ₀ ρ₁ h_le_1312 h_le_7006 hc
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p ψ.det h_le_8525 h_arg_12597
  obtain ⟨ρ, h_ne_zero_333, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, h_le_7423, h_loc_6163, -⟩ := hτ 0
  obtain ⟨Λ₁, h_cont_51, hτ₁, -⟩ := hτ 1
  have hlo_118 : R ψ (τ 0) (τ 1) ≠ 0 := hR.ne_zero ψ (τ 0) (τ 1) rfl fun X hX _ =>
    absurd hX (period_pair_separation_of_no_hom (h_loc_4955 (ι.comp (algebraMap F L))) Λ₀ Λ₁ h_le_7423 h_cont_51 (τ 0) (τ 1) h_loc_6163 hτ₁ X)
  have h_lt_505 : ρ ≠ 0 := by
    rintro rfl
    exact hlo_118 (by rw [← h_ne_zero_333, map_zero])
  obtain ⟨w₀, hw₀⟩ := exists_prime_above_2 (L := L) q
  obtain ⟨h_loc_14500, h_loc_48⟩ := prime_norm_place_extension q l hl hq w₀ hw₀
  have h_loc_17619 := prime_norm_comparison q l hl hq w₀ hw₀ h_loc_14500 h_loc_48 ⊤ 1
    (by rw [Subgroup.index_top]) (fun _ => True) (fun _ _ => trivial)
  have h_loc_4271 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ : L ≃ₐ[F] L, finite_place_automorphism_condition l w σ ∧ True},
      local_weierstrass_bound_1 p A N ρ (algebraMap F L (jInv_1 (W 0))) (algebraMap F L (jInv_1 (W 1))) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ, hσ, -⟩
    have hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[F] L)
        (e i v) = e i (((![(ρ₀ σ : Matrix (Fin 2) (Fin 2) (ZMod p)), (ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p))] :
          Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p)) i).mulVec v) := by
      intro i v; fin_cases i; exacts [h_le_1312 σ v, h_le_7006 σ v]
    convert kronecker_reduction_curve_pair_1 hT ι p h_le_8525 W hΔ e he τ hτ hR ψ rfl h_arg_12597 ρ h_ne_zero_333 h_lt_505 l hl h_mem_945 mul_map_div_of_fixed
      h_loc_12444 q hq hj w hw σ hσ _ hM (Or.inl (hψ σ)) using 1
    ring
  have h_loc_3471 := galois_invariant_estimate h_loc_22416 ρ (algebraMap F L (jInv_1 (W 0))) (algebraMap F L (jInv_1 (W 1))) p N A hp
    hR.pos.1 hR.pole h_lt_505 hbase ?_ q _ (fun w hw => hw.1) _
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)) h_loc_4271 1 h_loc_17619
  · rw [height_algebra_map, height_algebra_map, ← hh, hq] at h_loc_3471
    rw [h_loc_7229] at hle_127 ⊢
    refine floor_quarter_power_log_bound _ _ h p l hd hD log_height_linear_family hp.two_le h_mem_945 hle_127 ?_
    have hX : 0 ≤ h + Real.log p ^ 3 := add_nonneg log_height_linear_family (pow_nonneg (Real.log_natCast_nonneg p) 3)
    have h_mem_828 : 0 ≤ (finrank ℚ F : ℝ) * (h + Real.log p ^ 3) := mul_nonneg (Nat.cast_nonneg _) hX
    push_cast at h_loc_3471
    nlinarith
  · intro σ
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_lt_404⟩ := hconj σ
    rw [h_lt_404, ← hj₁, ← hj₂]
    exact hR.size ψ' τ₁ τ₂ hψ'

end Corollaries_1
