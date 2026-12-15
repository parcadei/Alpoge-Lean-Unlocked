import P.ModelLiftingPrinciples_M55303

noncomputable section

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open witt_homogeneous_certificate

namespace LocalGermData
open NumberField Module Height

theorem infinite_place_inverse_sum_le_log_height {E : Type} [Field E] [NumberField E] (g : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v g)⁻¹) ≤ logHeight₁ g := by
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    (finsum_nonneg fun _ => Real.posLog_nonneg)
  rw [map_inv₀, Real.posLog_eq_log_max_one (x := (v g)⁻¹) (inv_nonneg.2 (v.1.nonneg g))]

theorem log_two_mul_prod_max_inv_rpow {ι : Type} (Z : Finset ι) (x : ι → ℝ) (c δ : ℝ) (hc : 1 ≤ c) :
    Real.log (2 * (c * ∏ z ∈ Z, (max 1 (x z)⁻¹) ^ δ)) =
      Real.log 2 + Real.log c + δ * ∑ z ∈ Z, Real.log (max 1 (x z)⁻¹) := by
  have hp : ∀ z ∈ Z, (max 1 (x z)⁻¹) ^ δ ≠ 0 := fun z _ =>
    (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) δ).ne'
  rw [Real.log_mul two_ne_zero (mul_ne_zero (by linarith) (Finset.prod_ne_zero_iff.2 hp)),
    Real.log_mul (by linarith) (Finset.prod_ne_zero_iff.2 hp), Real.log_prod hp, Finset.mul_sum]
  simp only [Real.log_rpow (lt_max_of_lt_left one_pos)]
  ring

theorem tensor_power_smul {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) (a : K)
    (ω : Ω[K⁄F]) : exists_joint_modular_model F m (a • ω) = a ^ m • exists_joint_modular_model F m ω := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, exists_joint_modular_model] using h

theorem modular_model_succ_zero {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    exists_joint_modular_model F (m + 1) (0 : Ω[K⁄F]) = 0 :=
  (PiTensorProduct.tprod K (s := fun _ : Fin (m + 1) => Ω[K⁄F])).map_coord_zero 0 rfl

theorem reflected_polynomial_derivation_bound {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (H : ℝ) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K × F, bounded_triple τ M H z ∧ polynomial_triple_condition_1 {x | (N : K) * x ∈ W} m s z) :
    local_differential_bound_1 (((N : K) * s) • exists_joint_modular_model F m (KaehlerDifferential.D F K τ)) v := by
  intro W wed_100
  obtain ⟨⟨u, d, g⟩, ⟨hD, hd, -⟩, hf⟩ := hW W wed_100
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf.elim (·.2.1) (·.2.1), u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, modular_model_succ_zero]
  · rw [hD, smul_smul, tensor_power_smul, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem prime_specialization_of_uniformizer : residue_condition_of_ramification_restriction := by
  intro G mass local_log_height m k M N hm
  have gauge := G.witt_valuation_condition_1
  have compare := G.witt_matrix_data
  have param := G.number_field_extension_condition_48
  have scale := G.exists_common_valuation_scaling
  have hδ : (0 : ℝ) < 1 := one_pos
  obtain ⟨δ', h_arg_14514⟩ : ∃ δ' : ℝ, δ' = 1 / (k * m * M + 1) := ⟨_, rfl⟩
  have global_bound_of_local_estimates_1 : (0 : ℝ) ≤ k * m * M := by positivity
  have prime_measure_eq_3 : 0 < δ' := h_arg_14514 ▸ div_pos hδ (by linarith)
  have h_le_3415 : (k * m * M : ℝ) * δ' ≤ 1 := by
    rw [h_arg_14514, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨c₀, hc₀, h_loc_18941⟩ := mass m M N δ' hm prime_measure_eq_3
  refine ⟨k * m * (Real.log 2 + Real.log c₀) + (k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b H h ha hb h_loc_13265 hcan
  obtain ⟨τ, l, Y, Z, R, hτ, hl, hY, h_mem_1290, int_109, hZc, hR, h_loc_1282, h_loc_15316⟩ := h_loc_13265
  have hH : 0 ≤ H := (Finset.sum_nonneg fun x _ => zero_le_logHeight₁ x).trans h_loc_1282
  have h_mem_1663 : IsFunctionField_1 E C.field := (G.words' E C).1
  have trace_bound_of_entry_bounds : Transcendental E τ := (param E C x τ hτ).1
  choose y h_loc_7960 h_loc_23498 h_arg_4370 using fun v : InfinitePlace E =>
    h_loc_15316 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' h_mem_917 h_arg_4000 h_arg_7310 using fun v : FinitePlace E =>
    h_loc_15316 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  choose ρ hρ h_loc_23498 using h_loc_23498
  choose ρ' h_loc_17569 h_arg_4000 using h_arg_4000
  obtain ⟨A, hA⟩ : ∃ A : InfinitePlace E → ℝ, ∀ v, A v = c₀ * ∏ z ∈ Z, (max 1 (v z.2.2)⁻¹) ^ δ' :=
    ⟨_, fun _ => rfl⟩
  have hA1 : ∀ v, 1 ≤ A v := fun v => by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le hc₀
      (Finset.one_le_prod₀ fun z _ => Real.one_le_rpow (le_max_left _ _) prime_measure_eq_3.le)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, h_mem_917 v, rfl⟩)
  have h_loc_23598 : ∀ v : InfinitePlace E, ∀ σ, InfinitePlace.mk σ = v →
      embedding_pair_size σ m (y v).1 τ ≤ ENNReal.ofReal (A v) := by
    intro v σ hσ
    have key := h_loc_18941 E C.field h_mem_1663 σ τ (y v).1 H Z trace_bound_of_entry_bounds int_109 hZc fun χ =>
      h_arg_4370 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have lie_bracket_eq_zero_of_ne : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact lie_bracket_eq_zero_of_ne
    subst hσ
    rw [hA]
    simpa only [InfinitePlace.apply] using key
  have aev_102 := scale E C x T m N h τ (fun v => (y v).1) (fun v => (y v).2) (fun v => (y' v).1)
    (fun v => (y' v).2) A hm N.pos hcan hτ hfin (fun v => ⟨h_mem_1290 _ (h_loc_7960 v), hA1 v, h_loc_23598 v⟩)
    fun v => ⟨h_mem_1290 _ (h_mem_917 v), reflected_polynomial_derivation_bound v.1 m M N τ (y' v).1 H fun W hW => by
      obtain ⟨z, hz, hfz⟩ := h_arg_7310 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
        ((gauge C.field).1 W) fun M' e he => by
          have := (hW (((M' : ℕ) : E) * e)).2 he
          show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
          simpa only [map_mul, map_natCast] using this
      exact ⟨z, hZc z hz, hfz⟩⟩
  have hcmp := compare E n n' m k N a b l (fun v => (y v).2 / ρ v) (fun v => (y' v).2 / ρ' v) hm N.pos ha hb hl
    ((hfin.image2 (· / ·) R.finite_toSet).subset (Set.range_subset_iff.2 fun v => ⟨_, ⟨v, rfl⟩, _, h_loc_17569 v, rfl⟩))
    (fun v => ⟨div_ne_zero (h_mem_1290 _ (h_loc_7960 v)).2.2 (ne_of_mem_of_not_mem (hρ v) hR), by
      obtain ⟨j, hj⟩ := h_loc_23498 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨div_ne_zero (h_mem_1290 _ (h_mem_917 v)).2.2 (ne_of_mem_of_not_mem (h_loc_17569 v) hR), h_arg_4000 v⟩
  have s0 := mul_le_mul_of_nonneg_left ((local_log_height E R _ ρ _ ρ' hR (fun v => ⟨(h_mem_1290 _ (h_loc_7960 v)).2.2, hρ v⟩)
    (fun v => ⟨(h_mem_1290 _ (h_mem_917 v)).2.2, h_loc_17569 v⟩) hfin).trans (add_le_add le_rfl h_loc_1282)) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hT : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) ≤
      finrank ℚ E * (Real.log 2 + Real.log c₀) + δ' * (M * H) := by
    have e1 : ∀ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) = v.mult *
        (Real.log 2 + Real.log c₀) + δ' * ∑ z ∈ Z, v.mult * Real.log (max 1 (v z.2.2)⁻¹) := by
      intro v
      rw [hA, log_two_mul_prod_max_inv_rpow Z (fun z => v z.2.2) c₀ δ' hc₀, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have eval2_smul_of_is_homogeneous : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, ← Finset.sum_mul, eval2_smul_of_is_homogeneous,
      ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ prime_measure_eq_3.le)
    calc ∑ z ∈ Z, ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v z.2.2)⁻¹)
        ≤ ∑ _z ∈ Z, H := Finset.sum_le_sum fun z hz => (infinite_place_inverse_sum_le_log_height z.2.2).trans (hZc z hz).2.2.2.2
      _ = Z.card * H := by simp
      _ ≤ M * H := by gcongr
  have s1 := mul_le_mul_of_nonneg_left aev_102 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have s2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ k * m)
  have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul_of_nonneg_right h_le_3415 hH
  linarith

end LocalGermData

theorem number_field_norm_principle : residue_condition_of_ramification_restriction := LocalGermData.prime_specialization_of_uniformizer

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
