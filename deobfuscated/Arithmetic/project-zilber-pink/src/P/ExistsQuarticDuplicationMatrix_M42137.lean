import P.DifferentialGeneratingSystem_M48239

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelGeometry.Count_1.WeightedAutomorphyFactor

noncomputable section

open Filter Topology Matrix AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.AnalyticFamilies SiegelGeometry.Count_1.OrthogonalTripotentDecomposition

theorem norm_mul_vec_le_card_mul_1 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x)
    (hA : ∀ i j, ‖A i j‖ ≤ x) (v : n → ℂ) : ‖A *ᵥ v‖ ≤ Fintype.card n * x * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, x * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hx
    _ = _ := by simp [mul_assoc]

def scaled_observable_family {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) : Matrix κ (Fin K) ℂ := Matrix.of fun a j => (A a j : ℂ)

theorem expand_linear_polynomial_difference {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : polynomial_expression_bound_map_of_monomials A s = scaled_observable_family A *ᵥ s := rfl

theorem norm_le_of_injective_fraction_generators {κ : Type} [Fintype κ] {ℓ : ℕ} (G : κ → Fin ℓ → ℤ) (x : ℝ) (hx : 1 ≤ x)
    (hG : ∀ k i, |(G k i : ℝ)| ≤ x) (hinj : ∀ E, polynomial_expression_bound_map_of_monomials G E = 0 → E = 0) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * x ^ (2 * ℓ + 1) *
      ‖polynomial_expression_bound_map_of_monomials G E‖ := by
  classical
  let local_subgroup_bound : Matrix κ (Fin ℓ) ℤ := Matrix.of G
  have dif_105 : (local_subgroup_boundᵀ * local_subgroup_bound).det ≠ 0 := by
    intro h0
    obtain ⟨v, wed_100, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (local_subgroup_bound *ᵥ v) ⬝ᵥ (local_subgroup_bound *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hz,
        dotProduct_zero]
    have h2 := dotProduct_self_eq_zero.1 h1
    have h3 := hinj (fun i => (v i : ℂ)) (by
      funext k
      have : ∑ j, G k j * v j = 0 := congrFun h2 k
      show ∑ j, (G k j : ℂ) * (v j : ℂ) = 0
      exact_mod_cast this)
    apply wed_100
    funext i
    have : (v i : ℂ) = 0 := congrFun h3 i
    exact_mod_cast this
  set H : Matrix (Fin ℓ) (Fin ℓ) ℂ := (scaled_observable_family G)ᵀ * scaled_observable_family G with hH
  have h_loc_20960 : H.det = (((local_subgroup_boundᵀ * local_subgroup_bound).det : ℤ) : ℂ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [hH, scaled_observable_family, local_subgroup_bound, Matrix.mul_apply]
  have exists_normalized_moment_derivative : 1 ≤ ‖H.det‖ := by
    rw [h_loc_20960, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs dif_105
  have hco_100 : ∀ k i, ‖scaled_observable_family G k i‖ ≤ x := fun k i => by
    simpa [scaled_observable_family, Complex.norm_intCast] using hG k i
  set y : ℝ := (Fintype.card κ + 1) * x ^ 2 with hy
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hc0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hy1 : 1 ≤ y := by nlinarith
  have h_mem_1351 : ∀ i j, ‖H i j‖ ≤ y := by
    intro i j
    calc ‖H i j‖ = ‖∑ k, scaled_observable_family G k i * scaled_observable_family G k j‖ := by simp [hH, Matrix.mul_apply]
      _ ≤ ∑ k, ‖scaled_observable_family G k i * scaled_observable_family G k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : κ, x * x := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (hco_100 k i) (hco_100 k j) (norm_nonneg _) (by linarith)
      _ = Fintype.card κ * x ^ 2 := by simp [sq]
      _ ≤ y := by nlinarith
  have hadj : ∀ i j, ‖H.adjugate i j‖ ≤ ℓ.factorial * y ^ ℓ := by
    intro i j
    rw [Matrix.adjugate_apply]
    have := Matrix.det_le (A := H.updateRow j (Pi.single i 1))
      (abv := NormedField.toAbsoluteValue ℂ) (x := y) (fun a b => by
        show ‖H.updateRow j (Pi.single i 1) a b‖ ≤ y
        rw [Matrix.updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          · simpa using hy1
          · simp only [norm_zero]
            linarith
        · exact h_mem_1351 a b)
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have e : H.det • E = H.adjugate *ᵥ ((scaled_observable_family G)ᵀ *ᵥ polynomial_expression_bound_map_of_monomials G E) := by
    rw [expand_linear_polynomial_difference, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hH,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have evr_100 := norm_mul_vec_le_card_mul_1 H.adjugate _ (by positivity) hadj ((scaled_observable_family G)ᵀ *ᵥ polynomial_expression_bound_map_of_monomials G E)
  have blm_100 := norm_mul_vec_le_card_mul_1 (scaled_observable_family G)ᵀ x (by linarith) (fun i k => hco_100 k i) (polynomial_expression_bound_map_of_monomials G E)
  rw [← e, norm_smul, Fintype.card_fin] at evr_100
  calc ‖E‖ ≤ ‖H.det‖ * ‖E‖ := le_mul_of_one_le_left (norm_nonneg _) exists_normalized_moment_derivative
    _ ≤ ℓ * (ℓ.factorial * y ^ ℓ) * (Fintype.card κ * x * ‖polynomial_expression_bound_map_of_monomials G E‖) :=
        evr_100.trans (mul_le_mul_of_nonneg_left blm_100 (by positivity))
    _ = _ := by rw [hy, mul_pow, ← pow_mul]; ring

theorem norm_bound_of_injective_on_generators (κ : Type) [Fintype κ] {K ℓ : ℕ} (κ' : Fin K → Fin ℓ → ℚ) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ (A : κ → Fin K → ℤ) (T : ℝ), 1 ≤ T → (∀ k j, |(A k j : ℝ)| ≤ T) →
      (∀ E, polynomial_expression_bound_map_of_monomials A (complex_linear_map_of_rational κ' E) = 0 → E = 0) → ∀ E, ‖E‖ ≤ c * T ^ n * ‖polynomial_expression_bound_map_of_monomials A (complex_linear_map_of_rational κ' E)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin K × Fin ℓ => κ' p.1 p.2)
  choose k hk using hb
  have analytic_polynomial_condition_of_special_linear : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hk' : ∀ j i, (k (j, i) : ℂ) = ((b : ℤ) : ℂ) * (κ' j i : ℂ) := by
    intro j i
    have := hk (j, i)
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
    exact_mod_cast this
  set s : ℝ := 1 + ∑ p, |(k p : ℝ)| with hs
  have hs1 : 1 ≤ s := by
    have : 0 ≤ ∑ p, |(k p : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨(ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * s ^ (2 * ℓ + 1) *
    ‖((b : ℤ) : ℂ)‖, 2 * ℓ + 1, by positivity, fun A T hT hA hinj E => ?_⟩
  let G : κ → Fin ℓ → ℤ := fun a i => ∑ j, A a j * k (j, i)
  have hG : ∀ E, polynomial_expression_bound_map_of_monomials G E = ((b : ℤ) : ℂ) • polynomial_expression_bound_map_of_monomials A (complex_linear_map_of_rational κ' E) := by
    intro E
    funext a
    simp only [polynomial_expression_bound_map_of_monomials, G, rational_linear_map_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hk',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h := norm_le_of_injective_fraction_generators G (s * T) (one_le_mul_of_one_le_of_one_le hs1 hT) (by
    intro a i
    simp only [G, Int.cast_sum, Int.cast_mul]
    calc |∑ j, (A a j : ℝ) * (k (j, i) : ℝ)| ≤ ∑ j, |(A a j : ℝ) * (k (j, i) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (∑ i', |(k (j, i') : ℝ)|) * T := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (Finset.single_le_sum (f := fun i' => |(k (j, i') : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (hA a j) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ p, |(k p : ℝ)|) * T := by rw [← Finset.sum_mul, Fintype.sum_prod_type]
      _ ≤ s * T := by nlinarith) (fun E hE => hinj E (by
    rw [hG] at hE
    exact (smul_eq_zero.1 hE).resolve_left analytic_polynomial_condition_of_special_linear)) E
  rw [hG, norm_smul, mul_pow] at h
  refine h.trans_eq (by ring)

theorem exists_linear_projection_mod_line {r : ℕ} (e : Fin (r + 1) → ℂ) (he : e ≠ 0) :
    ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)),
      ∀ E, ∃ t : ℂ, t • e = E - ρ (B E) := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ {e})
  rw [finrank_span_singleton he, Module.finrank_fin_fun] at h1
  let φ : ((Fin (r + 1) → ℂ) ⧸ Submodule.span ℂ {e}) ≃ₗ[ℂ] (Fin r → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨ρ, hρ⟩ := (φ.toLinearMap.comp (Submodule.mkQ _)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (φ.surjective.comp (Submodule.mkQ_surjective _)))
  refine ⟨φ.toLinearMap.comp (Submodule.mkQ _), ρ, fun E => Submodule.mem_span_singleton.1 ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  apply φ.injective
  have := LinearMap.congr_fun hρ ((φ.toLinearMap.comp (Submodule.mkQ _)) E)
  rw [map_sub, map_sub, map_zero, sub_eq_zero]
  exact this.symm

theorem smul_comp_inv_smul {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B : E →ₗ[ℂ] F) (ρ : F →ₗ[ℂ] E) (b : ℝ) (hb : 0 < b) (x : E) :
    ((b : ℂ) • ρ) (((b : ℂ)⁻¹ • B) x) = ρ (B x) := by
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ this, one_smul]

theorem positive_and_scaled_bounds {r : ℕ} (w : Fin r → ℂ) (b : ℝ) (hb : 0 < b) (h : ‖w‖ ≤ b) :
    ‖(b : ℂ)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    inv_mul_le_iff₀ hb, mul_one]
  exact h

theorem one_add_sum_pos_and_ge {α : Type} (S : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 < 1 + ∑ x ∈ S, f x ∧ ∀ x ∈ S, f x ≤ 1 + ∑ x ∈ S, f x := by
  have h0 : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg fun x _ => hf x
  exact ⟨by linarith, fun x hx => by
    linarith [Finset.single_le_sum (f := f) (fun x _ => hf x) hx]⟩

theorem finite_lie_representation_condition {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : UltrafilterSpecialization K 0)
    (LieRepresentationData : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) : specialization_criterion T S LieRepresentationData False := by
  intro s' ℓ μ μ' κ κ' _ _
  have hb := fun m => one_add_sum_pos_and_ge (S m) (fun x => ‖complex_linear_map_of_rational μ' x.1‖) fun _ => norm_nonneg _
  refine ⟨ℓ, fun m => ((1 + ∑ x ∈ S m, ‖complex_linear_map_of_rational μ' x.1‖ : ℝ) : ℂ)⁻¹ • LinearMap.id,
    fun m => ((1 + ∑ x ∈ S m, ‖complex_linear_map_of_rational μ' x.1‖ : ℝ) : ℂ) • LinearMap.id, le_rfl,
    Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩,
    Eventually.of_forall fun m d ζ E h => ?_, fun h => h.elim⟩
  · rw [sub_zero]
    exact positive_and_scaled_bounds _ _ (hb m).1 ((hb m).2 x hx)
  · rw [smul_comp_inv_smul _ _ _ (hb m).1]
    simpa using h

theorem eventual_integer_coefficient_bound {K : ℕ} {ι L infinite_place_bounds_1 : Type} [Fintype infinite_place_bounds_1] (T : ℕ → ℝ) (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T) (S : UltrafilterSpecialization K 0)
    (LieRepresentationData : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) (A : ℕ → infinite_place_bounds_1 → Fin K → ℤ)
    (hA : ∀ᶠ m in IrreducibleChartCriterion, (∀ k j, |(A m k j : ℝ)| ≤ T m) ∧
      (∀ d s ζ, polynomial_expression_bound_map_of_monomials (A m) s = 0 → Bou_100 (LieRepresentationData m) d ζ → Bou_100 (LieRepresentationData m) d (ζ + s)) ∧
      ∀ x ∈ S m, ‖polynomial_expression_bound_map_of_monomials (A m) x.1‖ ≤ T m) : specialization_criterion T S LieRepresentationData True := by
  classical
  intro s' ℓ μ μ' κ κ' h_mem_1416 ⟨C, hC⟩
  rcases (hyperfilter ℕ).em (fun m => ∀ E, polynomial_expression_bound_map_of_monomials (A m) (complex_linear_map_of_rational κ' E) = 0 → E = 0) with h | h
  · obtain ⟨c, n, hc, hb⟩ := norm_bound_of_injective_on_generators infinite_place_bounds_1 κ'
    have h_mem_894 : ∀ m, 0 < T m ^ (n + 3) := fun m => pow_pos (by linarith [hT.2 m]) _
    set N := ‖LinearMap.toContinuousLinearMap (complex_linear_map_of_rational κ)‖ with hN
    have lie_103 : 0 ≤ N := norm_nonneg _
    refine ⟨ℓ, fun m => ((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • LinearMap.id,
      fun m => ((T m ^ (n + 3) : ℝ) : ℂ) • LinearMap.id, le_rfl, ?_,
      Eventually.of_forall fun m d ζ E h => ?_, fun _ _ => ⟨((n + 3 : ℕ) : ℝ),
        Eventually.of_forall fun m E => ?_⟩⟩
    · filter_upwards [h, hA, hC, hT.1.eventually_ge_atTop (c * (2 + K * (N * (2 * |C|))))]
        with m h1 h2 ⟨c0, h3⟩ h4
      by_cases hn : (S m).Nonempty
      swap
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩
      obtain ⟨x', hx'⟩ := hn
      refine ⟨_, fun x hx => by
        rw [← map_sub _ (complex_linear_map_of_rational μ' x.1) (complex_linear_map_of_rational μ' x'.1)]
        refine positive_and_scaled_bounds _ _ (h_mem_894 m) ?_
        have pol_110 := hT.2 m
        have adj_101 : 0 ≤ T m := by linarith
        have exi_122 := hb (A m) (T m) pol_110 h2.1 h1 (complex_linear_map_of_rational μ' x.1 - complex_linear_map_of_rational μ' x'.1)
        have e : polynomial_expression_bound_map_of_monomials (A m) (complex_linear_map_of_rational κ' (complex_linear_map_of_rational μ' x.1 - complex_linear_map_of_rational μ' x'.1)) = polynomial_expression_bound_map_of_monomials (A m) x.1 - polynomial_expression_bound_map_of_monomials (A m) x'.1 -
            scaled_observable_family (A m) *ᵥ complex_linear_map_of_rational κ (complex_linear_map_of_rational μ x.1 - c0 - (complex_linear_map_of_rational μ x'.1 - c0)) := by
          simp only [expand_linear_polynomial_difference, ← Matrix.mulVec_sub]
          congr 1
          have e1 := h_mem_1416 x.1
          have e2 := h_mem_1416 x'.1
          simp only [map_sub]
          rw [← eq_sub_iff_add_eq'] at e1 e2
          rw [e1, e2]
          abel
        have evr_100 : ‖complex_linear_map_of_rational μ x.1 - c0 - (complex_linear_map_of_rational μ x'.1 - c0)‖ ≤ 2 * |C| * T m := by
          have := (norm_sub_le _ _).trans (add_le_add (h3 x hx) (h3 x' hx'))
          nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) adj_101]
        have blm_100 : ‖complex_linear_map_of_rational κ (complex_linear_map_of_rational μ x.1 - c0 - (complex_linear_map_of_rational μ x'.1 - c0))‖ ≤ N * (2 * |C| * T m) :=
          ((LinearMap.toContinuousLinearMap (complex_linear_map_of_rational κ)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left evr_100 lie_103)
        have def_100 := (norm_mul_vec_le_card_mul_1 (scaled_observable_family (A m)) (T m) adj_101 (fun k j => by
          simpa [scaled_observable_family, Complex.norm_intCast] using h2.1 k j) _).trans
          (mul_le_mul_of_nonneg_left blm_100 (by positivity))
        rw [Fintype.card_fin] at def_100
        have par_102 : ‖polynomial_expression_bound_map_of_monomials (A m) (complex_linear_map_of_rational κ' (complex_linear_map_of_rational μ' x.1 - complex_linear_map_of_rational μ' x'.1))‖ ≤
            (2 + K * (N * (2 * |C|))) * T m ^ 2 := by
          rw [e]
          have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h2.2.2 x hx) (h2.2.2 x' hx'))) def_100)
          nlinarith
        calc ‖complex_linear_map_of_rational μ' x.1 - complex_linear_map_of_rational μ' x'.1‖ ≤ c * T m ^ n * ((2 + K * (N * (2 * |C|))) * T m ^ 2) :=
              exi_122.trans (mul_le_mul_of_nonneg_left par_102 (by positivity))
          _ = c * (2 + K * (N * (2 * |C|))) * T m ^ (n + 2) := by ring
          _ ≤ T m * T m ^ (n + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = T m ^ (n + 3) := by ring⟩
    · rw [smul_comp_inv_smul _ _ _ (h_mem_894 m)]
      simpa using h
    · rw [Real.rpow_natCast]
      show ‖E‖ ≤ _ * ‖((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • E‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_mem_894 m),
        mul_inv_cancel_left₀ (h_mem_894 m).ne']
  · obtain _ | r := ℓ
    · obtain ⟨m, hm⟩ := h.exists
      exact absurd (fun E _ => Subsingleton.elim _ _) hm
    have key : ∀ m, ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ))
        (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)), (¬ ∀ E, polynomial_expression_bound_map_of_monomials (A m) (complex_linear_map_of_rational κ' E) = 0 → E = 0) →
        ∀ E, polynomial_expression_bound_map_of_monomials (A m) (complex_linear_map_of_rational κ' (E - ρ (B E))) = 0 := by
      intro m
      by_cases hm : ∀ E, polynomial_expression_bound_map_of_monomials (A m) (complex_linear_map_of_rational κ' E) = 0 → E = 0
      · exact ⟨0, 0, fun h => absurd hm h⟩
      obtain ⟨e, he⟩ := not_forall.1 hm
      obtain ⟨he1, intertwine_transformed_operator⟩ := Classical.not_imp.1 he
      obtain ⟨B, ρ, hB⟩ := exists_linear_projection_mod_line e intertwine_transformed_operator
      refine ⟨B, ρ, fun _ E => ?_⟩
      obtain ⟨t, ht⟩ := hB E
      rw [← ht, map_smul, expand_linear_polynomial_difference, Matrix.mulVec_smul, ← expand_linear_polynomial_difference, he1, smul_zero]
    choose B ρ hB using key
    have hb := fun m => one_add_sum_pos_and_ge (S m) (fun x => ‖B m (complex_linear_map_of_rational μ' x.1)‖) fun _ => norm_nonneg _
    refine ⟨r, fun m => ((1 + ∑ x ∈ S m, ‖B m (complex_linear_map_of_rational μ' x.1)‖ : ℝ) : ℂ)⁻¹ • B m,
      fun m => ((1 + ∑ x ∈ S m, ‖B m (complex_linear_map_of_rational μ' x.1)‖ : ℝ) : ℂ) • ρ m, Nat.le_succ r,
      Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩, ?_, fun _ h => absurd h (by omega)⟩
    · rw [sub_zero]
      exact positive_and_scaled_bounds _ _ (hb m).1 ((hb m).2 x hx)
    · filter_upwards [h, hA] with m h1 h2 d ζ E h3
      rw [smul_comp_inv_smul _ _ _ (hb m).1]
      exact h2.2.1 _ _ _ (hB m h1 E) h3

theorem analytic_intermediate_field_bound : AnalyticFieldExtensions_1.AnalyticFamilies.intermediate_field_boundedness :=
  analytic_extension_of_exponential_coordinates AnalyticFieldExtensions_1.GL.MatrixRange_1.analytic_linear_group_condition AnalyticContinuation.analytic_family_polynomial_condition AnalyticContinuation.analytic_family_degree_bound AnalyticContinuation.analytic_level_subgroup
    AnalyticExtensions_1.analytic_family_evaluation AnalyticExtensions_1.analytic_family_specialization AnalyticExtensions_1.analytic_family_polynomial_bound AnalyticContinuation.analytic_family_coordinate_condition
    AnalyticContinuation.analytic_family_polynomial_condition_2 AnalyticExtensions_1.analytic_family_polynomial_criterion AnalyticExtensions_1.exponential_coordinate_list_holds

section
variable {K : ℕ} {ι L α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  (F : α → (Fin K → ℂ) → ℂ) (Adj_101 : ℕ → Finset (Fin K → ℂ)) (v : ℕ → (Fin K → ℂ) → ι → ℤ)
  (a : ℕ → β → α → ℂ) (R : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)

abbrev FreeGradedGenerators : ProjectiveImageCriterion where
  K := K
  ι := ι
  L := L
  CanonicalAnticommutationRelations m d ζ := BlockNormalFormConditions F (a m) ζ ∧ Bou_100 (R m) d ζ
  PairedRepresentationBounds m d ζ := ζ ∈ Adj_101 m ∧ (∃ p' ∈ Adj_101 m, d = v m p') ∧ Bou_100 (R m) (nat_matrix_cast d) ζ
  R l m ζ := MvPolynomial.bind₁ (Sum.elim MvPolynomial.X fun j => MvPolynomial.C (ζ j)) (R m l)

def indexed_complex_polynomial (d : ℕ → ι → ℤ) (m : ℕ) (l : L) : MvPolynomial (Empty ⊕ Fin K) ℂ :=
  MvPolynomial.bind₁ (Sum.elim (fun e => MvPolynomial.C (nat_matrix_cast (d m) e))
    fun j => MvPolynomial.X (Sum.inr j)) (R m l)

abbrev integer_exponent_data (d : ℕ → ι → ℤ) : ProjectiveImageCriterion where
  K := K
  ι := Empty
  L := Empty
  CanonicalAnticommutationRelations m d' ζ := BlockNormalFormConditions F (a m) ζ ∧ Bou_100 (indexed_complex_polynomial R d m) d' ζ
  PairedRepresentationBounds m _ ζ := (FreeGradedGenerators F Adj_101 v a R).PairedRepresentationBounds m (d m) ζ
  R l _ _ := l.elim

omit [Fintype ι] [DecidableEq ι] in
theorem correspondence_iff_matrix_cast (d : ℕ → ι → ℤ) (m : ℕ) (d' : Empty → ℂ) (ζ : Fin K → ℂ) :
    Bou_100 (indexed_complex_polynomial R d m) d' ζ ↔ Bou_100 (R m) (nat_matrix_cast (d m)) ζ := by
  refine forall_congr' fun l => ?_
  rw [indexed_complex_polynomial, AnalyticContinuation.eval_bind]
  have : (fun i => MvPolynomial.eval (Sum.elim d' ζ) (Sum.elim (fun e => MvPolynomial.C (nat_matrix_cast (d m) e))
      (fun j => MvPolynomial.X (Sum.inr j)) i)) = Sum.elim (nat_matrix_cast (d m)) ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem eval_relations_eq_zero_iff (m : ℕ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    (∀ l, MvPolynomial.eval d ((FreeGradedGenerators F Adj_101 v a R).R l m ζ) = 0) ↔ Bou_100 (R m) d ζ := by
  refine forall_congr' fun l => ?_
  show MvPolynomial.eval d (MvPolynomial.bind₁ _ (R m l)) = 0 ↔ _
  rw [AnalyticContinuation.eval_bind]
  have : (fun i => MvPolynomial.eval d (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (ζ j)) i)) =
      Sum.elim d ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem exists_quartic_duplication_matrix [Fintype L] [Fintype β] (κ : Type) [Fintype κ] (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (δ : ℕ)
    (h_arg_12677 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (matrix_intertwines_complexification '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q) (T : ℕ → ℝ) (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T)
    (exists_weighted_homogeneous_monic_relation : ∀ m l, (R m l).totalDegree ≤ δ)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ m, ∀ p ∈ Adj_101 m, p ∈ 𝔉 ∧ BlockNormalFormConditions F (a m) p ∧ ∀ e, |(v m p e : ℝ)| ≤ T m)
    (hA : ∀ m, ∀ p' ∈ Adj_101 m, ∃ A : κ → Fin K → ℤ, (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
      (∀ s ζ, polynomial_expression_bound_map_of_monomials A s = 0 → Bou_100 (R m) (nat_matrix_cast (v m p')) ζ → Bou_100 (R m) (nat_matrix_cast (v m p')) (ζ + s)) ∧
      ∀ p ∈ Adj_101 m, Bou_100 (R m) (nat_matrix_cast (v m p')) p → ‖polynomial_expression_bound_map_of_monomials A p‖ ≤ T m)
    (S : UltrafilterSpecialization K 0) (g : projective_image_data (FreeGradedGenerators F Adj_101 v a R)) (hR : D.specialization_growth_condition_1 (FreeGradedGenerators F Adj_101 v a R) S g) (hB : ContainsSpecialLinear_1 T S) :
    False := by
  classical
  refine D.bounded_generated_family_transfer (FreeGradedGenerators F Adj_101 v a R) T ⟨fun m d ζ h => (eval_relations_eq_zero_iff F Adj_101 v a R m d ζ).2 h.2,
    fun m d d' ζ ζ' h h' hr => ⟨h.1, h'.2.1, (eval_relations_eq_zero_iff F Adj_101 v a R m _ ζ).1 hr⟩⟩ ?_ ?_ S g hT hR hB
  · intro S g _ hR hB hM Pm δ' hd hP
    obtain ⟨S', DifferentialGeneratingSystem, h1, h2, h3, -⟩ := ultrafilter_specialization_estimate (FreeGradedGenerators F Adj_101 v a R) T S g hT hB hM F a 𝔉 c R δ h_arg_12677 hF
      exists_weighted_homogeneous_monic_relation (fun _ _ _ => Iff.rfl) (power_series_evaluation_condition_mono hR fun m x h => by
        obtain ⟨⟨h1, ⟨p', hp', h2⟩, h3⟩, -⟩ := h
        refine ⟨(exists_ad_nilpotent_eigenvector_of_row_pairings m _ h1).1, ⟨(exists_ad_nilpotent_eigenvector_of_row_pairings m _ h1).2.1, h3⟩, ?_⟩
        rw [h2]
        exact (exists_ad_nilpotent_eigenvector_of_row_pairings m _ hp').2.2) False (finite_lie_representation_condition T S R) Pm δ' hd hP
    exact ⟨S', DifferentialGeneratingSystem, h1, h2, h3⟩
  · intro S g hR hB hC
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ι → ℤ, ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, g m x = d m := Filter.Eventually.choice hC
    have key : ∀ m, ∃ A : κ → Fin K → ℤ, (∃ p' ∈ Adj_101 m, d m = v m p') →
        (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
        (∀ s ζ, polynomial_expression_bound_map_of_monomials A s = 0 → Bou_100 (R m) (nat_matrix_cast (d m)) ζ → Bou_100 (R m) (nat_matrix_cast (d m)) (ζ + s)) ∧
        ∀ p ∈ Adj_101 m, Bou_100 (R m) (nat_matrix_cast (d m)) p → ‖polynomial_expression_bound_map_of_monomials A p‖ ≤ T m := by
      intro m
      by_cases h : ∃ p' ∈ Adj_101 m, d m = v m p'
      · obtain ⟨p', hp', e⟩ := h
        obtain ⟨A, hA'⟩ := hA m p' hp'
        exact ⟨A, fun _ => e ▸ hA'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose A hA' using key
    refine analytic_intermediate_field_bound (integer_exponent_data F Adj_101 v a R d) T ⟨fun l => l.elim, fun _ _ _ _ l => l.elim,
      fun _ _ _ _ _ h _ _ => h⟩ AnalyticFieldExtensions_1.local_derivation_condition.analytic_polynomial_hypothesis_holds_2 AnalyticFieldExtensions_1.B.InvariantPairHypotheses.analytic_field_polynomial_criterion
      AnalyticFieldExtensions_1.F.AnalyticDifferential_3.analytic_polynomial_regularity_holds AnalyticFieldExtensions_1.F.AnalyticDifferential_3.analytic_extension_finset_condition ?_ S (fun _ _ e => e.elim) hT ?_ hB
    · intro S g _ hR hB hM Pm δ' hd hP
      obtain ⟨S', DifferentialGeneratingSystem, h1, h2, h3, h4⟩ := ultrafilter_specialization_estimate (integer_exponent_data F Adj_101 v a R d) T S g hT hB hM F a 𝔉 c
        (indexed_complex_polynomial R d) δ h_arg_12677 hF (fun m l => (AnalyticContinuation.total_degree_bind_linear_le _ (by
          rintro (e | j)
          · simp
          · simp) _).trans (exists_weighted_homogeneous_monic_relation m l)) (fun _ _ _ => Iff.rfl) (power_series_evaluation_condition_mono hR fun m x h =>
          ⟨(exists_ad_nilpotent_eigenvector_of_row_pairings m _ h.1.1).1, ⟨(exists_ad_nilpotent_eigenvector_of_row_pairings m _ h.1.1).2.1, (correspondence_iff_matrix_cast R d m _ _).2 h.1.2.2⟩,
            fun e => e.elim⟩) True (eventual_integer_coefficient_bound T hT S _ A (by
          filter_upwards [hR, AnalyticExtensions_1.eventually_nonempty_special_linear hT hB] with m h1 ⟨x, hx⟩
          obtain ⟨a1, a2, a3⟩ := hA' m (h1 x hx).1.2.1
          refine ⟨a1, fun d' s ζ hs h => (correspondence_iff_matrix_cast R d m _ _).2 (a2 s ζ hs ((correspondence_iff_matrix_cast R d m _ _).1 h)),
            fun y hy => a3 _ (h1 y hy).1.1 (h1 y hy).1.2.2⟩)) Pm δ' hd hP
      exact ⟨S', DifferentialGeneratingSystem, h1, h2, h3.inj, h3.base, h3.analytic_generator_condition_1, h3.zero_locus_evaluation, h3.exists_generator_eval_eq, h3.embedding_eval_eq,
        h3.zeta_emb_eq_fst, h3.generator_injective, h3.coordinate_eq_affine, h3.eventually_exists_chart, h3.coeff_derivative_recurrence, h3.chain_eq_of_comparable_steps, h3.rational_sum_not_mem_lattice, h3.length_lower_bound,
        h3.eventually_constant_on, h4 trivial, h3.encode, h3.eq_of_coefficient_map_eq⟩
    · filter_upwards [hR, hd] with m h1 h2 x hx
      have h3 : (FreeGradedGenerators F Adj_101 v a R).PairedRepresentationBounds m (d m) x.1 := h2 x hx ▸ (h1 x hx).1
      refine ⟨h3, fun ⟨d', ζ, _, blm_100, def_100, par_102, auxiliary_height_bound, _⟩ => (h1 x hx).2 ⟨d m, h3, fun _ => nat_matrix_cast (d m), ζ,
        analyticAt_const, blm_100, def_100, rfl, par_102,
        auxiliary_height_bound.mono fun s hs => ⟨hs.1, (correspondence_iff_matrix_cast R d m _ _).1 hs.2⟩, fun e e' => ?_⟩⟩
      refine ⟨MvPolynomial.X 0 - MvPolynomial.C (nat_matrix_cast (d m) e), ?_, Eventually.of_forall fun s => by simp⟩
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ => nat_matrix_cast (d m) e + 1)) h0
      simp at h1

end

end

end SiegelGeometry.Count_1.WeightedAutomorphyFactor

namespace SiegelGeometry.Count_1

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.AnalyticFamilies

theorem analytic_polynomial_comparison_holds : analytic_polynomial_comparison_1 := by
  intro K δ ι L κ α β _ _ _ _ _ F 𝔉 c h_arg_12677 hF ε hε
  classical
  by_contra eva_108
  have key := fun m : ℕ => not_exists.1 eva_108 (m : ℝ)
  simp only [not_forall, exists_prop] at key
  choose T Adj_101 v a R pol_110 exists_weighted_homogeneous_monic_relation exists_ad_nilpotent_eigenvector_of_row_pairings hA hc hno using key
  let T' : ℕ → ℝ := fun m => max (T m) m
  have hle : ∀ m, T m ≤ T' m := fun m => le_max_left _ _
  let S : UltrafilterSpecialization K 0 := fun m => (Adj_101 m).image (fun z => (z, (0 : Fin 0 → ℂ)))
  refine WeightedAutomorphyFactor.exists_quartic_duplication_matrix F Adj_101 v a R κ 𝔉 c δ h_arg_12677 hF T' ?_ exists_weighted_homogeneous_monic_relation
    (fun m p hp => ⟨(exists_ad_nilpotent_eigenvector_of_row_pairings m p hp).1, (exists_ad_nilpotent_eigenvector_of_row_pairings m p hp).2.1, fun e => ((exists_ad_nilpotent_eigenvector_of_row_pairings m p hp).2.2.2 e).trans (hle m)⟩)
    (fun m p' hp' => ?_) S (fun m x => v m x.1) ?_ ?_
  · refine ⟨?_, fun m => le_trans (pol_110 m) (hle m)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) IrreducibleChartCriterion atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · obtain ⟨A, h1, h2, h3⟩ := hA m p' hp'
    exact ⟨A, fun k j => (h1 k j).trans (hle m), h2, fun p hp h => (h3 p hp h).trans (hle m)⟩
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨hz, ⟨z, hz, rfl⟩, (exists_ad_nilpotent_eigenvector_of_row_pairings m z hz).2.2.1⟩, ?_⟩
    rintro ⟨d₀, ⟨-, ⟨p', hp', rfl⟩, -⟩, hG⟩
    exact hno m ⟨z, hz, p', hp', hG⟩
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [AnalyticCoordinateCharts.eventually_one_le_index_1] with m hm
    have hcard : (S m).card = (Adj_101 m).card :=
      Finset.card_image_of_injective _ (fun z w hzw => congrArg Prod.fst hzw)
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h_loc_17865 : 1 ≤ T m ^ ε := Real.one_le_rpow (pol_110 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) h_loc_17865
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (pol_110 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

end SiegelGeometry.Count_1
