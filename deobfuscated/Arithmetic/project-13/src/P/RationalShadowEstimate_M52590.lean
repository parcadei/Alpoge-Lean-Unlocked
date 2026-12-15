import P.ExistsValuationAdaptedCoordinates_M61759

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith w_arith.exists_symplectic_action_with_shift.Core MvPolynomial NumberField IsDedekindDomain

namespace FieldSquareIdentities

theorem eq_inv_or_neg_inv_of_mul_sq {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) : a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

theorem invariant_eq_neg_of_mul_sq_eq_one {L : Type} [Field L] [NumberField L] (w : IntegralFieldRealization L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) :
    exists_invariant_of_bounded_degree w q a = -exists_invariant_of_bounded_degree w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases eq_inv_or_neg_inv_of_mul_sq h with rfl | rfl <;> simp
  rw [exists_invariant_of_bounded_degree, exists_invariant_of_bounded_degree, valuation_pow_degree_le_of_total_degree_le, this, WithZero.log_inv, ← neg_div, valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le]
  push_cast
  rfl

theorem log_norm_eq_neg_of_mul_sq_eq_one {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases eq_inv_or_neg_inv_of_mul_sq h with rfl | rfl <;> simp

theorem unit_valuation_power_iff {L : Type} [Field L] [NumberField L] (w : IntegralFieldRealization L) (y : L) {N : ℕ}
    (hN : N ≠ 0) :
    w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
      fun h => by rw [h, one_pow]⟩

theorem height_margin_inequality {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (qua_113 : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b)
    (hY : J / (n + 2) ≤ Y) (blo_104 : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) : J / b ≤
        s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have exi_122 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have complex_block_matrix : 0 ≤ J := le_trans (by positivity) blo_104
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ exi_122 (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have pol_105 : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left pol_105 (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ exi_122]
    refine le_trans ?_ blo_104
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this exi_122.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

theorem rational_shadow_estimate (hH : prime_ideal_growth_condition G) (hS : growth_majorant_condition G) (hW : uniform_arithmetic_bounds_1 d G intertwining_operator_comparison) (hP : complement_jacobian_log_estimate)
    (hF : tensor_value_fixed_by_lift)
    (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1) {X b s r m n : ℕ}
    (S₀ : RationalShadowApproximation X b s r (projective_coefficient_polynomial d x₀))
    (hsr : s + r = d) (hs : 0 < s) (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : AbcStatement_1.ht x₀ / (n + 2) ≤ AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d)
    (blo_104 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ AbcStatement_1.ht x₀) (h_le_3757 : Real.log X ≤ AbcStatement_1.ht x₀)
    (ht : intertwining_operator_comparison (G b) m * Real.log X ≤ AbcStatement_1.ht x₀) :
    bounded_field_coordinates X (G b) S₀.exists_embedding_tensor_retraction ∨ Bou_100 (G (G b)) m (AbcStatement_1.ht x₀) S₀.exists_embedding_tensor_retraction := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, eval2_smul_of_is_homogeneous, hat, hgen, dif_105, hfr⟩
  obtain ⟨w, H, τ, reduction_parameter_condition, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen dif_105
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, h_loc_10227⟩ := hfr reduction_parameter_condition hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX eval2_smul_of_is_homogeneous ht hat
    (hH X b s r d F x₀ S₀ hd hX hb h_le_3757) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, h_le_562⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).val ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [h_le_562])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.exi_112 Empty.elim S₀.exists_embedding_tensor_retraction ϑ (w q) (β q) =
        local_tensor_height ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [ProjectiveImageCriterion.exi_112, local_tensor_height]
      refine if_congr ?_ rfl rfl
      simp only [hβ, TensorDensityOperator.val, unit_valuation_power_iff _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right (q :=
          fun a => (w q).valuation L ((H q a).exists_valuation_adapted_coordinates ζ fun i => σ i x₀) = 1)
    simp only [fun q => invariant_eq_neg_of_mul_sq_eq_one (w q) (q : Nat.Primes) (hph q), eps, log_norm_eq_neg_of_mul_sq_eq_one τ h_loc_10227,
        sub_neg_eq_add]
    exact (height_margin_inequality hs (by omega) hat.card (hn.trans hG) hY blo_104).trans hsum

end FieldSquareIdentities
open FieldSquareIdentities

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem constant_depth_weight_filtration_mono_1 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem one_mem_weight_filtration_zero_1 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ := by
  have h0 : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
    simpa using pow_mem_weight_filtration_4 (p := p) (ω := ω) (γ := 0) (Q := (0 : Pol_101 K dep)) (zero_mem _) 0
  exact constant_depth_weight_filtration_mono_1 h h0

theorem mem_mul_of_le_of_le {M M' N N' : Submodule K (Pol_101 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : Pol_101 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem weight_mul_le {ω : ι → ℝ} (γ γ' : ℝ) :
    weight_filtration_1 p dep K ω γ * weight_filtration_1 p dep K ω γ' ≤ weight_filtration_1 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_weight_filtration_add_2 hQ hR

theorem mul_mem_mul_weight_filtration {ω : ι → ℝ} {M : Submodule K (Pol_101 K dep)} {s t : ℝ} {x y : Pol_101 K dep}
    (hx : x ∈ M * weight_filtration_1 p dep K ω s) (hy : y ∈ weight_filtration_1 p dep K ω t) :
        x * y ∈ M * weight_filtration_1 p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact mem_mul_of_le_of_le le_rfl (weight_mul_le s t) this

theorem mem_mul_weight_filtration_mono_1 {ω : ι → ℝ} {M M' : Submodule K (Pol_101 K dep)} {s s' : ℝ} {x : Pol_101 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weight_filtration_1 p dep K ω s) : x ∈ M' * weight_filtration_1 p dep K ω s' :=
  mem_mul_of_le_of_le hM (constant_depth_weight_filtration_mono_1 hs) hx

theorem mem_mul_weight_filtration_2 {ω : ι → ℝ} {M : Submodule K (Pol_101 K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : Pol_101 K dep}
    (hx : x ∈ M) : x ∈ M * weight_filtration_1 p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (one_mem_weight_filtration_zero_1 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

theorem weight_filtration_product_bound_1 {N M : Submodule K (Pol_101 K dep)} (hNM : N ≤ M) {v a g Y : Pol_101 K dep}
    {k q s b : ℝ} (wed_100 : v - (1 + a * g) ∈ N * weight_filtration_1 p dep K 1 k) (ha : a ∈ weight_filtration_1 p dep K 1 1)
    (hY : Y ∈ weight_filtration_1 p dep K 1 q) (h_loc_2516 : g * Y ∈ M * weight_filtration_1 p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (h_le_5788 : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * weight_filtration_1 p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_mul_of_le_of_le le_sup_left (constant_depth_weight_filtration_mono_1 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_mul_weight_filtration_mono_1 le_sup_right hs (mul_mem_mul_weight_filtration h_loc_2516 ha)
  · exact mem_mul_weight_filtration_mono_1 (hNM.trans le_sup_right) h_le_5788 (mul_mem_mul_weight_filtration wed_100 hY)
end

section exists_finsupp_finite_place_exponents
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
end exists_finsupp_finite_place_exponents

theorem weight_filtration_estimate_1 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → Pol_101 K fun _ : ι => n} {j : ℕ}
    {x : Pol_101 K fun _ : ι => n} (h1 : x ∈ weight_filtration_1 p _ K 1 k) (h2 : x ∈ weight_filtration_1 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ associated_submodule_2 p K n k r ⊔ null p K n k r τ γ U j) * weight_filtration_1 p _
        K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem witt_associated_submodule_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k')
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (constant_depth_weight_filtration_mono_1 (Nat.cast_le.2 hk)))

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

end

end
