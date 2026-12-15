module
public import P.AffinePointParameter_M57350

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField Module WeierstrassCurve

private lemma exists_place_above_prime (F : Type) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) : ∃ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, h_monic_31, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hlo_136 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hlo_136 Q
  refine ⟨⟨Q, h_monic_31.isPrime, hQb⟩, ?_⟩
  have hmem : ((p : ℤ) : ℤ) ∈ Q.under ℤ := by
    rw [← hQ.over]
    exact Ideal.subset_span rfl
  rw [Ideal.under, Ideal.mem_comap] at hmem
  have hcast : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := (map_natCast _ p).symm
  rw [hcast, HeightOneSpectrum.valuation_lt_one_iff_mem]
  simpa using hmem

private lemma one_lt_abs_norm_height_one {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)

private lemma absolute_value_comparison_nonzero {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (wed_100 : absolute_value_matches_prime w v D)
    {x : F} (hx : x ≠ 0) (hw : w.valuation F x < 1) : v (algebraMap F _ x) < 1 := by
  rw [wed_100.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hpos : 0 < finite_place_order w x := by
    rw [finite_place_order, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_lt_one_of_neg₀ (one_lt_abs_norm_height_one w) (by omega)

private lemma absolute_value_comparison_40 {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (wed_100 : absolute_value_matches_prime w v D)
    (x : F) (hw : w.valuation F x ≤ 1) : v (algebraMap F _ x) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [wed_100.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hnn : 0 ≤ finite_place_order w x := by
    rw [finite_place_order, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_le_one_of_nonpos₀ (one_lt_abs_norm_height_one w).le (by omega)

private lemma one_le_prod_of_one_le_1 {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  rw [Finset.prod_insert ha]
  have h1 := h a (Finset.mem_insert_self a s)
  have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  nlinarith

private lemma factor_le_one_of_product_eq_one {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i)
    (height_bound_prod : ∏ i ∈ s, f i = 1) {k : ℕ} (hk : k ∈ s) : f k ≤ 1 := by
  have h_mem_588 : 1 ≤ ∏ i ∈ s.erase k, f i :=
    one_le_prod_of_one_le_1 fun i hi => h i (Finset.mem_of_mem_erase hi)
  have hsplit := Finset.mul_prod_erase s f hk
  rw [height_bound_prod] at hsplit
  nlinarith [h k hk]

theorem dedekind_model_criterion : local_arithmetic_condition_1 := by
  classical
  intro h_loc_22129 h_arg_9474 h_loc_3615 h_arg_2646 h_arg_6934 h_arg_3947 h_arg_1597 F _ _ W p K hΔ hp h_le_7115 hK hj h_loc_14291
  have : Fact p.Prime := ⟨hp⟩
  have : FiniteDimensional F K := hK
  by_contra hle
  have hlt : 12 * finrank F K * finrank ℚ F < p := by omega
  obtain ⟨w, hw⟩ := exists_place_above_prime F hp
  obtain ⟨v, D, h_loc_22464⟩ := h_arg_3947 F w
  have h_loc_21870 : IsNonarchimedean v := h_loc_22464.1
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvp : v (p : AlgebraicClosure F) < 1 := by
    simpa using absolute_value_comparison_nonzero h_loc_22464 hp0 hw
  have h_loc_21985 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have hlo_110 : v (W.baseChange (AlgebraicClosure F)).c₄ ^ 3 ≤
      v (W.baseChange (AlgebraicClosure F)).Δ := by
    have h_ne_41 := absolute_value_comparison_40 h_loc_22464 (jInv_1 W) (hj w hw)
    have hpos : 0 < v (W.baseChange (AlgebraicClosure F)).Δ := v.pos h_loc_21985
    simp only [jInv_1, map_div₀, map_pow] at h_ne_41
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
      at hpos ⊢
    rwa [div_le_one hpos] at h_ne_41
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (W.baseChange (AlgebraicClosure F)).Δ
    (by norm_num : 0 < 12)
  have five_le_prime_1 : 5 ≤ p := by omega
  have bounded_field_representation_one : ∀ T : weierstrass_representation_space W, addOrderOf T = p →
      1 ≤ v (torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T) := by
    intro T hT
    rw [h_loc_22129 _ v _ δ p T h_loc_21870 h_loc_21985 hp five_le_prime_1 hvp hlo_110 hδ hT]
    exact one_le_prod_of_one_le_1 fun k _ => one_le_pow₀ (le_max_left _ _)
  obtain ⟨e, he, height_bound_prod⟩ := h_arg_1597 F W p hΔ (by omega)
  obtain ⟨T₀, hT₀, hρ⟩ := h_arg_9474 F W p K w v D e hΔ five_le_prime_1 hK hw h_loc_22464 he height_bound_prod h_loc_14291 bounded_field_representation_one hlt
  have hint : ∀ k ∈ Finset.Ico 1 p,
      v (affine_point_parameter (W.baseChange (AlgebraicClosure F)) δ (k • T₀)) ≤ 1 := by
    have h_le_5827 := le_antisymm hρ (bounded_field_representation_one T₀ hT₀)
    rw [h_loc_22129 _ v _ δ p T₀ h_loc_21870 h_loc_21985 hp five_le_prime_1 hvp hlo_110 hδ hT₀] at h_le_5827
    intro k hk
    have val_151 := factor_le_one_of_product_eq_one (fun i _ => one_le_pow₀ (le_max_left _ _)) h_le_5827 hk
    have hmax : max 1 (v (affine_point_parameter (W.baseChange (AlgebraicClosure F)) δ (k • T₀))) ≤ 1 :=
      (pow_le_one_iff_of_nonneg (zero_le_one.trans (le_max_left _ _)) (by norm_num)).mp val_151
    exact (le_max_right _ _).trans hmax
  have hlo_102 : ∀ n : ℤ, n • T₀ = 0 → (p : ℤ) ∣ n := fun n hn => by
    rw [← hT₀]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn
  have adj_101 : T₀ ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hT₀
    exact hp.one_lt.ne hT₀
  have h_loc_8855 : (1 : ℤ) • T₀ ≠ 0 := by rwa [one_zsmul]
  have hcyc := h_arg_6934 F W p K w v D T₀ hΔ hp h_le_7115 hK hw h_loc_22464 h_loc_14291 hT₀ (by
    intro σ hσ
    have hpT : p • T₀ = 0 := by rw [← hT₀]; exact addOrderOf_nsmul_eq_zero T₀
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (h_loc_14291 σ hσ.1 T₀ hpT)
    refine ⟨c, hc.symm, ?_⟩
    have h_loc_24386 : v (affine_point_parameter (W.baseChange (AlgebraicClosure F)) δ T₀) ≤ 1 := by
      simpa using hint 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hcong := h_arg_2646 F W v δ p σ T₀ c h_loc_21870 hΔ hp five_le_prime_1 hvp hδ hσ.2 hc.symm h_loc_24386
    have hinj : Function.Injective (galois_action_on_points W σ) := by
      unfold galois_action_on_points
      exact WeierstrassCurve.Affine.Point.map_injective _
    have h_loc_21023 : (c ^ 6) • T₀ ≠ 0 := by
      intro h0
      have hpc : (p : ℤ) ∣ c := Int.Prime.dvd_pow' hp (hlo_102 _ h0)
      have h_loc_6340 : c • T₀ = 0 := by
        rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hT₀]
        exact hpc
      apply adj_101
      apply hinj
      rw [← hc, h_loc_6340, map_zero]
    have hsep := h_loc_3615 _ v _ δ p T₀ h_loc_21870 h_loc_21985 hp five_le_prime_1 hvp hlo_110 hδ hT₀ hint (c ^ 6) 1 h_loc_21023 h_loc_8855
      (by rwa [one_zsmul])
    rw [one_zsmul] at hsep
    rcases hsep with h | h
    · have hz : (c ^ 6 - 1) • T₀ = 0 := by rw [sub_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hlo_102 _ hz)
      push_cast at hd
      have abv_100 : (c : ZMod p) ^ 6 = 1 := sub_eq_zero.mp hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [abv_100, one_pow]
    · have hz : (c ^ 6 + 1) • T₀ = 0 := by rw [add_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hlo_102 _ hz)
      push_cast at hd
      have abv_100 : (c : ZMod p) ^ 6 = -1 := eq_neg_of_add_eq_zero_left hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [abv_100]; ring)
  have hpos : 0 < finrank F K * finrank ℚ F :=
    Nat.mul_pos Module.finrank_pos Module.finrank_pos
  rw [Nat.mul_assoc] at hcyc hlt
  generalize finrank F K * finrank ℚ F = n at hcyc hlt hpos
  omega

end Corollaries_1
