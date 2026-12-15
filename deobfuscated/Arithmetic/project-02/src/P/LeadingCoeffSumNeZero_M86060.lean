import P.ModelLiftingPrinciples_M83199

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.AbsoluteValueSum
open Genus_1 Genus_1.OppositeUnipotentFactorization Function

variable {K : Type} [Field K]

private lemma finite_negative_coeff_support_1 (y : K⸨X⸩) : (support fun k : ℕ => y.coeff (-(k : ℤ))).Finite := by
  refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset ?_
  intro k hk
  have h := HahnSeries.order_le_of_coeff_ne_zero hk
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

private lemma order_and_leading_coeff_of_first_nonzero {y : K⸨X⸩} {m : ℤ} {a : K} (ha : a ≠ 0) (h1 : y.coeff m = a)
    (h2 : ∀ n < m, y.coeff n = 0) : y.order = m ∧ y.leadingCoeff = a := by
  have hm : y.coeff m ≠ 0 := h1 ▸ ha
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hm
  have hle := HahnSeries.order_le_of_coeff_ne_zero hm
  have has_independent_restrictions : m ≤ y.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (lt_of_not_ge hlt))
  have h_loc_11950 : y.order = m := le_antisymm hle has_independent_restrictions
  exact ⟨h_loc_11950, by rw [HahnSeries.leadingCoeff_eq, h_loc_11950, h1]⟩

private lemma finite_support_negative_coeff_smul (y : K⸨X⸩) (u : ℕ → K⸨X⸩) :
    (support fun k : ℕ => y.coeff (-(k : ℤ)) • u k).Finite :=
  (finite_negative_coeff_support_1 y).subset (support_smul_subset_left (fun k : ℕ => y.coeff (-(k : ℤ))) u)

private def exists_dual_tangent_expansion (u : ℕ → K⸨X⸩) : K⸨X⸩ →ₗ[K] K⸨X⸩ where
  toFun y := ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k
  map_add' y z := by
    simp only [HahnSeries.coeff_add, add_smul]
    exact finsum_add_distrib (finite_support_negative_coeff_smul y u) (finite_support_negative_coeff_smul z u)
  map_smul' c y := by
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (smul_finsum' c (finite_support_negative_coeff_smul y u)).symm

private lemma snd_eq_sum_partial_mul (u : ℕ → K⸨X⸩) (y : K⸨X⸩) :
    exists_dual_tangent_expansion u y = ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k := rfl

private lemma finsum_smul_eq_sum_of_support_subset {a : ℕ → K} {S : Finset ℕ} (hS : support a ⊆ S) (w : ℕ → K⸨X⸩) :
    ∑ᶠ k, a k • w k = ∑ k ∈ S, a k • w k :=
  finsum_eq_sum_of_support_subset _ ((support_smul_subset_left a w).trans hS)

private lemma dual_expansion_mul_finsum {u w : ℕ → K⸨X⸩} (hmul : ∀ l m, exists_dual_tangent_expansion u (w l * w m) = u l * u m)
    {a b : ℕ → K} {S T : Finset ℕ} (ha : support a ⊆ S) (hb : support b ⊆ T) :
    exists_dual_tangent_expansion u ((∑ᶠ l, a l • w l) * ∑ᶠ m, b m • w m) = (∑ᶠ l, a l • u l) * ∑ᶠ m, b m • u m := by
  rw [finsum_smul_eq_sum_of_support_subset ha, finsum_smul_eq_sum_of_support_subset hb, finsum_smul_eq_sum_of_support_subset ha, finsum_smul_eq_sum_of_support_subset hb,
    Finset.sum_mul_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∀ (c d : K) (p q : K⸨X⸩), c • p * (d • q) = (c * d) • (p * q) := fun c d p q => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    ring
  rw [e, e, map_smul, hmul]

private lemma leading_coeff_sum_ne_zero {a : ℕ → K} {w : ℕ → K⸨X⸩} {ν : K} (hν : ν ≠ 0) {S card_mul_error_le : Finset ℕ} {m : ℕ}
    (hm : a m ≠ 0) (h_loc_8925 : m ∈ S) (exists_homogeneous_specialization : m ∉ card_mul_error_le) (hmax : ∀ k ∈ S, a k ≠ 0 → k ∉ card_mul_error_le → k ≤ m)
    (hw0 : ∀ k ∈ card_mul_error_le, w k = 0)
    (hw : ∀ k ∉ card_mul_error_le, (w k).coeff (-(k : ℤ)) = ν ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (w k).coeff n = 0) :
    (∑ k ∈ S, a k • w k).order = -(m : ℤ) ∧
      (∑ k ∈ S, a k • w k).leadingCoeff = ν ^ (-(m : ℤ)) * a m := by
  refine order_and_leading_coeff_of_first_nonzero (mul_ne_zero (zpow_ne_zero _ hν) hm) ?_ ?_
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_smul, (hw m exists_homogeneous_specialization).1, smul_eq_mul, mul_comm]
    · intro k hk global_bound_of_local_estimates_1
      by_cases hak : a k = 0
      · simp [hak]
      by_cases h_lt_130 : k ∈ card_mul_error_le
      · simp [hw0 k h_lt_130]
      have hlt : k < m := lt_of_le_of_ne (hmax k hk hak h_lt_130) global_bound_of_local_estimates_1
      rw [HahnSeries.coeff_smul, (hw k h_lt_130).2 _ (by omega), smul_zero]
    · exact fun h => absurd h_loc_8925 h
  · intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hak : a k = 0
    · simp [hak]
    by_cases h_lt_130 : k ∈ card_mul_error_le
    · simp [hw0 k h_lt_130]
    have hle := hmax k hk hak h_lt_130
    rw [HahnSeries.coeff_smul, (hw k h_lt_130).2 _ (by omega), smul_zero]

theorem block_normal_form_estimate (cells : CoreHypotheses) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (C : FixedPairDecomposition F g) (hC : C.theta_value_entry_nonvanishing) (hCe : C.BlockNormalForm) (hA : C.ring = A)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (hι : local_series_growth g v ι μ) :
    ∃ (μ' : Eˣ) (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), (μ' : E) = μ ∧ has_unit_multiplier μ' Φ ∧
      ∀ f : A, ι f = Φ (f.1.map (algebraMap F E)) := by
  subst hA
  obtain ⟨hμ, h_loc_11950, -⟩ := hι
  have hmem : ∀ k, C.f k ∈ C.ring := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  set u : ℕ → E⸨X⸩ := fun k => ι ⟨C.f k, hmem k⟩ with hu
  have basis := cells.specializes_to_endomorphism_polynomial.core_identity_2
  obtain ⟨h_arg_7590, -, -, h_arg_13887, -⟩ := (basis F g C hC).2.2.2.2.2.1 E (algebraMap F E)
  set extend_local_section := C.map (algebraMap F E) with hCE
  have aeval_smul_of_homogeneous_2 : ∀ (c : F) (a : C.ring), ι (c • a) = algebraMap F E c • ι a := fun c a => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ y (hy : y ∈ C.ring), exists_dual_tangent_expansion u (y.map (algebraMap F E)) = ι ⟨y, hy⟩ := fun y hy => by
    have hb := ((basis F g C hC).1 y).1 hy
    have hS := finite_negative_coeff_support_1 y
    have hy' : (⟨y, hy⟩ : C.ring) = ∑ k ∈ hS.toFinset, y.coeff (-(k : ℤ)) • ⟨C.f k, hmem k⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [SetLike.val_smul]
      conv_lhs => rw [hb]
      rw [finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (fun k hk => by
        simp only [Set.Finite.coe_toFinset, mem_support] at hk ⊢
        intro h0
        exact hk (by rw [h0, zero_smul]))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    rw [snd_eq_sum_partial_mul, hy', map_sum, finsum_smul_eq_sum_of_support_subset (S := hS.toFinset)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [aeval_smul_of_homogeneous_2]
      rfl
    · intro k hk
      simp only [mem_support, HahnSeries.map_coeff, ne_eq, map_eq_zero] at hk
      simpa using hk
  have h_loc_4190 : ∀ p q : F⸨X⸩,
      (p * q).map (algebraMap F E) = p.map (algebraMap F E) * q.map (algebraMap F E) :=
    fun p q => HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  have h_loc_19028 : (1 : F⸨X⸩).map (algebraMap F E) = 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  have hgen : ∀ l m, exists_dual_tangent_expansion u (extend_local_section.f l * extend_local_section.f m) = u l * u m := fun l m => by
    rw [hCE]
    change exists_dual_tangent_expansion u ((C.f l).map _ * (C.f m).map _) = _
    rw [← h_loc_4190, parabolic_lie_automorphism_exp_of_nilpotent_ad _ (C.ring.mul_mem (hmem l) (hmem m)), ← map_mul]
    rfl
  have bounded_field_representation_one : exists_dual_tangent_expansion u 1 = 1 := by
    conv_lhs => rw [← h_loc_19028]
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad _ C.ring.one_mem]
    exact map_one ι
  have hmul : ∀ x y : extend_local_section.ring, exists_dual_tangent_expansion u (x.1 * y.1) = exists_dual_tangent_expansion u x.1 * exists_dual_tangent_expansion u y.1 := by
    intro x y
    have hx := ((basis E g extend_local_section h_arg_7590).1 x.1).1 x.2
    have hy := ((basis E g extend_local_section h_arg_7590).1 y.1).1 y.2
    conv_lhs => rw [hx, hy]
    exact dual_expansion_mul_finsum hgen (by rw [Set.Finite.coe_toFinset (finite_negative_coeff_support_1 x.1)])
      (by rw [Set.Finite.coe_toFinset (finite_negative_coeff_support_1 y.1)])
  let even_embedding : extend_local_section.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun f => exists_dual_tangent_expansion u f.1
      map_one' := bounded_field_representation_one
      map_mul' := hmul
      map_zero' := map_zero (exists_dual_tangent_expansion u)
      map_add' := fun x y => map_add (exists_dual_tangent_expansion u) x.1 y.1
      commutes' := fun r => by
        change exists_dual_tangent_expansion u (algebraMap E E⸨X⸩ r) = algebraMap E E⸨X⸩ r
        have hr : algebraMap E E⸨X⸩ r = r • (1 : E⸨X⸩) := by
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, HahnSeries.ofPowerSeries_C, ← HahnSeries.C_mul_eq_smul, mul_one]
        rw [hr, map_smul, bounded_field_representation_one] }
  have h_loc_3872 : ∀ f : extend_local_section.ring, even_embedding f = exists_dual_tangent_expansion u f.1 := fun f => rfl
  have h_mem_400 : ∀ k ∈ C.card_mul_error_le, extend_local_section.f k = 0 := fun k hk => by
    rw [hCE]
    change (C.f k).map _ = 0
    rw [hC.zero k hk]
    ext n
    simp
  have h_inj_122 : ∀ k ∉ C.card_mul_error_le, (C.f k).order = -(k : ℤ) ∧ (C.f k).leadingCoeff = 1 := fun k hk =>
    order_and_leading_coeff_of_first_nonzero one_ne_zero (by simpa using hC.exists_optimal_coeff_minor k hk k hk) fun n hn => by
      have := hCe k (n + k) (by omega)
      simpa [FixedPairDecomposition.c] using this
  have h_loc_19857 : ∀ k ∉ C.card_mul_error_le, (extend_local_section.f k).coeff (-(k : ℤ)) = (1 : E) ^ (-(k : ℤ)) ∧
      ∀ n < -(k : ℤ), (extend_local_section.f k).coeff n = 0 := fun k hk => by
    rw [hCE]
    refine ⟨?_, fun n hn => ?_⟩
    · change ((C.f k).map _).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := C.f k)
      rw [(h_inj_122 k hk).1, (h_inj_122 k hk).2] at h
      rw [HahnSeries.map_coeff, ← h]
      simp
    · change ((C.f k).map _).coeff _ = _
      rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [(h_inj_122 k hk).1]; exact hn), map_zero]
  have hu0 : ∀ k ∈ C.card_mul_error_le, u k = 0 := fun k hk => by
    have h0 : (⟨C.f k, hmem k⟩ : C.ring) = 0 := Subtype.ext (hC.zero k hk)
    simp only [u, h0, map_zero]
  have hwu : ∀ k ∉ C.card_mul_error_le, (u k).coeff (-(k : ℤ)) = μ ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (u k).coeff n = 0 :=
    fun k hk => by
      obtain ⟨ho, hl⟩ := h_loc_11950 ⟨C.f k, hmem k⟩
      simp only [(h_inj_122 k hk).1, (h_inj_122 k hk).2, map_one, mul_one] at ho hl
      refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
      change (ι ⟨C.f k, hmem k⟩).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := ι ⟨C.f k, hmem k⟩)
      rw [ho] at h
      rw [← h, hl]
  have h_loc_11455 : ∀ f : extend_local_section.ring, (even_embedding f).order = f.1.order ∧
      (even_embedding f).leadingCoeff = ((Units.mk0 μ hμ : Eˣ) : E) ^ f.1.order * f.1.leadingCoeff := by
    intro f
    rw [h_loc_3872, Units.val_mk0]
    by_cases eq_zero_of_rat_mul_integral : f.1 = 0
    · rw [eq_zero_of_rat_mul_integral, map_zero]
      simp
    set S := (finite_negative_coeff_support_1 f.1).toFinset
    have h_mem_1940 : support (fun k : ℕ => f.1.coeff (-(k : ℤ))) ⊆ S := by rw [Set.Finite.coe_toFinset]
    have hfE : f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • extend_local_section.f k := by
      rw [← finsum_smul_eq_sum_of_support_subset h_mem_1940]
      exact ((basis E g extend_local_section h_arg_7590).1 f.1).1 f.2
    have h_loc_149 : exists_dual_tangent_expansion u f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • u k := by
      rw [snd_eq_sum_partial_mul, finsum_smul_eq_sum_of_support_subset h_mem_1940]
    set T := S.filter fun k => k ∉ C.card_mul_error_le
    have hT : T.Nonempty := by
      by_contra hT
      apply eq_zero_of_rat_mul_integral
      rw [hfE]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_cases h_lt_130 : k ∈ C.card_mul_error_le
      · rw [h_mem_400 k h_lt_130, smul_zero]
      · exact absurd ⟨k, Finset.mem_filter.mpr ⟨hk, h_lt_130⟩⟩ hT
    have h_le_4108 := Finset.mem_filter.mp (T.max'_mem hT)
    have hm : f.1.coeff (-((T.max' hT : ℕ) : ℤ)) ≠ 0 := by
      have h := h_le_4108.1
      rwa [Set.Finite.mem_toFinset] at h
    have hmax : ∀ k ∈ S, f.1.coeff (-(k : ℤ)) ≠ 0 → k ∉ C.card_mul_error_le → k ≤ T.max' hT := fun k hk _ h_lt_130 =>
      T.le_max' k (Finset.mem_filter.mpr ⟨hk, h_lt_130⟩)
    obtain ⟨h1, h2⟩ := leading_coeff_sum_ne_zero one_ne_zero hm h_le_4108.1 h_le_4108.2 hmax h_mem_400 h_loc_19857
    obtain ⟨h3, h4⟩ := leading_coeff_sum_ne_zero hμ hm h_le_4108.1 h_le_4108.2 hmax hu0 hwu
    rw [← hfE] at h1 h2
    rw [h_loc_149, h3, h4, h1, h2]
    simp
  obtain ⟨Φ, hΦ, h_arg_6944⟩ := (cells.finite_integer_condition_3 E g extend_local_section (Units.mk0 μ hμ) h_arg_7590).2.2 even_embedding h_loc_11455
  refine ⟨Units.mk0 μ hμ, Φ, rfl, hΦ, fun f => ?_⟩
  have h := h_arg_6944 ⟨f.1.map (algebraMap F E), h_arg_13887 _ f.2⟩
  rw [h_loc_3872] at h
  rw [← h, parabolic_lie_automorphism_exp_of_nilpotent_ad _ f.2]

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.AbsoluteValueSum
