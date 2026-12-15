import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace archimedean_estimate_reduction_holds

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_polynomial_relation_of_finrank_lt {F K : Type} [Field F] [Field K] [Algebra F K] (hK : IsFunctionField_1 F K) (s b : K) :
    ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧ MvPolynomial.aeval ![s, b] P = 0 := by
  obtain ⟨⟨t, -, hfin⟩, -⟩ := hK
  have h1 : Algebra.trdeg F K ≤ 1 := by
    have : Algebra.IsAlgebraic F⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsAlgebraic (Algebra.adjoin F ({t} : Set K)) K :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin F ({t} : Set K)) F⟮t⟯ K
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({t} : Set K)
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![s, b] := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra eva_108
    exact h p eva_108 hp
  have h2 := hind.cardinalMk_le_trdeg
  simp at h2
  have := h2.trans h1
  norm_num at this

theorem radical_map_maximal_ideal_of_reduced_fibers {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
    (B : Subalgebra O K)
    (h_loc_10644 : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) :
    ((IsLocalRing.maximalIdeal O).map (algebraMap O B)).IsRadical := by
  let _ : Field (O ⧸ IsLocalRing.maximalIdeal O) := Ideal.Quotient.field _
  have := h_loc_10644 (O ⧸ IsLocalRing.maximalIdeal O)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (IsLocalRing.maximalIdeal O))
    (AlgEquiv.injective _)

theorem valuation_algebra_map_lt_one {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : UniformSectionFrameBounds O W) (a : F) (ha : O.valuation a < 1) :
    W.valuation (algebraMap F K a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at ha ⊢
  rcases ha with h | h
  · left
    simp [h]
  · right
    rw [← map_inv₀, hW]
    exact h

theorem valuation_algebra_map_le_one_of_mem {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : UniformSectionFrameBounds O W) (a : F) (ha : a ∈ O) :
    W.valuation (algebraMap F K a) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).mpr ((hW a).mpr ha)

end archimedean_estimate_reduction_holds

namespace archimedean_estimate_reduction_holds

theorem addition_formula_derivatives {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W V : ValuationSubring K} (hW : UniformSectionFrameBounds O W) {B : Subalgebra O K} {s b : K}
    (hs : s ∈ B) (hb : b ∈ B) (h_mem_1894 : (B : Set K) ⊆ W) (h_loc_16392 : (B : Set K) ⊆ V)
    (hVW : ∀ x ∈ B, V.valuation x < 1 → W.valuation x < 1)
    (h_loc_12620 : ∀ a : F, a ∈ O → O.valuation a < 1 → V.valuation (algebraMap F K a) < 1)
    (h_ne_zero_245 : W.valuation s < 1) (h_le_1103 : V.valuation s = 1)
    (P : MvPolynomial (Fin 2) F) (hP0 : P ≠ 0) (hP : MvPolynomial.aeval ![s, b] P = 0) :
    ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits := by
  classical
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simpa using hP0
  obtain ⟨m₀, h_mem_2297, hm₀⟩ := Finset.exists_max_image P.support
    (fun m => O.valuation (P.coeff m)) hsupp
  have hc0 : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp h_mem_2297
  set c : (Fin 2 →₀ ℕ) → F := fun m => (P.coeff m₀)⁻¹ * P.coeff m with h_arg_12545
  have h_mem_1318 : ∀ m, c m ∈ O := by
    intro m
    by_cases hm : m ∈ P.support
    · rw [← ValuationSubring.valuation_le_one_iff, h_arg_12545, map_mul, map_inv₀]
      have hpos : O.valuation (P.coeff m₀) ≠ 0 := by simpa using hc0
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hpos), mul_one]
      exact hm₀ m hm
    · simp [h_arg_12545, MvPolynomial.notMem_support_iff.mp hm]
  have h_loc_8491 : c m₀ = 1 := inv_mul_cancel₀ hc0
  have hrel : ∑ m ∈ P.support, algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) = 0 := by
    have h1 : ∑ m ∈ P.support, algebraMap F K (P.coeff m) * s ^ (m 0) * b ^ (m 1) = 0 := by
      rw [← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two, mul_assoc]
    simp only [h_arg_12545, map_mul, mul_assoc]
    rw [← Finset.mul_sum]
    simp only [← mul_assoc, h1, mul_zero]
  set S := P.support with h_loc_17124
  set U := S.filter (fun m => O.valuation (c m) = 1) with h_arg_1752
  have hcle : ∀ m, O.valuation (c m) ≤ 1 := fun m =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (h_mem_1318 m)
  have h_loc_6260 : ∀ m ∈ S, m ∉ U → O.valuation (c m) < 1 := by
    intro m hm h_le_297
    refine lt_of_le_of_ne (hcle m) ?_
    intro h
    exact h_le_297 (Finset.mem_filter.mpr ⟨hm, h⟩)
  have h_mem_1484 : m₀ ∈ U := Finset.mem_filter.mpr ⟨h_mem_2297, by rw [h_loc_8491, map_one]⟩
  obtain ⟨m₁, h_arg_8405, hm₁⟩ := Finset.exists_min_image U (fun m => m 0) ⟨m₀, h_mem_1484⟩
  set k := m₁ 0 with h_arg_1200
  set E := U.filter (fun m => m 0 = k) with h_loc_18443
  have h_mem_1212 : m₁ ∈ E := Finset.mem_filter.mpr ⟨h_arg_8405, rfl⟩
  obtain ⟨m₂, h_arg_2513, hm₂⟩ := Finset.exists_max_image E (fun m => m 1) ⟨m₁, h_mem_1212⟩
  set e := m₂ 1 with h_arg_11472
  obtain ⟨h_arg_1163, h_arg_9565⟩ := Finset.mem_filter.mp h_arg_2513
  obtain ⟨h_arg_2482, hu1⟩ := Finset.mem_filter.mp h_arg_1163
  set u := c m₂ with h_arg_9824
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  have h_loc_11579 : u⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hu1, inv_one]
  have hvb : W.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (h_mem_1894 hb)
  have hwb : V.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (h_loc_16392 hb)
  have h_loc_13642 : ∀ m, algebraMap F K (c m) ∈ B := fun m => B.algebraMap_mem ⟨c m, h_mem_1318 m⟩
  set PolynomialSubstitution_20 := ∑ m ∈ S.filter (fun m => ¬ m 0 < k), algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1)
    with h_arg_9347
  have hsplit : s ^ k * PolynomialSubstitution_20 =
      - ∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) := by
    rw [eq_neg_iff_add_eq_zero, ← hrel, ← Finset.sum_filter_add_sum_filter_not S (fun m => m 0 < k),
      add_comm, h_arg_9347, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp hm).2
    rw [show s ^ (m 0) = s ^ k * s ^ (m 0 - k) by rw [← pow_add, Nat.add_sub_cancel' hm']]
    ring
  have h_le_1649 : V.valuation
      (∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_loc_8925, uniform_intermediate_valuation_condition_1⟩ := Finset.mem_filter.mp hm
    have h_le_297 : m ∉ U := fun h => (not_le.mpr uniform_intermediate_valuation_condition_1) (hm₁ m h)
    have h1 := h_loc_12620 (c m) (h_mem_1318 m) (h_loc_6260 m h_loc_8925 h_le_297)
    rw [map_mul, map_mul, map_pow, h_le_1103, one_pow, mul_one]
    calc V.valuation (algebraMap F K (c m)) * V.valuation (b ^ (m 1))
        ≤ V.valuation (algebraMap F K (c m)) * 1 := by
          gcongr
          rw [map_pow]
          exact pow_le_one₀ zero_le hwb
      _ < 1 := by rw [mul_one]; exact h1
  have h_mem_2180 : PolynomialSubstitution_20 ∈ B := Subalgebra.sum_mem _ fun m _ =>
    mul_mem (mul_mem (h_loc_13642 m) (pow_mem hs _)) (pow_mem hb _)
  have h_loc_20749 : V.valuation PolynomialSubstitution_20 < 1 := by
    have h : V.valuation (s ^ k * PolynomialSubstitution_20) = V.valuation PolynomialSubstitution_20 := by
      rw [map_mul, map_pow, h_le_1103, one_pow, one_mul]
    rw [← h, hsplit, Valuation.map_neg]
    exact h_le_1649
  have h_loc_18550 := hVW PolynomialSubstitution_20 h_mem_2180 h_loc_20749
  set S' := S.filter (fun m => ¬ m 0 < k) with h_arg_2607
  set f : (Fin 2 →₀ ℕ) → K := fun m => algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1) with h_arg_5757
  have h_loc_22229 := Finset.sum_filter_add_sum_filter_not S' (fun m => m 0 = k) f
  have polynomial_span_condition_holds : W.valuation (∑ m ∈ S'.filter (fun m => ¬ m 0 = k), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_loc_24826, uniform_intermediate_valuation_condition_1⟩ := Finset.mem_filter.mp hm
    have h_le_3028 : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp h_loc_24826).2
    have hpos : m 0 - k ≠ 0 := by omega
    rw [h_arg_5757, map_mul, map_mul, map_pow, map_pow]
    have ha := valuation_algebra_map_le_one_of_mem hW (c m) (h_mem_1318 m)
    have commuting_matrix_polynomial_relation : W.valuation s ^ (m 0 - k) < 1 := pow_lt_one₀ zero_le h_ne_zero_245 hpos
    have polynomial_estimate_of_embedding_weights : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ 1 * W.valuation s ^ (m 0 - k) * 1 := by gcongr
      _ < 1 := by rw [one_mul, mul_one]; exact commuting_matrix_polynomial_relation
  have hv1 : W.valuation (∑ m ∈ S'.filter (fun m => m 0 = k), f m) < 1 := by
    have h := Valuation.map_sub_lt _ (show W.valuation PolynomialSubstitution_20 < 1 from h_loc_18550) polynomial_span_condition_holds
    rwa [h_arg_9347, ← h_loc_22229, add_sub_cancel_right] at h
  set inverse_matrix_relations := S'.filter (fun m => m 0 = k) with h_arg_12403
  have h_loc_2823 := Finset.sum_filter_add_sum_filter_not inverse_matrix_relations (fun m => m 1 ≤ e) f
  have h_le_755 : W.valuation (∑ m ∈ inverse_matrix_relations.filter (fun m => ¬ m 1 ≤ e), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_ne_166, h_loc_1208⟩ := Finset.mem_filter.mp hm
    obtain ⟨h_loc_24826, uniform_intermediate_valuation_condition_1⟩ := Finset.mem_filter.mp h_ne_166
    have h_loc_8925 : m ∈ S := (Finset.mem_filter.mp h_loc_24826).1
    have h_le_297 : m ∉ U := fun h => h_loc_1208 (hm₂ m (Finset.mem_filter.mpr ⟨h, uniform_intermediate_valuation_condition_1⟩))
    have ha := valuation_algebra_map_lt_one hW (c m) (h_loc_6260 m h_loc_8925 h_le_297)
    rw [h_arg_5757, map_mul, map_mul, map_pow, map_pow]
    have commuting_matrix_polynomial_relation : W.valuation s ^ (m 0 - k) ≤ 1 := pow_le_one₀ zero_le h_ne_zero_245.le
    have polynomial_estimate_of_embedding_weights : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ W.valuation (algebraMap F K (c m)) * 1 * 1 := by gcongr
      _ < 1 := by rw [mul_one, mul_one]; exact ha
  have h_le_6051 : W.valuation (∑ m ∈ inverse_matrix_relations.filter (fun m => m 1 ≤ e), f m) < 1 := by
    have h := Valuation.map_sub_lt _ hv1 h_le_755
    rwa [← h_loc_2823, add_sub_cancel_right] at h
  set witt_places := inverse_matrix_relations.filter (fun m => m 1 ≤ e) with h_arg_5892
  have h_mem_973 : m₂ ∈ witt_places := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h_arg_2482, ?_⟩, h_arg_9565⟩,
      le_rfl⟩
    omega
  have h_mem_2545 : ∀ m ∈ witt_places, m 0 = k ∧ m 1 ≤ e := fun m hm =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2, (Finset.mem_filter.mp hm).2⟩
  let h_mem_1919 : (Fin 2 →₀ ℕ) → O := fun m => ⟨c m * u⁻¹, mul_mem (h_mem_1318 m) h_loc_11579⟩
  have h_loc_10593 : h_mem_1919 m₂ = 1 := Subtype.ext (by simp [h_mem_1919, ← h_arg_9824, mul_inv_cancel₀ hu0])
  set g : Polynomial O := ∑ m ∈ witt_places, Polynomial.C (h_mem_1919 m) * Polynomial.X ^ (m 1) with h_arg_11927
  refine ⟨g, ?_, ?_⟩
  · rw [h_arg_11927, ← Finset.add_sum_erase witt_places _ h_mem_973, h_loc_10593, map_one, one_mul]
    apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun m hm => ?_
    obtain ⟨h_loc_5390, h_arg_12264⟩ := Finset.mem_erase.mp hm
    obtain ⟨uniform_intermediate_valuation_condition_1, h_loc_1208⟩ := h_mem_2545 m h_arg_12264
    have eva_108 : m 1 ≠ e := by
      intro h
      apply h_loc_5390
      ext i
      fin_cases i
      · simp [uniform_intermediate_valuation_condition_1, h_arg_9565]
      · simp [h, h_arg_11472]
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne h_loc_1208 eva_108)
  · have hg : Polynomial.aeval b g = algebraMap F K u⁻¹ * ∑ m ∈ witt_places, f m := by
      rw [h_arg_11927, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨uniform_intermediate_valuation_condition_1, -⟩ := h_mem_2545 m hm
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, h_arg_5757]
      simp only [uniform_intermediate_valuation_condition_1, Nat.sub_self, pow_zero, mul_one]
      change algebraMap F K (c m * u⁻¹) * b ^ (m 1) = _
      rw [map_mul]
      ring
    rw [ValuationSubring.mem_nonunits_iff, hg, map_mul]
    calc W.valuation (algebraMap F K u⁻¹) * W.valuation (∑ m ∈ witt_places, f m)
        ≤ 1 * W.valuation (∑ m ∈ witt_places, f m) := by gcongr; exact valuation_algebra_map_le_one_of_mem hW _ h_loc_11579
      _ < 1 := by rw [one_mul]; exact h_le_6051

end archimedean_estimate_reduction_holds

theorem archimedean_estimate_reduction_holds : archimedean_estimate_reduction := by
  intro h_le_7493 hComp F K _ _ _ _ hK O d hO hd B θ hB
  have : IsDiscreteValuationRing O := (h_le_7493 F O hO).1
  have := hB.fin
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have := hB.exists_valuation_extension_adjoin
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  set π : B := algebraMap O B ϖ with h_arg_5047
  have h_loc_12275 : (π : K) = algebraMap F K (ϖ : F) := rfl
  have hlo_136 : (IsLocalRing.maximalIdeal O).map (algebraMap O B) = Ideal.span {π} := by
    rw [hmax, Ideal.map_span, Set.image_singleton]
  have h_loc_1568 : (Ideal.span {π}).IsRadical := hlo_136 ▸ archimedean_estimate_reduction_holds.radical_map_maximal_ideal_of_reduced_fibers O B hB.red
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    intro h
    apply hϖ.ne_zero
    have h2 : algebraMap F K (ϖ : F) = 0 := by rw [← h_loc_12275, h]; rfl
    rw [map_eq_zero_iff _ (algebraMap F K).injective] at h2
    exact Subtype.ext h2
  have h_loc_18114 : O.valuation (ϖ : F) < 1 :=
    (ValuationSubring.valuation_lt_one_iff O ϖ).mp (hmax ▸ Ideal.mem_span_singleton_self ϖ)
  have stable_subspace_of_commuting_span := Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {π})
  have hC : ∀ q ∈ (Ideal.span {π}).minimalPrimes, ∃ V : ValuationSubring K,
      (∀ f, f ∈ V ↔ ∃ a s : B, s ∉ q ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ V.nonunits ↔ a ∈ q) ∧
        IsCoatom V := by
    intro q hq
    obtain ⟨V, h1, h2, -, h4⟩ := hComp K B.toSubring π q inferInstance hB.exists_valuation_extension_adjoin uniformizer_ne_zero_1 h_loc_1568 hq
    exact ⟨V, h1, h2, h4⟩
  choose! integer_index h_arg_10587 h_arg_11736 h_arg_1239 using hC
  refine ⟨stable_subspace_of_commuting_span.toFinset.image integer_index, ?_⟩
  intro W h_le_8599 hW h_mem_1894 b hb
  have h_ne_176 : W ≠ ⊤ := by
    intro h
    apply hO
    ext a
    exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => (hW a).mp (h ▸ ValuationSubring.mem_top _)⟩
  have h_le_7903 : B.toSubring ≤ W.toSubring := fun x hx => h_mem_1894 hx
  set p : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion h_le_7903) with h_loc_5588
  have hp : ∀ x : B, x ∈ p ↔ W.valuation (x : K) < 1 := fun x =>
    ValuationSubring.valuation_lt_one_iff W (Subring.inclusion h_le_7903 x)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hπp : Ideal.span {π} ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hp π).mpr (archimedean_estimate_reduction_holds.valuation_algebra_map_lt_one hW _ h_loc_18114)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hπp
  have h_prime_14 : q.IsPrime := hq.1.1
  have h_loc_21411 : ∀ x : B, W.valuation (x : K) ≤ 1 := fun x =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (h_mem_1894 x.2)
  by_cases hpq : p ≤ q
  · exfalso
    apply h_le_8599
    have hle : integer_index q ≤ W := by
      intro f hf
      obtain ⟨a, t, ht, rfl⟩ := (h_arg_10587 q hq f).mp hf
      have ht' : W.valuation (t : K) = 1 :=
        le_antisymm (h_loc_21411 t) (not_lt.mp fun h => ht (hpq ((hp t).mpr h)))
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, ht', div_one]
      exact h_loc_21411 a
    have heq : integer_index q = W := by
      by_contra eva_108
      exact h_ne_176 ((h_arg_1239 q hq).2 W (lt_of_le_of_ne hle eva_108))
    rw [Finset.mem_image]
    exact ⟨q, stable_subspace_of_commuting_span.mem_toFinset.mpr hq, heq⟩
  · obtain ⟨s, commuting_matrix_polynomial_relation, hsq⟩ := Set.not_subset.mp hpq
    obtain ⟨P, hP0, hP⟩ := archimedean_estimate_reduction_holds.exists_polynomial_relation_of_finrank_lt hK (s : K) b
    have h_loc_16392 : (B : Set K) ⊆ integer_index q := by
      intro x hx
      refine (h_arg_10587 q hq x).mpr ⟨⟨x, hx⟩, 1, ?_, by simp⟩
      exact (Ideal.ne_top_iff_one q).mp h_prime_14.ne_top
    have hwB : ∀ x : B, (integer_index q).valuation (x : K) ≤ 1 := fun x =>
      (ValuationSubring.valuation_le_one_iff _ _).mpr (h_loc_16392 x.2)
    have hVW : ∀ x ∈ B, (integer_index q).valuation x < 1 → W.valuation x < 1 := by
      intro x hx hxv
      have h1 : (⟨x, hx⟩ : B) ∈ q := (h_arg_11736 q hq ⟨x, hx⟩).mp
        ((ValuationSubring.mem_nonunits_iff _).mpr hxv)
      exact (hp ⟨x, hx⟩).mp (hqp h1)
    have h_mem_657 : (integer_index q).valuation (π : K) < 1 := by
      have h1 : π ∈ q := hq.1.2 (Ideal.mem_span_singleton_self π)
      exact (ValuationSubring.mem_nonunits_iff _).mp ((h_arg_11736 q hq π).mpr h1)
    have h_loc_12620 : ∀ a : F, a ∈ O → O.valuation a < 1 → (integer_index q).valuation (algebraMap F K a) < 1 := by
      intro a ha hav
      have ha' : (⟨a, ha⟩ : O) ∈ Ideal.span {ϖ} := by
        rw [← hmax]
        exact (ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩).mpr hav
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'
      have hac : algebraMap F K a = (algebraMap O B c : K) * (π : K) := by
        change algebraMap F K a = algebraMap F K (c : F) * algebraMap F K (ϖ : F)
        rw [← map_mul]
        exact congrArg (algebraMap F K) (congrArg Subtype.val hc).symm
      rw [hac, map_mul]
      calc (integer_index q).valuation (algebraMap O B c : K) * (integer_index q).valuation (π : K)
          ≤ 1 * (integer_index q).valuation (π : K) := by gcongr; exact hwB _
        _ < 1 := by rw [one_mul]; exact h_mem_657
    have h_ne_zero_245 : W.valuation (s : K) < 1 := (hp s).mp commuting_matrix_polynomial_relation
    have h_le_1103 : (integer_index q).valuation (s : K) = 1 := le_antisymm (hwB s) (not_lt.mp fun h =>
      hsq ((h_arg_11736 q hq s).mp ((ValuationSubring.mem_nonunits_iff _).mpr h)))
    exact archimedean_estimate_reduction_holds.addition_formula_derivatives hW s.2 hb h_mem_1894 h_loc_16392 hVW h_loc_12620 h_ne_zero_245 h_le_1103 P hP0 hP

end w_arith.ValuedFieldExtensions_5.Scheme
