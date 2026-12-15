module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField MvPolynomial

section number_field_polynomial_hypothesis_2

variable {σ R A : Type*} [CommRing R] [CommRing A]

private noncomputable def coordinate_polynomial_component (p : MvPolynomial σ R) (i : σ) (n : ℕ) :
    MvPolynomial σ R :=
  ∑ α ∈ p.support, monomial α (p.coeff α) * X i ^ (n - α.degree)

private theorem homogenization_is_homogeneous (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) : (coordinate_polynomial_component p i n).IsHomogeneous n := by
  classical
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have h := (isHomogeneous_monomial (d := α) (p.coeff α) rfl).mul
    (isHomogeneous_X_pow i (n - α.degree))
  rwa [Nat.add_sub_cancel' hα'] at h

private theorem bounded_monic_family_eval (α : σ →₀ ℕ) (s : A) (z : σ → A) :
    (α.prod fun j e => (s * z j) ^ e) = s ^ α.degree * α.prod fun j e => z j ^ e := by
  simp only [mul_pow, Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

private theorem eval_homogenization_smul (φ : R →+* A) (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) (s : A) (z : σ → A) (hz : z i = 1) :
    eval₂ φ (fun j => s * z j) (coordinate_polynomial_component p i n) = s ^ n * eval₂ φ z p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [coordinate_polynomial_component, ← coe_eval₂Hom, map_sum, map_mul, map_pow, eval₂Hom_X',
    eval₂Hom_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have hs : s ^ n = s ^ α.degree * s ^ (n - α.degree) := by
    rw [← pow_add, Nat.add_sub_cancel' hα']
  rw [bounded_monic_family_eval, hz, mul_one, hs]
  ring

end number_field_polynomial_hypothesis_2

namespace ProperIntegralSchemeData

variable {k : Type} [Field k] (V : ProperIntegralSchemeData k)

private theorem formal_series_relation_aeval_1 (b : Fin (V.M + 1)) (p : MvPolynomial (Fin (V.M + 1)) k)
    {z : V.X} (hz : z ∈ (V.exists_chart_for_parameter_fiber b).1) :
    formal_series_relation z (aeval (fun i => V.coord i / V.coord b) p) :=
  (V.chart_relation_iff b _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩) z hz

end ProperIntegralSchemeData

private theorem is_unit_of_regular_inverse {Y : Scheme} [IsIntegral Y] {x : Y}
    {c : Y.presheaf.stalk x} {y : Y.functionField} (hc : algebraMap _ _ c = y) (hy : y ≠ 0)
    (hinv : formal_series_relation x y⁻¹) : IsUnit c := by
  obtain ⟨d, hd⟩ := hinv
  have h : c * d = 1 := IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField (by
    rw [map_mul, map_one, hc, hd, mul_inv_cancel₀ hy])
  exact isUnit_iff_exists_inv.2 ⟨d, h⟩

theorem geometric_polynomial_estimate : exists_stalk_unit_off_support := by
  intro k _ _ V D x hx
  classical
  obtain ⟨b₀, hx₀⟩ := V.exists_chart_mem x
  have h_loc_21712 : x ∉ V.X.zeroLocus (U := (V.exists_chart_for_parameter_fiber b₀).1) (D.ideal (V.exists_chart_for_parameter_fiber b₀)) := by
    rwa [← D.mem_support_iff_of_mem hx₀]
  obtain ⟨f, h_loc_4093, hfx⟩ : ∃ f ∈ D.ideal (V.exists_chart_for_parameter_fiber b₀), x ∈ V.X.basicOpen f := by
    by_contra h
    push Not at h
    exact h_loc_21712 ((Scheme.mem_zeroLocus_iff _ _ _).2 h)
  have : Nonempty (V.exists_chart_for_parameter_fiber b₀).1 := ⟨⟨x, hx₀⟩⟩
  set complex_function_space : V.K := V.X.germToFunctionField (V.exists_chart_for_parameter_fiber b₀).1 f with hfK
  have h_loc_18476 : ∀ z (hz : z ∈ (V.exists_chart_for_parameter_fiber b₀).1),
      algebraMap _ V.K (V.X.presheaf.germ (V.exists_chart_for_parameter_fiber b₀).1 z hz f) = complex_function_space := fun z hz =>
    Scheme.algebraMap_germ_eq_germToFunctionField _ hz f
  have hmem : complex_function_space ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b₀) :=
    (V.chart_relation_iff b₀ complex_function_space).1 fun z hz => ⟨_, h_loc_18476 z hz⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  replace hP : aeval (fun i => V.coord i / V.coord b₀) P = complex_function_space := hP
  obtain ⟨⟨β, hβ⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 k)) P.coeffs
  obtain ⟨Q, hQ⟩ :
      C (algebraMap (𝓞 k) k β) * P ∈
        Set.range (MvPolynomial.map (algebraMap (𝓞 k) k)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => ?_
    obtain ⟨α, hα, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ha
    rw [coeff_C_mul]
    have eva_108 : P.coeff α ≠ 0 := by
      intro h0
      rw [MvPolynomial.mem_support_iff, coeff_C_mul, h0, mul_zero] at hα
      exact hα rfl
    obtain ⟨r, hr⟩ := hint _ (MvPolynomial.coeff_mem_coeffs _ eva_108)
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  have h_ne_zero_1056 : algebraMap (𝓞 k) k β ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (𝓞 k) k)]
    exact nonZeroDivisors.ne_zero hβ
  set h_loc_7685 : V.K := algebraMap k V.K (algebraMap (𝓞 k) k β) with h_le_3678
  have h_ne_zero_891 : h_loc_7685 ≠ 0 := (map_ne_zero _).2 h_ne_zero_1056
  set n := Q.totalDegree
  have heval : ∀ m, n ≤ m → ∀ b : Fin (V.M + 1),
      aeval (fun i => V.coord i / V.coord b)
          ((coordinate_polynomial_component Q b₀ m).map (algebraMap (𝓞 k) k)) =
        (V.coord b₀ / V.coord b) ^ m * (h_loc_7685 * complex_function_space) := by
    intro m hm b
    have h_loc_24996 : (fun i => V.coord i / V.coord b) =
        fun i => V.coord b₀ / V.coord b * (V.coord i / V.coord b₀) := by
      funext i
      field_simp [V.diagonal_generator_ne_zero_1 b, V.diagonal_generator_ne_zero_1 b₀]
    rw [aeval_def, eval₂_map, h_loc_24996, eval_homogenization_smul _ _ _ hm _ _
      (div_self (V.diagonal_generator_ne_zero_1 b₀)), ← eval₂_map, ← aeval_def, hQ, map_mul, aeval_C, hP]
  have hG : (coordinate_polynomial_component Q b₀ (n + 1)).IsHomogeneous (n + 1) :=
    homogenization_is_homogeneous Q b₀ (Nat.le_succ n)
  have h_mem_691 : ∀ b z, z ∈ (V.exists_chart_for_parameter_fiber b).1 → formal_series_relation z h_loc_7685 := fun b z hz => by
    simpa [aeval_C, h_le_3678] using V.formal_series_relation_aeval_1 b (C (algebraMap (𝓞 k) k β)) hz
  refine ⟨coordinate_polynomial_component Q b₀ (n + 1), n + 1, hG, ⟨⟨n + 1, hG⟩, fun z hz b hzb => ?_⟩,
    fun b hxb => ?_⟩
  · obtain ⟨cs, hcs⟩ := (V.mem_chart_iff_exists_polynomial b z).1 hzb b₀
    by_cases h_loc_11508 : z ∈ (V.exists_chart_for_parameter_fiber b₀).1
    · have h_loc_568 := (D.mem_support_iff_of_mem h_loc_11508).1 hz
      have hfz : V.X.presheaf.germ (V.exists_chart_for_parameter_fiber b₀).1 z h_loc_11508 f ∈
          IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          ← Scheme.mem_basicOpen _ _ z h_loc_11508]
        exact (Scheme.mem_zeroLocus_iff _ _ _).1 h_loc_568 f h_loc_4093
      obtain ⟨cβ, h_loc_17461⟩ := h_mem_691 b z hzb
      refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.exists_chart_for_parameter_fiber b₀).1 z h_loc_11508 f,
        Ideal.mul_mem_left _ _ hfz, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, h_loc_17461, h_loc_18476, mul_assoc]
    · have h_mem_1828 : cs ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨d, hd⟩ := hu.exists_right_inv
        apply h_loc_11508
        refine (V.mem_chart_iff_exists_polynomial b₀ z).2 fun i => ?_
        obtain ⟨e, he⟩ := (V.mem_chart_iff_exists_polynomial b z).1 hzb i
        refine ⟨e * d, ?_⟩
        have hd' : algebraMap _ V.K d = V.coord b / V.coord b₀ := by
          have h1 : algebraMap _ V.K cs * algebraMap _ V.K d = 1 := by
            rw [← map_mul, hd, map_one]
          rw [hcs] at h1
          rw [eq_div_iff (V.diagonal_generator_ne_zero_1 b₀)]
          field_simp [V.diagonal_generator_ne_zero_1 b, V.diagonal_generator_ne_zero_1 b₀] at h1
          linear_combination h1
        rw [map_mul, he, hd']
        field_simp [V.diagonal_generator_ne_zero_1 b, V.diagonal_generator_ne_zero_1 b₀]
      obtain ⟨c₂, hc₂⟩ :=
        V.formal_series_relation_aeval_1 b ((coordinate_polynomial_component Q b₀ n).map (algebraMap (𝓞 k) k)) hzb
      refine ⟨cs * c₂, Ideal.mul_mem_right _ _ h_mem_1828, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, hcs, hc₂, heval n le_rfl b, pow_succ]
      ring
  · obtain ⟨cs, hcs⟩ := (V.mem_chart_iff_exists_polynomial b x).1 hxb b₀
    obtain ⟨cβ, h_loc_17461⟩ := h_mem_691 b x hxb
    have hus : IsUnit cs := is_unit_of_regular_inverse hcs
      (div_ne_zero (V.diagonal_generator_ne_zero_1 b₀) (V.diagonal_generator_ne_zero_1 b)) (by
        rw [inv_div]; exact (V.mem_chart_iff_exists_polynomial b₀ x).1 hx₀ b)
    have h_loc_23175 : IsUnit cβ := is_unit_of_regular_inverse h_loc_17461 h_ne_zero_891 (by
      simpa [aeval_C, h_le_3678, map_inv₀] using
        V.formal_series_relation_aeval_1 b (C (algebraMap (𝓞 k) k β)⁻¹) hxb)
    have huf : IsUnit (V.X.presheaf.germ (V.exists_chart_for_parameter_fiber b₀).1 x hx₀ f) :=
      (Scheme.mem_basicOpen _ _ x hx₀).1 hfx
    refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.exists_chart_for_parameter_fiber b₀).1 x hx₀ f,
      ((hus.pow _).mul h_loc_23175).mul huf, ?_⟩
    rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, h_loc_17461, h_loc_18476, mul_assoc]

end w_arith.V.SchemeSetting_1
