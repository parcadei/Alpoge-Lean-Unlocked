module
public import P.BoundedPolynomialSubspaceMono_M67376
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem exists_monic_polynomial_relation_2 {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {ι : Type*} (w : ι → A)
    (hint : ∀ a : A, ∃ ν : Polynomial (MvPolynomial ι ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom a ν = 0) :
    ∃ y D : A, D ≠ 0 ∧ D ∈ Algebra.adjoin ℂ (Set.range w) ∧
      ∀ F : A, ∃ k : ℕ, D ^ k * F ∈ Algebra.adjoin ℂ (insert y (Set.range w)) := by
  classical
  let L := FractionRing A
  let K : IntermediateField ℂ L := IntermediateField.adjoin ℂ (Set.range (algebraMap A L ∘ w))
  have h_le_8713 : ∀ r : ℂ, ∀ E : IntermediateField K L, algebraMap ℂ L r ∈ E := fun r E => by
    rw [IsScalarTower.algebraMap_apply ℂ K L]
    exact E.algebraMap_mem _
  have h_integrable_37 : ∀ a : A, IsIntegral K (algebraMap A L a) := by
    intro a
    obtain ⟨ν, hm, hν⟩ := hint a
    let ρ : MvPolynomial ι ℂ →+* K := (MvPolynomial.aeval fun i =>
      (⟨algebraMap A L (w i), IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩ : K)).toRingHom
    refine ⟨ν.map ρ, hm.map ρ, ?_⟩
    have hcomp : (algebraMap K L).comp ρ = (algebraMap A L).comp (MvPolynomial.aeval w).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C, ρ]
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      · simp [ρ]
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hν, map_zero]
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  have h_iff_13 : ∀ a : A, a ∈ Algebra.adjoin ℂ (s : Set A) := fun a => hs ▸ Algebra.mem_top
  let S : Set L := algebraMap A L '' (s : Set A)
  have szp_100 : ∀ a : A, algebraMap A L a ∈ IntermediateField.adjoin K S := by
    intro a
    induction h_iff_13 a using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply]
      exact h_le_8713 r _
    | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
    | mul x z _ _ hx hz => rw [map_mul]; exact mul_mem hx hz
  have htop : IntermediateField.adjoin K S = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (szp_100 a) (szp_100 b)
  have h_finite_95 : Finite S := (s.finite_toSet.image _).to_subtype
  have hfin : FiniteDimensional K L := by
    have := IntermediateField.finiteDimensional_adjoin (K := K) (S := S)
      (by rintro _ ⟨a, _, rfl⟩; exact h_integrable_37 a)
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have h_loc_11376 : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h_loc_11647 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have h_finite_46 : Finite (IntermediateField K L) :=
    Field.finite_intermediateField_of_exists_primitive_element K L (Field.exists_primitive_element K L)
  have aeval_smul_of_homogeneous_2 : ∀ (c : ℂ) (a : A), algebraMap A L (c • a) = algebraMap ℂ L c * algebraMap A L a := by
    intro c a
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have step : ∀ y a : A, ∃ c : ℂ, algebraMap A L y ∈ IntermediateField.adjoin K {algebraMap A L (y + c • a)} ∧
      algebraMap A L a ∈ IntermediateField.adjoin K {algebraMap A L (y + c • a)} := by
    intro y a
    obtain ⟨c, c', eva_108, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun c : ℂ => IntermediateField.adjoin K {algebraMap A L (y + c • a)})
    set E := IntermediateField.adjoin K {algebraMap A L (y + c • a)}
    have h1 : algebraMap A L (y + c • a) ∈ E := IntermediateField.mem_adjoin_simple_self K _
    have h2 : algebraMap A L (y + c' • a) ∈ E := by
      rw [heq]
      exact IntermediateField.mem_adjoin_simple_self K _
    have ha : algebraMap A L a ∈ E := by
      have hc : (c - c' : ℂ) ≠ 0 := sub_ne_zero.2 eva_108
      have : algebraMap A L a = algebraMap ℂ L (c - c')⁻¹ *
          (algebraMap A L (y + c • a) - algebraMap A L (y + c' • a)) := by
        rw [map_add, map_add, aeval_smul_of_homogeneous_2, aeval_smul_of_homogeneous_2, add_sub_add_left_eq_sub, ← sub_mul, ← map_sub, ← mul_assoc,
          ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rw [this]
      exact mul_mem (h_le_8713 _ E) (sub_mem h1 h2)
    refine ⟨c, ?_, ha⟩
    have : algebraMap A L y = algebraMap A L (y + c • a) - algebraMap ℂ L c * algebraMap A L a := by
      rw [map_add, aeval_smul_of_homogeneous_2, add_sub_cancel_right]
    rw [this]
    exact sub_mem h1 (mul_mem (h_le_8713 c E) ha)
  have hgen : ∀ t : Finset A, ∃ y : A, ∀ a ∈ t,
      algebraMap A L a ∈ IntermediateField.adjoin K {algebraMap A L y} := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert b t _ ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨c, h1, h2⟩ := step y b
      refine ⟨y + c • b, fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact h2
      · exact (IntermediateField.adjoin_simple_le_iff.2 h1) (hy a ha)
  obtain ⟨y, hy⟩ := hgen s
  set Y := algebraMap A L y
  have hY : ∀ z : L, z ∈ Algebra.adjoin K {Y} := by
    intro z
    have hle : IntermediateField.adjoin K S ≤ IntermediateField.adjoin K {Y} := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact hy a ha
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (h_integrable_37 y).isAlgebraic]
    exact hle (htop ▸ IntermediateField.mem_top)
  let T : Subalgebra ℂ L := Algebra.adjoin ℂ (Set.range (algebraMap A L ∘ w))
  let U : Subalgebra ℂ L := Algebra.adjoin ℂ (insert Y (Set.range (algebraMap A L ∘ w)))
  have hTU : T ≤ U := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hQ : ∀ z ∈ Algebra.adjoin K {Y}, ∃ d ∈ T, d ≠ 0 ∧ d * z ∈ U := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, one_mem _, one_ne_zero, by rw [one_mul]; exact Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    | algebraMap k =>
      obtain ⟨r, hr, t, ht, hk⟩ := IntermediateField.mem_adjoin_iff_div.1 k.2
      by_cases exc_101 : t = 0
      · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
        rw [IntermediateField.algebraMap_apply, hk, exc_101, div_zero, mul_zero]
        exact zero_mem _
      · refine ⟨t, ht, exc_101, ?_⟩
        rw [IntermediateField.algebraMap_apply, hk, mul_div_cancel₀ _ exc_101]
        exact hTU hr
    | add x z _ _ hx hz =>
      obtain ⟨d₁, hd₁, h_arg_4363, h₁⟩ := hx
      obtain ⟨d₂, hd₂, h_arg_7720, h₂⟩ := hz
      refine ⟨d₁ * d₂, mul_mem hd₁ hd₂, mul_ne_zero h_arg_4363 h_arg_7720, ?_⟩
      rw [show d₁ * d₂ * (x + z) = d₂ * (d₁ * x) + d₁ * (d₂ * z) by ring]
      exact add_mem (mul_mem (hTU hd₂) h₁) (mul_mem (hTU hd₁) h₂)
    | mul x z _ _ hx hz =>
      obtain ⟨d₁, hd₁, h_arg_4363, h₁⟩ := hx
      obtain ⟨d₂, hd₂, h_arg_7720, h₂⟩ := hz
      refine ⟨d₁ * d₂, mul_mem hd₁ hd₂, mul_ne_zero h_arg_4363 h_arg_7720, ?_⟩
      rw [show d₁ * d₂ * (x * z) = (d₁ * x) * (d₂ * z) by ring]
      exact mul_mem h₁ h₂
  let j := IsScalarTower.toAlgHom ℂ A L
  have hj : ∀ a, j a = algebraMap A L a := fun _ => rfl
  have h_loc_24139 : T = (Algebra.adjoin ℂ (Set.range w)).map j := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have h_loc_6773 : U = (Algebra.adjoin ℂ (insert y (Set.range w))).map j := by
    rw [AlgHom.map_adjoin, Set.image_insert_eq, ← Set.range_comp]
    rfl
  have hA : ∀ F : A, ∃ d ∈ Algebra.adjoin ℂ (Set.range w), d ≠ 0 ∧
      d * F ∈ Algebra.adjoin ℂ (insert y (Set.range w)) := by
    intro F
    obtain ⟨d, hd, has_matrix_derivative_at_ratio, hdU⟩ := hQ _ (hY (algebraMap A L F))
    rw [h_loc_24139] at hd
    rw [h_loc_6773] at hdU
    obtain ⟨d', hd', rfl⟩ := Subalgebra.mem_map.1 hd
    obtain ⟨u, hu, hu'⟩ := Subalgebra.mem_map.1 hdU
    refine ⟨d', hd', fun h0 => has_matrix_derivative_at_ratio (by rw [h0, map_zero]), ?_⟩
    have : d' * F = u := IsFractionRing.injective A L (by rw [map_mul, ← hj, ← hj u, hu'])
    exact this ▸ hu
  choose d h_loc_24193 has_matrix_derivative_at_ratio hdU using hA
  set D := ∏ a ∈ s, d a
  have h_loc_10976 : D ∈ Algebra.adjoin ℂ (Set.range w) := prod_mem fun a _ => h_loc_24193 a
  have hWU : Algebra.adjoin ℂ (Set.range w) ≤ Algebra.adjoin ℂ (insert y (Set.range w)) :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  refine ⟨y, D, Finset.prod_ne_zero_iff.2 fun a _ => has_matrix_derivative_at_ratio a, h_loc_10976, fun F => ?_⟩
  induction h_iff_13 F using Algebra.adjoin_induction with
  | mem a ha =>
    refine ⟨1, ?_⟩
    show (∏ b ∈ s, d b) ^ 1 * a ∈ _
    rw [pow_one, ← Finset.mul_prod_erase s d ha, mul_comm (d a), mul_assoc]
    exact mul_mem (hWU (prod_mem fun b _ => h_loc_24193 b)) (hdU a)
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨m, hm⟩ := hz
    refine ⟨k + m, ?_⟩
    rw [show D ^ (k + m) * (x + z) = D ^ m * (D ^ k * x) + D ^ k * (D ^ m * z) by ring]
    exact add_mem (mul_mem (pow_mem (hWU h_loc_10976) _) hk) (mul_mem (pow_mem (hWU h_loc_10976) _) hm)
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨m, hm⟩ := hz
    refine ⟨k + m, ?_⟩
    rw [show D ^ (k + m) * (x * z) = (D ^ k * x) * (D ^ m * z) by ring]
    exact mul_mem hk hm

theorem exists_point_evaluation {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∃ δ : bounded_period_subalgebra g M, δ ≠ 0 ∧ ∀ φ : bounded_period_subalgebra g M →ₐ[ℂ] ℂ, φ δ ≠ 0 →
      ∃ x : complex_coordinate_domain g, x.1 none ≠ 0 ∧ ∀ F : bounded_period_subalgebra g M, φ F = F.1.1 x := by
  have := finite_type_period_subalgebra hL
  obtain ⟨N⟩ := nonempty_independent_combinations hL
  have wed_100 := IndependentRationalCombinations.exists_monic_polynomial_relation hL N
  have complex_function_pairing : ∀ i, N.gram_form_eq_quadratic_of_sum i ∈ bounded_period_subalgebra g M := fun i =>
    Subalgebra.sum_mem _ fun a _ =>
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (derivation_matrix_mem M a)) _
  let w : polynomial_grid g → bounded_period_subalgebra g M := fun i => ⟨N.gram_form_eq_quadratic_of_sum i, complex_function_pairing i⟩
  have h_loc_8932 : ∀ p, ((MvPolynomial.aeval w p : bounded_period_subalgebra g M) : polynomial_index_space_1 g) = MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum p :=
    fun p => DFunLike.congr_fun (MvPolynomial.comp_aeval w (bounded_period_subalgebra g M).val) p
  have h_lt_65 : ∀ a : bounded_period_subalgebra g M, ∃ (ν : Polynomial (MvPolynomial (polynomial_grid g) ℂ))
      (δ : MvPolynomial (polynomial_grid g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom a ν = 0 ∧
      ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
        ∃ x : complex_coordinate_domain g, (∀ i, (N.gram_form_eq_quadratic_of_sum i).1 x = w₀ i) ∧ a.1.1 x = y₀ := by
    intro a
    obtain ⟨ν, δ, hm, hδ, hν, hx⟩ := wed_100 a.1 a.2
    refine ⟨ν, δ, hm, hδ, Subtype.val_injective ?_, hx⟩
    have hc : ((bounded_period_subalgebra g M).val : bounded_period_subalgebra g M →+* polynomial_index_space_1 g).comp
        (MvPolynomial.aeval w).toRingHom = (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom :=
      RingHom.ext fun p => h_loc_8932 p
    have := Polynomial.hom_eval₂ ν (MvPolynomial.aeval w).toRingHom
      ((bounded_period_subalgebra g M).val : bounded_period_subalgebra g M →+* polynomial_index_space_1 g) a
    rw [hc] at this
    exact this.trans (hν.trans (ZeroMemClass.coe_zero _).symm)
  obtain ⟨y, D, hD0, h_le_1648, hk⟩ := exists_monic_polynomial_relation_2 w fun a =>
    let ⟨ν, _, hm, _, hν, _⟩ := h_lt_65 a
    ⟨ν, hm, hν⟩
  obtain ⟨ν, h_loc_14408, -, h_loc_12127, h_arg_5296, hlo_133⟩ := h_lt_65 y
  have hN : AlgebraicIndependent ℂ N.gram_form_eq_quadratic_of_sum := N.algebraic_independent_of_independent_triple
  have h_ne_zero_893 : MvPolynomial.aeval w h_loc_14408 ≠ 0 := fun h0 =>
    h_loc_12127 (hN (by rw [← h_loc_8932, h0, map_zero, ZeroMemClass.coe_zero]))
  have h_lt_62 : w none ≠ 0 := fun h0 => hN.ne_zero none (congrArg Subtype.val h0)
  refine ⟨D * MvPolynomial.aeval w h_loc_14408 * w none, mul_ne_zero (mul_ne_zero hD0 h_ne_zero_893) h_lt_62, fun φ hφ => ?_⟩
  rw [map_mul, map_mul] at hφ
  have h_ne_zero_238 : φ D ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have h_ne_zero_1024 : φ (MvPolynomial.aeval w h_loc_14408) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have hφw : φ (w none) ≠ 0 := right_ne_zero_of_mul hφ
  set w₀ : polynomial_grid g → ℂ := fun i => φ (w i)
  have exi_115 : ∀ p, φ (MvPolynomial.aeval w p) = MvPolynomial.eval w₀ p := fun p => by
    rw [← MvPolynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have scaled_root_bound : (ν.map (MvPolynomial.eval w₀)).eval (φ y) = 0 := by
    have hc : (φ : bounded_period_subalgebra g M →+* ℂ).comp (MvPolynomial.aeval w).toRingHom = MvPolynomial.eval w₀ :=
      RingHom.ext fun p => exi_115 p
    rw [Polynomial.eval_map, ← hc, show φ y = (φ : bounded_period_subalgebra g M →+* ℂ) y from rfl, ← Polynomial.hom_eval₂]
    change φ _ = 0
    rw [h_arg_5296, map_zero]
  obtain ⟨x, hxw, hxy⟩ := hlo_133 w₀ (by rwa [← exi_115]) (φ y) scaled_root_bound
  let ev : bounded_period_subalgebra g M →ₐ[ℂ] ℂ := (holomorphic_subalgebra.value_1 x).comp (bounded_period_subalgebra g M).val
  have hU : Algebra.adjoin ℂ (insert y (Set.range w)) ≤ AlgHom.equalizer φ ev := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (AlgHom.mem_equalizer _ _ _).2 hxy.symm
    · exact (AlgHom.mem_equalizer _ _ _).2 (hxw i).symm
  refine ⟨x, fun hx0 => hφw ?_, fun F => ?_⟩
  · rw [show φ (w none) = holomorphic_subalgebra.value_1 x (N.gram_form_eq_quadratic_of_sum none) from (hxw none).symm, IndependentRationalCombinations.gram_form_eq_quadratic_of_sum,
      map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul]
    change _ • (theta_constant M a).1 x = 0
    rw [theta_coordinate_apply, hx0, zero_mul, smul_zero]
  · obtain ⟨k, hk'⟩ := hk F
    have h1 := (AlgHom.mem_equalizer _ _ _).1 (hU hk')
    have h2 := (AlgHom.mem_equalizer _ _ _).1 (hU (Algebra.adjoin_mono (Set.subset_insert _ _) h_le_1648))
    rw [map_mul, map_mul, map_pow, map_pow, h2] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (h2 ▸ h_ne_zero_238)) h1

theorem exists_period_evaluation_point (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ δ : bounded_period_subalgebra g M, δ ≠ 0 ∧ ∀ φ : bounded_period_subalgebra g M →ₐ[ℂ] ℂ, φ δ ≠ 0 →
      ∃ x : complex_coordinate_domain g, x.1 none ≠ 0 ∧ ∀ F : bounded_period_subalgebra g M, φ F = F.1.1 x := by
  obtain ⟨c, M₀, hM⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM₁ first_period_eq h4 => exists_point_evaluation (hM M hM₁ first_period_eq h4)⟩

end w_arith.AbelianHeights_1
