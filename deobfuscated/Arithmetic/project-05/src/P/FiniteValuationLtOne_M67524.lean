module
public import P.IntegralCoefficientBounds_M95185

public section

namespace Corollaries_1.intermediate_field_valuation_extension_condition

open NumberField IsDedekindDomain Module Polynomial

private lemma finsum_le_of_subset {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {S T : Set α} (hT : T.Finite) (hST : S ⊆ T) :
    ∑ᶠ a ∈ S, f a ≤ ∑ᶠ a ∈ T, f a := by
  rw [finsum_mem_eq_finite_toFinset_sum f (hT.subset hST), finsum_mem_eq_finite_toFinset_sum f hT]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 hST)
    fun a _ _ => hf a

private lemma sum_le_sum_of_finite_cover {α ι : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {A : Set α} {B : ι → Set α} (s : Finset ι) (hA : A.Finite)
    (hB : ∀ i ∈ s, (B i).Finite) :
    ∑ᶠ a ∈ A ∪ ⋃ i ∈ s, B i, f a ≤
      ∑ᶠ a ∈ A, f a + ∑ i ∈ s, ∑ᶠ a ∈ B i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : (A ∪ ⋃ i ∈ s, B i).Finite :=
      hA.union (s.finite_toSet.biUnion fun i hi => hB i (Finset.mem_insert_of_mem hi))
    have h_loc_23063 := hB j (Finset.mem_insert_self j s)
    have hU : A ∪ ⋃ i ∈ insert j s, B i = (A ∪ ⋃ i ∈ s, B i) ∪ B j := by
      rw [Finset.set_biUnion_insert, Set.union_left_comm, Set.union_comm (B j)]
    have hsum := finsum_mem_union_inter (f := f) hs h_loc_23063
    have h_exists_36 : 0 ≤ ∑ᶠ a ∈ (A ∪ ⋃ i ∈ s, B i) ∩ B j, f a :=
      finsum_nonneg fun a => finsum_nonneg fun _ => hf a
    have := ih fun i hi => hB i (Finset.mem_insert_of_mem hi)
    rw [hU, Finset.sum_insert hj]
    linarith

variable {F : Type} [Field F] [NumberField F]

private lemma fin_111 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite := by
  refine (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹).subset fun v wed_100 => ?_
  rw [HeightOneSpectrum.Support, Set.mem_ofPred_eq, Valuation.one_lt_val_iff _ (inv_ne_zero hy),
    inv_inv]
  exact wed_100

private lemma finite_places_of_valuation_le_exp_neg_two {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≤ WithZero.exp (-2)}.Finite :=
  (fin_111 hy).subset fun v wed_100 =>
    lt_of_le_of_lt (b := WithZero.exp (-2)) wed_100 (by simp)

private lemma valuation_int_cast_le_one_7 (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using HeightOneSpectrum.valuation_le_one (K := F) v (n : 𝓞 F)

private lemma root_sub_integer_ne_zero {g : ℤ[X]} {x : F} (hx : aeval x g = 0) {i : ℤ}
    (hi : g.eval i ≠ 0) : x - (i : F) ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  apply hi
  rw [← eq_intCast (algebraMap ℤ F), aeval_algebraMap_apply, coe_aeval_eq_eval,
    eq_intCast] at hx
  exact_mod_cast hx

private lemma valuation_root_le_one_3 {g : ℤ[X]} {x : F} (hx : aeval x g = 0)
    (v : HeightOneSpectrum (𝓞 F)) (hlc : v.valuation F (g.leadingCoeff : F) = 1) :
    v.valuation F x ≤ 1 := by
  by_contra! h
  have hlt : v.valuation F (∑ k ∈ Finset.range g.natDegree, (g.coeff k : F) * x ^ k) <
      v.valuation F ((g.leadingCoeff : F) * x ^ g.natDegree) := by
    rw [map_mul, hlc, one_mul, map_pow]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (zero_lt_one.trans h).ne') fun k hk => ?_
    rw [map_mul, map_pow]
    calc v.valuation F (g.coeff k : F) * v.valuation F x ^ k ≤ v.valuation F x ^ k :=
          mul_le_of_le_one_left' (valuation_int_cast_le_one_7 v _)
      _ < _ := pow_lt_pow_right₀ h (Finset.mem_range.1 hk)
  rw [aeval_eq_sum_range, Finset.sum_range_succ] at hx
  simp only [zsmul_eq_mul, coeff_natDegree] at hx
  have h0 := Valuation.map_add_eq_of_lt_right _ hlt
  rw [hx, map_zero, map_mul, hlc, one_mul, map_pow] at h0
  exact pow_ne_zero _ (zero_lt_one.trans h).ne' h0.symm

private lemma finite_exceptional_root_places {g : ℤ[X]} {x : F} {J : ℕ} {D : ℤ}
    (hD : g.leadingCoeff * g.discr ∣ D) (hx : aeval x g = 0)
    (h_loc_22908 : ∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ arithmetic_parameter_condition_3 D (g.eval (i : ℤ)))
    (h_loc_20694 : dedekind_height_condition_37) :
    {v : HeightOneSpectrum (𝓞 F) |
        1 < v.valuation F x ∨ v.valuation F (aeval x (rational_auxiliary_polynomial_1 J)) < 1} ⊆
      {v | v.valuation F (D : F) < 1} ∪
        ⋃ i ∈ Finset.range J, {v | v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)} := by
  intro v wed_100
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  by_cases h_loc_17076 : v.valuation F (D : F) = 1
  swap
  · exact Or.inl ((valuation_int_cast_le_one_7 v D).lt_of_ne h_loc_17076)
  have hlc : v.valuation F (g.leadingCoeff : F) = 1 := by
    obtain ⟨m, rfl⟩ := (dvd_mul_right _ _).trans hD
    refine le_antisymm (valuation_int_cast_le_one_7 v _) ?_
    rw [← h_loc_17076, Int.cast_mul, map_mul]
    exact mul_le_of_le_one_right' (valuation_int_cast_le_one_7 v _)
  have hxv := valuation_root_le_one_3 hx v hlc
  have hle (i : ℕ) : v.valuation F (x - (i : F)) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le hxv (by exact_mod_cast valuation_int_cast_le_one_7 v i))
  rcases wed_100 with wed_100 | wed_100
  · exact absurd hxv wed_100.not_ge
  simp only [rational_auxiliary_polynomial_1, map_prod, map_sub, aeval_X, map_natCast] at wed_100
  obtain ⟨i, hi, h_loc_18471⟩ : ∃ i ∈ Finset.range J, v.valuation F (x - (i : F)) ≠ 1 := by
    by_contra! h
    exact wed_100.ne (Finset.prod_eq_one h)
  obtain ⟨eva_108, ten_101⟩ := h_loc_22908 i (Finset.mem_range.1 hi)
  refine Or.inr ⟨i, hi, ?_⟩
  exact_mod_cast h_loc_20694 F g x i D v hx hD eva_108 ten_101 (by exact_mod_cast (hle i).lt_of_ne h_loc_18471) h_loc_17076

theorem dedekind_field_condition_25 : dedekind_norm_hypothesis := by
  intro h_loc_4524 hInt h_loc_20694 F _ _ g x J D hD0 hD hx h_loc_22908
  have eva_108 (i : ℕ) (hi : i ∈ Finset.range J) : x - (i : F) ≠ 0 := by
    simpa using root_sub_integer_ne_zero hx (h_loc_22908 i (Finset.mem_range.1 hi)).1
  have exh_100 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hsub := finite_exceptional_root_places hD hx h_loc_22908 h_loc_20694
  have hA := fin_111 (F := F) (Int.cast_ne_zero.2 hD0)
  have hB (i : ℕ) (hi : i ∈ Finset.range J) := finite_places_of_valuation_le_exp_neg_two (eva_108 i hi)
  calc projective_height_1 (rational_auxiliary_polynomial_1 J) x
      ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (D : F) < 1),
            Real.log (Ideal.absNorm v.asIdeal) +
          ∑ i ∈ Finset.range J, ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
            (_ : v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)),
              Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        unfold projective_height_1
        gcongr
        exact (finsum_le_of_subset exh_100 (hA.union ((Finset.range J).finite_toSet.biUnion hB))
          hsub).trans (sum_le_sum_of_finite_cover exh_100 _ hA hB)
    _ = tuple_height_weight (D : F) + ∑ i ∈ Finset.range J, field_element_size (x - (i : F)) := by
        rw [add_div, Finset.sum_div]
        rfl
    _ ≤ _ := add_le_add (hInt F _ hD0) (Finset.sum_le_sum fun i hi => h_loc_4524 F _ (eva_108 i hi))

end Corollaries_1.intermediate_field_valuation_extension_condition
