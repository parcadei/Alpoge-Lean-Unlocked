import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr.FieldAbsoluteValues

open Filter Module Polynomial DynamicalSetting_1

theorem eventual_field_hom_restriction {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → base_field}
    (h : EventuallyFieldHom U (B := fun _ => base_field) φ) {κ : Type} (a : κ → K) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range a)) :
    ∀ᶠ i in U, φ i x ∈ Subfield.closure (Set.range fun t => φ i (a t)) := by
  have hle : (IntermediateField.adjoin ℚ (Set.range a)).toSubfield ≤
      h.subfield_preimage_family fun i => Subfield.closure (Set.range fun t => φ i (a t)) := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨t, rfl⟩)
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · exact (h.mem_subfield_iff_eventually _ _).2 (.of_forall fun i => Subfield.subset_closure ⟨t, rfl⟩)
  exact (h.mem_subfield_iff_eventually _ x).1 (hle hx)

theorem generated_function_of_mem_subfield_closure {F : Type} [Field F] [Algebra F base_field] {κ : Type} {b : κ → base_field} (hb : ∀ t, GeneratedFunctionAlgebra F (b t))
    {y : base_field} (hy : y ∈ Subfield.closure (Set.range b)) : GeneratedFunctionAlgebra F y := by
  have hle : Subfield.closure (Set.range b) ≤ (algebraMap F base_field).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := hb t
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hle hy
  exact ⟨c, hc⟩

theorem eventual_field_hom_extension {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → base_field}
    (h : EventuallyFieldHom U (B := fun _ => base_field) φ) {κ : Type} (a : κ → K) (c : K)
    (hc : IsIntegral (IntermediateField.adjoin ℚ (Set.range a)) c) (hD : absolute_value_and_valuation_condition)
    (hpos : ∀ y : base_field, 0 ≤ ht ![y]) :
    ∃ n : ℕ, ∀ᶠ i in U, valued_extension_condition.number_field_descent fun F _ _ _ => (∀ t, GeneratedFunctionAlgebra F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
      Real.log M ≤ n * finrank ℚ F * ht ![φ i c] ∧
        ∀ v : AbsoluteValue base_field ℝ, IsNonarchimedean v → v M * v (φ i c) ≤ 1 := by
  set p := minpoly (IntermediateField.adjoin ℚ (Set.range a)) c with hp
  have h_monic_17 : p.Monic := minpoly.monic hc
  refine ⟨p.natDegree, ?_⟩
  have com_102 : ∑ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k : K) * c ^ k) = 0 := by
    have h0 := minpoly.aeval (IntermediateField.adjoin ℚ (Set.range a)) c
    rw [← hp, aeval_eq_sum_range] at h0
    simpa [Algebra.smul_def] using h0
  have szp_100 : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1),
      φ i (p.coeff k : K) ∈ Subfield.closure (Set.range fun t => φ i (a t)) :=
    (eventually_all_finset _).2 fun k _ => eventual_field_hom_restriction h a (p.coeff k).2
  have ten_101 : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1), φ i (c ^ k) = φ i c ^ k :=
    (eventually_all_finset _).2 fun k _ => h.pow c k
  filter_upwards [szp_100, ten_101, h.weighted_laurent_linear_combination (Finset.range (p.natDegree + 1)) (fun k => (p.coeff k : K))
    (fun k => c ^ k), h.exists_bounded_local_ideal_expansion, h.one] with i h1 h2 h3 h4 h5
  intro F _ _ _ hF
  have combine_arithmetic_bounds : ∀ k ∈ Finset.range (p.natDegree + 1), GeneratedFunctionAlgebra F (φ i (p.coeff k : K)) :=
    fun k hk => generated_function_of_mem_subfield_closure hF (h1 k hk)
  choose! g hg using combine_arithmetic_bounds
  set q : F[X] := ∑ k ∈ Finset.range (p.natDegree + 1), C (g k) * X ^ k with hq
  have hqc : q.coeff p.natDegree = g p.natDegree := by
    rw [hq, finsetSum_coeff]
    simp
  have hgn : g p.natDegree ≠ 0 := by
    intro h0
    have abv_100 := hg p.natDegree (by simp)
    rw [h0, h_monic_17.coeff_natDegree] at abv_100
    simp only [up, map_zero, OneMemClass.coe_one, h5] at abv_100
    exact zero_ne_one abv_100
  have tan_101 : q ≠ 0 := fun h0 => hgn (by rw [← hqc, h0, coeff_zero])
  have scaled_root_bound : aeval (φ i c) q = 0 := by
    have e : ∀ k ∈ Finset.range (p.natDegree + 1),
        algebraMap F base_field (g k) * φ i c ^ k = φ i (p.coeff k : K) * φ i (c ^ k) := fun k hk => by
      rw [h2 k hk]
      exact congrArg (· * φ i c ^ k) (hg k hk)
    rw [hq, map_sum]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rw [Finset.sum_congr rfl e, ← h3, com_102, h4]
  have exists_weighted_homogeneous_monic_relation : q.natDegree ≤ p.natDegree := by
    rw [hq]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Finset.mem_range] at hk
    omega
  obtain ⟨M, first_period_eq, exh_100, wed_100⟩ := hD F (φ i c) q tan_101 scaled_root_bound
  refine ⟨M, first_period_eq, exh_100.trans ?_, wed_100⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 exists_weighted_homogeneous_monic_relation) (Nat.cast_nonneg _)) (hpos _)

end w_arith.ValuedFieldExtensions_5.RingExpr.FieldAbsoluteValues

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter Module Polynomial DynamicalSetting_1 FieldAbsoluteValues

theorem mvpoly_absolute_value_bound : mv_polynomial_restriction := by
  classical
  intro hP hS hA hD I U K _ _ _ φ κ _ a h halg A f hf
  obtain ⟨S, T, -, -, ⟨t₀, h_arg_766, ht₀⟩, hfeq⟩ := hf
  have hpos : ∀ y : base_field, 0 ≤ ht ![y] := fun y => (hP.part.1 (Fin 1) (Fin 1) ![y] ![y] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  let c : S → K := fun s => (s : K) / t₀
  have hden : ∀ s : S, ∃ n : ℕ, ∀ᶠ i in U, valued_extension_condition.number_field_descent fun F _ _ _ => (∀ t, GeneratedFunctionAlgebra F (φ i (a t))) →
      ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ n * finrank ℚ F * ht ![φ i (c s)] ∧
        ∀ v : AbsoluteValue base_field ℝ, IsNonarchimedean v → v M * v (φ i (c s)) ≤ 1 :=
    fun s => eventual_field_hom_extension h a (c s) (halg.isAlgebraic (c s)).isIntegral hD hpos
  choose n hn using hden
  obtain ⟨C, hC⟩ := hA I U K φ κ a h halg S c
  refine ⟨(∑ s, (n s : ℝ)) * C, ?_⟩
  filter_upwards [eventually_field_hom_transfer h hfeq, eventually_all.2 hn, hC, h.local_factor_congruence ht₀,
    eventually_all.2 fun s : S => h.mul (c s) t₀] with i hf' hn' hC' h_ne_zero_1091 hmul
  intro F _ _ _ hF
  choose M first_period_eq exh_100 wed_100 using fun s => hn' s F hF
  have hle : ∀ s, ht ![φ i (c s)] ≤ C * (ht (fun t => φ i (a t)) + 1) := fun s =>
    ((hP.part.1 S (Fin 1) (fun j => φ i (c j)) ![φ i (c s)] fun j => Or.inr (Or.inr ⟨s, by simp⟩)).2).trans hC'
  refine ⟨∏ s, M s, Finset.prod_ne_zero_iff.2 fun s _ => first_period_eq s, ?_, ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun s _ => Nat.cast_ne_zero.2 (first_period_eq s)]
    calc ∑ s, Real.log (M s : ℝ)
        ≤ ∑ s, (n s : ℝ) * finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) :=
          Finset.sum_le_sum fun s _ => (exh_100 s).trans
            (mul_le_mul_of_nonneg_left (hle s) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = finrank ℚ F * ((∑ s, (n s : ℝ)) * C * (ht (fun t => φ i (a t)) + 1)) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
  · intro v hna
    have log_height_nat_cast_le_finrank_mul : ∀ m : ℕ, v (m : base_field) ≤ 1 := fun m =>
      hna.apply_natCast_le_one (by simp) (by simp)
    rw [hf' v]
    set τ : supported_on K := ⟨base_field, φ i, v⟩
    have hT := (hS K T T).1 τ
    have h_loc_5876 : 0 < v ((∏ s, M s : ℕ) : base_field) :=
      v.pos (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => first_period_eq s))
    have hMs : ∀ s, v ((∏ s, M s : ℕ) : base_field) ≤ v (M s : base_field) := fun s => by
      rw [Nat.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => log_height_nat_cast_le_finrank_mul _)
    rcases eq_or_lt_of_le hT.1 with h0 | h_mem_894
    · rw [← h0, div_zero, mul_zero]
      exact zero_le_one
    rw [← mul_div_assoc, div_le_one h_mem_894]
    have h_le_7875 : τ.ana_100 S ≤ τ.ana_100 T / v ((∏ s, M s : ℕ) : base_field) := by
      refine Real.iSup_le (fun s => ?_) (div_nonneg h_mem_894.le h_loc_5876.le)
      rw [le_div_iff₀ h_loc_5876]
      have hs : φ i s = φ i (c s) * φ i t₀ := by
        rw [← hmul s]
        congr 1
        exact (div_mul_cancel₀ _ ht₀).symm
      show v (φ i s) * _ ≤ _
      rw [hs, map_mul]
      calc v (φ i (c s)) * v (φ i t₀) * v ((∏ s, M s : ℕ) : base_field)
          = v ((∏ s, M s : ℕ) : base_field) * v (φ i (c s)) * v (φ i t₀) := by ring
        _ ≤ v (M s : base_field) * v (φ i (c s)) * v (φ i t₀) := by gcongr; exact hMs s
        _ ≤ 1 * v (φ i t₀) := by gcongr; exact wed_100 s v hna
        _ = τ.v (τ.φ t₀) := one_mul _
        _ ≤ τ.ana_100 T := hT.2.2.1 t₀ h_arg_766
    calc v ((∏ s, M s : ℕ) : base_field) * τ.ana_100 S ≤ v ((∏ s, M s : ℕ) : base_field) * (τ.ana_100 T / v ((∏ s, M s : ℕ) : base_field)) :=
          mul_le_mul_of_nonneg_left h_le_7875 h_loc_5876.le
      _ = τ.ana_100 T := mul_div_cancel₀ _ h_loc_5876.ne'

end w_arith.ValuedFieldExtensions_5.RingExpr
