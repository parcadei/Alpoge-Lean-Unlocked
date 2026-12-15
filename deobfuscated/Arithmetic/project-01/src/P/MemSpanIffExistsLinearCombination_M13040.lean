module
public import P.CoePolynomialEval_M77812
public import P.GeneratedLevelSubsetRatAdjoin_M86387

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.Order
open MvPolynomial w_arith.V.EffectiveForm_1

variable (E : FinitelyIndexedField)

theorem mem_span_iff_exists_linear_combination {m : ℕ} (f : Fin m → E.K) {x : E.K} :
    x ∈ Submodule.span (rat_adjoin_range E.y) (Set.range f) ↔
      ∃ a : Fin m → E.K, (∀ k, a k ∈ rat_adjoin_range E.y) ∧ x = ∑ k, a k * f k := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

theorem adjoin_range_comparison_1 (hTR : denominator_submodule_mem_criterion) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (rat_adjoin_range E.y) (Set.range z))
    (h_mem_2075 : ∀ l, z l ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (rat_adjoin_range E.y) x →
      aeval E.y D * x ∈ O) (a : Fin g → E.K) (ha : ∀ k, a k ∈ rat_adjoin_range E.y) :
    (∃ n : ℕ, ∃ u ∈ O, (∑ k, a k * z k) ^ n = aeval E.y D * u) ↔
      ∀ l i, ∃ c ∈ rat_adjoin_range E.y,
        (∑ k, a k * adjoin_transform E θ (z k * z l)) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  have hx : ∑ k, a k * z k ∈ O := (mem_iff_exists_rat_adjoin_sum hO).mpr ⟨a, ha, rfl⟩
  have h_mem_1253 : ∀ l, z l ∈ O := fun l => by
    rw [← SetLike.mem_coe, hO]; exact Submodule.subset_span ⟨l, rfl⟩
  have hxL : ∑ k, a k * z k ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K) :=
    sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem _
      (⟨a k, mem_generated_of_mem_rat_adjoin (ha k)⟩ : gen E.y)) (h_mem_2075 k)
  have trace_bound_of_entry_bounds : ∀ l, adjoin_transform E θ ((∑ k, a k * z k) * z l) = ∑ k, a k * adjoin_transform E θ (z k * z l) := fun l => by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact map_weighted_sum E θ a _ (fun k => mem_generated_of_mem_rat_adjoin (ha k)) fun k => mul_mem (h_mem_2075 k) (h_mem_2075 l)
  rw [integral_generator_transfer E hTR hθ hO h_mem_2075 hD0 hint hx]
  constructor
  · intro h l i
    obtain ⟨c, hc, he⟩ := h (z l) (h_mem_1253 l) i
    exact ⟨c, hc, by rw [← trace_bound_of_entry_bounds]; exact he⟩
  · intro h w hw i
    obtain ⟨b, hb, rfl⟩ := (mem_iff_exists_rat_adjoin_sum hO).mp hw
    choose c hc he using fun l => h l i
    refine ⟨∑ l, b l * c l, sum_mem fun l _ => mul_mem (hb l) (hc l), ?_⟩
    have hsum : adjoin_transform E θ ((∑ k, a k * z k) * ∑ l, b l * z l) =
        ∑ l, b l * adjoin_transform E θ ((∑ k, a k * z k) * z l) := by
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm _ (b _)]
      exact map_weighted_sum E θ b _ (fun l => mem_generated_of_mem_rat_adjoin (hb l)) fun l => mul_mem hxL (h_mem_2075 l)
    rw [hsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [trace_bound_of_entry_bounds, mul_assoc, he l]
    ring


section Span
variable {G : ℕ → ℕ}

open Classical in
def coordinate_relation_array {g : ℕ} (t : Fin g → Fin g → E.K) (exists_continuous_polynomial_divided_difference : E.τ → E.K) (d : E.K) :
    (Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ) → E.K :=
  fun q => Sum.elim (fun k => t k q.2.1 * exists_continuous_polynomial_divided_difference q.2.2) (fun p => if p = q.2 then -d else 0) q.1

theorem matrix_column_sum_formula {g : ℕ} (t : Fin g → Fin g → E.K) (exists_continuous_polynomial_divided_difference : E.τ → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin g × E.τ) → E.K) (l : Fin g) (i : E.τ) :
    ∑ q, a q * coordinate_relation_array E t exists_continuous_polynomial_divided_difference d (q, (l, i)) = (∑ k, a (Sum.inl k) * t k l) * exists_continuous_polynomial_divided_difference i - d * a (Sum.inr (l, i)) := by
  classical
  simp only [coordinate_relation_array, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc]
  ring

theorem sum_mul_reassoc {m g : ℕ} (e : Fin m → E.K) (β : Fin m → Fin g → E.K) (t : Fin g → E.K) :
    ∑ k, (∑ r, e r * β r k) * t k = ∑ r, e r * ∑ k, β r k * t k := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integral_model_of_common_modulus (hTR : denominator_submodule_mem_criterion) (hG : Num_100 G) (hS : CommonModulusApproximation_1 G) (hK : integral_field_extension_condition_2 G) {g : ℕ}
    {z : Fin g → E.K} {D : MvPolynomial E.τ ℤ} {O : Subring E.K} (hz : E.Inv_100 g z) (hD : Bounded_1 g D)
    (hD0 : D ≠ 0) (hO : (O : Set E.K) = Submodule.span (rat_adjoin_range E.y) (Set.range z))
    (hint : ∀ x ∈ gen (Sum.elim E.y z), IsIntegral (rat_adjoin_range E.y) x → aeval E.y D * x ∈ O) :
    ∃ j : Fin (G (G^[8] g)) → E.K, (∀ r, Alg_102 (G^[13] g) E.y (j r)) ∧
      ∀ x, (x ∈ O ∧ ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
        x ∈ Submodule.span (rat_adjoin_range E.y) (Set.range j) := by
  classical
  have h_mem_1466 := hS.1.1
  have hR := hS.1.2.1
  have h_loc_20957 := hS.1.2.2.2.2.2.2.2.2.2.2.2
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (mem_iff_exists_rat_adjoin_sum hO).mp O.one_mem
      simp at h1
    · exact h
  have h_loc_8439 := hz.2.2 ⟨0, hg⟩
  have h_loc_24887 : ∀ i, Alg_102 (G g) E.y (E.y i) := (h_mem_1466 E g _ _ h_loc_8439 h_loc_8439).2.2.2.2.1
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.iterate_le_size_add_mul hij le_rfl
  have hτ : Fintype.card E.τ ≤ g := hz.1
  have hy : ∀ n, 1 ≤ n → ∀ i, Alg_102 (G^[n] g) E.y (E.y i) := fun n hn i =>
    alg_111 (h_loc_24887 i) (hle 1 n hn)
  have hzs : ∀ n l, Alg_102 (G^[n] g) E.y (z l) := fun n l => alg_111 (hz.2.2 l) (hle 0 n (Nat.zero_le n))
  obtain ⟨θ, h_loc_22105, hθs, h_loc_6160, h_loc_16167, h_mem_1153⟩ := h_loc_20957 E (G g) E.τ (Fin g) E.y z
    ⟨hτ.trans (hle 0 1 (by norm_num)), hτ.trans (hle 0 1 (by norm_num)), h_loc_24887⟩
    ⟨hτ.trans (hle 0 1 (by norm_num)), (Fintype.card_fin g).le.trans (hle 0 1 (by norm_num)), hzs 1⟩
    fun l => is_algebraic_adjoin_of_alg_of_size E (hz.2.2 l)
  have hθ : IsIntegral (gen E.y) θ := h_loc_6160.isIntegral
  have h_mem_1396 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), x ∈ gen (Sum.elim E.y z) := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)).restrictScalars ℚ := hx
    rw [IntermediateField.adjoin_adjoin_left] at hx'
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hx'
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨Sum.inr l, rfl⟩) h_loc_22105
  have h_mem_1636 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (rat_adjoin_range E.y) x →
      aeval E.y D * x ∈ O := fun x hx hxi => hint x (h_mem_1396 x hx) hxi
  have exists_spanning_coordinates : ∀ k l, Alg_102 (G^[7] g) E.y (adjoin_transform E θ (z k * z l)) := fun k l => by
    have h := adjoin_bound_of_prime_power_window E hG hS hθ (s := G^[2] g) (hg.trans_le (hle 0 2 (by norm_num)))
      (hτ.trans (hle 0 2 (by norm_num))) hθs h_loc_16167 (mul_mem (h_mem_1153 k) (h_mem_1153 l))
      (alg_111 (h_mem_1466 E g _ _ (hz.2.2 k) (hz.2.2 l)).2.1 (hle 1 2 (by norm_num)))
    rwa [← Function.iterate_add_apply] at h
  have h2g : 2 * g ≤ G g := by rw [two_mul]; exact hG.lev_100 (i := 0) le_rfl le_rfl
  have h_diff_20 : ∀ i, Alg_102 (G^[2] g) E.y (aeval E.y (pderiv i D)) := fun i =>
    alg_of_size_normalized_eval hR E h_loc_24887 (effective_form_bound_mono (bounded_pderiv_3 hD i) h2g)
  have hd : Alg_102 (G^[2] g) E.y (aeval E.y D) :=
    alg_of_size_normalized_eval hR E h_loc_24887 (effective_form_bound_mono hD (hle 0 1 (by norm_num)))
  have h_loc_15004 : Alg_102 (G^[7] g) E.y (aeval E.y D) := alg_111 hd (hle 2 7 (by norm_num))
  have h_loc_9582 : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have h_le_5071 : Fintype.card (Fin g ⊕ (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.mat_101 (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.lev_100 (hle 0 1 (by norm_num)) h1
    exact h2.trans (hle 2 8 (by norm_num))
  have h_le_1152 : Fintype.card ((Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.mat_101 (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.lev_100 (hle 0 1 (by norm_num)) h1
    have h3 : (g + g * Fintype.card E.τ) * (g * Fintype.card E.τ) ≤ G^[3] g :=
      hG.mat_101 h2 (h1.trans (hle 1 2 (by norm_num)))
    exact h3.trans (hle 3 8 (by norm_num))
  have hfv : E.Inv_100 (G^[8] g) (coordinate_relation_array E (fun k l => adjoin_transform E θ (z k * z l))
      (fun i => aeval E.y (pderiv i D)) (aeval E.y D)) := by
    refine ⟨hτ.trans (hle 0 8 (by norm_num)), h_le_1152, ?_⟩
    rintro ⟨k | p, l, i⟩
    · rw [← h_loc_9582]
      exact (h_mem_1466 E (G^[7] g) _ _ (exists_spanning_coordinates k l) (alg_111 (h_diff_20 i) (hle 2 7 (by norm_num)))).2.1
    · simp only [coordinate_relation_array, Sum.elim_inr]
      rw [← h_loc_9582]
      split_ifs
      · exact (h_mem_1466 E (G^[7] g) _ _ h_loc_15004 h_loc_15004).2.2.1
      · simpa using (h_mem_1466 E (G^[7] g) _ _ h_loc_15004 h_loc_15004).2.2.2.2.2 0 (by simp)
  have hfy : E.Inv_100 (G^[8] g) E.y :=
    ⟨hτ.trans (hle 0 8 (by norm_num)), hτ.trans (hle 0 8 (by norm_num)), hy 8 (by norm_num)⟩
  obtain ⟨b, hb, hme_100, szp_100⟩ := exists_siegel_family_coefficients hK E E.y _ hfy hfv h_le_5071
  have hβ : ∀ r q, Alg_102 (G^[10] g) E.y (aeval E.y (b r q)) := fun r q => by
    have h := alg_of_size_normalized_eval hR E (g := G^[9] g) (hy 9 (by norm_num))
      (by simpa [Function.iterate_succ_apply'] using hb r q)
    simpa [Function.iterate_succ_apply'] using h
  have hj : ∀ r, Alg_102 (G^[13] g) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have h := algebraic_size_sum hR E (g := G^[11] g) (fun k => by
      have h' := (h_mem_1466 E (G^[10] g) _ _ (hβ r (Sum.inl k)) (hzs 10 k)).2.1
      simpa [Function.iterate_succ_apply'] using h') (hg.trans_le (hle 0 11 (by norm_num)))
    refine alg_111 h ?_
    rw [Fintype.card_fin, show G^[13] g = G (G^[12] g) from Function.iterate_succ_apply' G 12 g]
    exact hG.1 (hG.lev_100 le_rfl (hle 0 11 (by norm_num)))
  refine ⟨fun r => ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hj, fun x => ?_⟩
  rw [mem_span_iff_exists_linear_combination]
  constructor
  · rintro ⟨h_loc_13692, h_loc_1568⟩
    obtain ⟨a, ha, rfl⟩ := (mem_iff_exists_rat_adjoin_sum hO).mp h_loc_13692
    choose c hc hce using (adjoin_range_comparison_1 E hTR hθ hO h_mem_1153 hD0 h_mem_1636 a ha).mp h_loc_1568
    obtain ⟨e, he, hae⟩ := szp_100 (Sum.elim a fun p => c p.1 p.2) (by rintro (k | p) <;> simp [ha, hc])
      (by
        rintro ⟨l, i⟩
        rw [matrix_column_sum_formula]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hce l i]
        ring)
    refine ⟨e, he, ?_⟩
    rw [← sum_mul_reassoc]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hae (Sum.inl k)
    simp only [Sum.elim_inl] at h
    rw [h]
  · rintro ⟨e, he, rfl⟩
    rw [← sum_mul_reassoc]
    have ha : ∀ k, ∑ r, e r * aeval E.y (b r (Sum.inl k)) ∈ rat_adjoin_range E.y := fun k =>
      sum_mem fun r _ => mul_mem (he r) (aeval_mem_rat_adjoin_range _)
    refine ⟨(mem_iff_exists_rat_adjoin_sum hO).mpr ⟨_, ha, rfl⟩, (adjoin_range_comparison_1 E hTR hθ hO h_mem_1153 hD0 h_mem_1636 _ ha).mpr
      fun l i => ⟨∑ r, e r * aeval E.y (b r (Sum.inr (l, i))),
        sum_mem fun r _ => mul_mem (he r) (aeval_mem_rat_adjoin_range _), ?_⟩⟩
    have hr : ∀ r, (∑ k, aeval E.y (b r (Sum.inl k)) * adjoin_transform E θ (z k * z l)) * aeval E.y (pderiv i D) =
        aeval E.y D * aeval E.y (b r (Sum.inr (l, i))) := fun r => by
      have h := hme_100 r (l, i)
      rw [matrix_column_sum_formula] at h
      linear_combination h
    rw [sum_mul_reassoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, hr r]
    ring

end Span

end w_arith.number_field_absolute_value_condition_33.Order
