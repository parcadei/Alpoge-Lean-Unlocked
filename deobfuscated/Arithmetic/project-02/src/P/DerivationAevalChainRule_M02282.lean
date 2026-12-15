import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem derivation_aeval_chain_rule {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {K : IntermediateField Ω F}
    (a : Derivation ℤ F F) (e : F) (q : Polynomial K) :
    a (aeval e q) = aeval e (derivative q) * a e + q.sum (fun k c => e ^ k * a (c : F)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, derivative_add, map_add, hp, hq, Polynomial.sum_add_index]
    · ring
    · intro i; simp
    · intro i c c'; simp [mul_add]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow]
    have hn : ((n : K) : F) = (n : F) := map_natCast (algebraMap K F) n
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, IntermediateField.coe_mul, hn]
    ring

theorem valuation_matrix_condition_holds : residue_derivation_compat_of_growth_duality := by
  intro h_loc_7162 h_le_5658 h_loc_15843 h_loc_23519 h_loc_18737 hSE h_le_487 L Ω F _ _ _ _ _ b hb w z a hw hfin hc hz
  have : FiniteDimensional Ω⟮z⟯ F := hfin
  have log_height_rat_cast_le_1 : ∀ r : Ω⟮z⟯, w (a r) ≤ w r := h_le_487 L Ω F b hb w z a hw hc hz
  have trace_bound_of_entry_bounds : Transcendental Ω z := ((h_loc_7162 L Ω F b hb) w z hw).2.1
  obtain ⟨n, v, h_loc_18471, h_ne_zero_17⟩ := h_loc_23519 L Ω F b hb z trace_bound_of_entry_bounds hfin
  obtain ⟨i0, mul_vec_mem_kernel⟩ := (h_ne_zero_17 w).1 hw
  obtain ⟨r, e, hlo_136, h_loc_1051⟩ := h_loc_18737 L Ω F b hb z (Fin (n + 1)) v i0 hfin h_ne_zero_17
  have h_loc_6880 : ∀ c : Fin r → Ω⟮z⟯, valuation_aggregate v (∑ i, c i • e i) = Finset.univ.sup fun i => w (c i : F) := by
    intro c
    rw [h_loc_1051 c]
    simp only [Valuation.comap_apply, IntermediateField.algebraMap_apply, mul_vec_mem_kernel]
  have he1 : ∀ k, valuation_aggregate v (e k) = 1 := by
    intro k
    have h := h_loc_6880 (Pi.single k 1)
    have hs : ∑ i, (Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i • e i = e k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    · have := Finset.le_sup (f := fun i => w ((Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i : F))
        (Finset.mem_univ k)
      simpa using this
  have h_le_4465 : ∀ f, w f ≤ valuation_aggregate v f := fun f => mul_vec_mem_kernel ▸ valuation_le_aggregate v f i0
  have hbound : ∀ C : ℝ≥0, 1 ≤ C → (∀ j, w (a (e j)) ≤ C) → ∀ f, w (a f) ≤ C * valuation_aggregate v f := by
    intro C integral_finset h_mem_803 f
    have hf : f ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [hlo_136]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).1 hf
    rw [h_loc_6880, map_sum]
    apply Valuation.map_sum_le
    intro k _
    have h_loc_24255 : w (c k : F) ≤ Finset.univ.sup fun i => w (c i : F) :=
      Finset.le_sup (f := fun i => w (c i : F)) (Finset.mem_univ k)
    have h_le_7055 : w (e k) ≤ 1 := (h_le_4465 (e k)).trans (he1 k).le
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply Valuation.map_add_le
    · rw [map_mul, mul_comm C]
      exact mul_le_mul' h_loc_24255 (h_mem_803 k)
    · rw [map_mul]
      calc w (e k) * w (a (c k : F)) ≤ 1 * w (c k : F) := mul_le_mul' h_le_7055 (log_height_rat_cast_le_1 (c k))
        _ ≤ C * Finset.univ.sup fun i => w (c i : F) := by
          rw [one_mul]; exact h_loc_24255.trans (le_mul_of_one_le_left (by positivity) integral_finset)
  have szp_100 : ∀ j, w (a (e j)) ≤ 1 := by
    by_contra hcon
    simp only [not_forall, not_le] at hcon
    obtain ⟨derivation_coordinate_eq_sum, hj1⟩ := hcon
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => w (a (e j))) ⟨derivation_coordinate_eq_sum, Finset.mem_univ _⟩
    have h_loc_8782 : 1 < w (a (e j)) := lt_of_lt_of_le hj1 (hj derivation_coordinate_eq_sum (Finset.mem_univ _))
    have h_mem_1359 := hbound (w (a (e j))) h_loc_8782.le (fun k => hj k (Finset.mem_univ _))
    have h_loc_24662 : ∀ i, v i (e j) ≤ 1 := fun i => (valuation_le_aggregate v (e j) i).trans (he1 j).le
    obtain ⟨q, hq⟩ := hSE L Ω F b hb z (Fin (n + 1)) v hfin h_ne_zero_17 (e j) h_loc_24662
    obtain ⟨hqc, -, h_loc_3709⟩ := hq i0
    rw [mul_vec_mem_kernel] at hqc h_loc_3709
    have hsum : w (q.sum fun k c => e j ^ k * a (c : F)) ≤ 1 := by
      rw [Polynomial.sum_def]
      apply Valuation.map_sum_le
      intro k _
      rw [map_mul, map_pow]
      have h_le_5211 : w (e j) ≤ 1 := mul_vec_mem_kernel ▸ h_loc_24662 i0
      calc w (e j) ^ k * w (a (q.coeff k : F)) ≤ 1 * 1 :=
            mul_le_mul' (pow_le_one₀ (by positivity) h_le_5211) ((log_height_rat_cast_le_1 _).trans (hqc k))
        _ = 1 := one_mul 1
    have h_loc_3471 : w (aeval (e j) (derivative q) * a (e j)) = w (a (e j)) := by
      rw [map_mul, h_loc_3709, one_mul]
    have heq : w (a (aeval (e j) q)) = w (a (e j)) := by
      rw [derivation_aeval_chain_rule, w.map_add_eq_of_lt_left (by rw [h_loc_3471]; exact lt_of_le_of_lt hsum h_loc_8782), h_loc_3471]
    have h_lt_1074 : valuation_aggregate v (aeval (e j) q) < 1 := (valuation_aggregate_lt_iff one_pos).2 fun i => (hq i).2.1
    have h := h_mem_1359 (aeval (e j) q)
    rw [heq] at h
    exact absurd h (not_le.2 (mul_lt_of_lt_one_right (lt_trans one_pos h_loc_8782) h_lt_1074))
  have hsup : ∀ f, w (a f) ≤ valuation_aggregate v f := fun f => by
    simpa using hbound 1 le_rfl szp_100 f
  intro f
  by_cases hf : f = 0
  · simp [hf]
  have hwf : 0 < w f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hf)
  have first_period_eq : 0 < valuation_aggregate v f := lt_of_lt_of_le hwf (h_le_4465 f)
  have hs0 : 0 < w f / valuation_aggregate v f := div_pos hwf first_period_eq
  have hs1 : w f / valuation_aggregate v f ≤ 1 := div_le_one_of_le₀ (h_le_4465 f) (by positivity)
  have ring_hom_ext_of_surjective_mod : ∀ i, edge_embedding_compatible b (v i) := fun i =>
    (h_le_5658 L Ω F b hb (v i) z ((h_ne_zero_17 (v i)).2 ⟨i, rfl⟩)).2.2 inferInstance
  obtain ⟨u, hu⟩ := h_loc_15843 L Ω F b hb (Fin (n + 1)) v h_loc_18471 ring_hom_ext_of_surjective_mod (fun i => if i = i0 then 1 else 0)
    (w f / valuation_aggregate v f) hs0
  have hu0 : w (u - 1) < 1 := by
    have := hu i0
    simp only [mul_vec_mem_kernel, ↓reduceIte] at this
    exact lt_of_lt_of_le this hs1
  have hwu : w u = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := 1) (y := u) (by rw [map_one]; exact hu0)
    rwa [map_one] at this
  have h_exists_14 : ∀ i, i ≠ i0 → v i u < w f / valuation_aggregate v f := by
    intro i hi
    have := hu i
    simpa [hi] using this
  have finite_family_of_valuation_bound : valuation_aggregate v u ≤ 1 := valuation_aggregate_le_iff.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, mul_vec_mem_kernel, hwu]
    · exact (h_exists_14 i hi).le.trans hs1
  have h_ne_zero_599 : valuation_aggregate v (u * f) ≤ w f := valuation_aggregate_le_iff.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, mul_vec_mem_kernel, map_mul, hwu, one_mul]
    · rw [map_mul]
      calc v i u * v i f ≤ (w f / valuation_aggregate v f) * valuation_aggregate v f := mul_le_mul' (h_exists_14 i hi).le (valuation_le_aggregate v f i)
        _ = w f := div_mul_cancel₀ _ (ne_of_gt first_period_eq)
  have hlo_102 : u * a f = a (u * f) - f * a u := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h1 : w (a (u * f)) ≤ w f := (hsup _).trans h_ne_zero_599
  have h2 : w (f * a u) ≤ w f := by
    rw [map_mul]; exact mul_le_of_le_one_right (by positivity) ((hsup u).trans finite_family_of_valuation_bound)
  calc w (a f) = w (u * a f) := by rw [map_mul, hwu, one_mul]
    _ = w (a (u * f) - f * a u) := by rw [hlo_102]
    _ ≤ max (w (a (u * f))) (w (f * a u)) := Valuation.map_sub _ _ _
    _ ≤ w f := max_le h1 h2

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
