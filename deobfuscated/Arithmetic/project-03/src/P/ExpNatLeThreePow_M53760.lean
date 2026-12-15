import P.SkolemPositivityCriterion_M16422
import P.ComputableNatMul_M59128
import P.FinitePlaceLeOneOfIsIntegral_M55551

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

private theorem exp_nat_le_three_pow_1 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

theorem exponential_polynomial_representation_comparison (h_loc_10636 : skolem_positivity_property) {s t : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin t → ℂ} {Q' : Fin t → ℂ[X]} (hβ : Function.Injective β)
    (h_ne_zero_1056 : ∀ i, β i ≠ 0) (hQ : ∀ i, Q i ≠ 0) (hβ' : Function.Injective β')
    (h_le_4557 : ∀ j, β' j ≠ 0) (hsum : ∀ m, expPolySum_1 β Q m = expPolySum_1 β' Q' m) (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  set S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β' with hS
  have h_le_2305 : ∀ i', β i' ∈ S := fun i' =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have h_mem_1848 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ[X], P = fun b =>
      (∑ i' ∈ Finset.univ.filter (fun i' => β i' = b), Q i') -
        ∑ j ∈ Finset.univ.filter (fun j => β' j = b), Q' j := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin S.card → ℂ, γ = fun a => ((S.equivFin.symm a : S) : ℂ) := ⟨_, rfl⟩
  have h_inj_97 : Function.Injective γ := fun a b h =>
    S.equivFin.symm.injective (Subtype.ext (by rw [hγ] at h; exact h))
  have h_ne_zero_669 : ∀ a, γ a ≠ 0 := by
    intro a
    have hmem : γ a ∈ S := by rw [hγ]; exact (S.equivFin.symm a).2
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i', _, hi'⟩ | ⟨j, _, hj⟩
    · rw [← hi']; exact h_ne_zero_1056 i'
    · rw [← hj]; exact h_le_4557 j
  have hlo_133 : ∀ {u : ℕ} (b' : Fin u → ℂ) (R' : Fin u → ℂ[X]), (∀ j, b' j ∈ S) → ∀ m : ℕ,
      ∑ b ∈ S, (∑ j ∈ Finset.univ.filter (fun j => b' j = b), R' j).eval (m : ℂ) * b ^ m =
        expPolySum_1 b' R' m := by
    intro u b' R' hb' m
    rw [expPolySum_1, ← Finset.sum_fiberwise_of_maps_to (g := b') (t := S) (fun j _ => hb' j)
      (fun j => (R' j).eval (m : ℂ) * b' j ^ m)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hP0 : ∀ m : ℕ, expPolySum_1 γ (fun a => P (γ a)) m = 0 := by
    intro m
    have h1 : expPolySum_1 γ (fun a => P (γ a)) m = ∑ b ∈ S, (P b).eval (m : ℂ) * b ^ m := by
      rw [expPolySum_1, hγ]
      exact (Equiv.sum_comp S.equivFin.symm
        (fun x : S => (P x).eval (m : ℂ) * (x : ℂ) ^ m)).trans
        (Finset.sum_coe_sort S (fun b => (P b).eval (m : ℂ) * b ^ m))
    rw [h1, hP]
    simp only [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hlo_133 β Q h_le_2305 m, hlo_133 β' Q' h_mem_1848 m, hsum m, sub_self]
  have hz := h_loc_10636 S.card γ (fun a => P (γ a)) h_inj_97 h_ne_zero_669 hP0
  have hPi : P (β i) = 0 := by
    have h1 := hz (S.equivFin ⟨β i, h_le_2305 i⟩)
    rw [hγ] at h1
    simpa only [Equiv.symm_apply_apply] using h1
  have hQi : ∑ i' ∈ Finset.univ.filter (fun i' => β i' = β i), Q i' = Q i := by
    rw [Finset.sum_eq_single i]
    · intro i' hi' eva_108
      exact absurd (hβ (Finset.mem_filter.1 hi').2) eva_108
    · intro hi
      exact absurd (by simp : i ∈ Finset.univ.filter fun i' => β i' = β i) hi
  have heq : ∑ j ∈ Finset.univ.filter (fun j => β' j = β i), Q' j = Q i := by
    have h1 := hPi
    rw [hP] at h1
    simp only at h1
    rw [hQi, sub_eq_zero] at h1
    exact h1.symm
  by_cases hex : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, ?_⟩
    rw [← heq, Finset.sum_eq_single j]
    · intro j' hj' eva_108
      exact absurd (hβ' ((Finset.mem_filter.1 hj').2.trans hj.symm)) eva_108
    · intro hj'
      exact absurd (by simp [hj] : j ∈ Finset.univ.filter fun j' => β' j' = β i) hj'
  · exfalso
    push Not at hex
    rw [Finset.filter_false_of_mem (fun j _ => hex j), Finset.sum_empty] at heq
    exact hQ i heq.symm

theorem threshold_bounds_of_threshold (h_loc_10636 : skolem_positivity_property) (h_loc_23090 : skolem_positivity_criterion_3)
    {B N : ℕ → ℕ → ℕ} (hF : skolem_positivity_bound_condition B) (hS : SignThresholdWith_1 N) :
    skolem_positivity_witness_bound (combined_size_bound B N) (iterated_size_bound B) := by
  intro k H a u hu r hr s β Q complex_function_pairing h_arg_14084 M hM
  classical
  obtain ⟨K, _, _, σ, τ, exists_weighted_homogeneous_monic_relation, hτ, nonvanishing_on_closed_ball_of_frequently⟩ := hF k H a u hu
  obtain ⟨t, h_loc_7685, differential_regularity, compatible_differential_systems, hD0, h_loc_20842, h_loc_12144, hQb, h_loc_5029⟩ := nonvanishing_on_closed_ball_of_frequently r hr
  obtain ⟨h_loc_18314, -, -⟩ := h_loc_23090 k H a u hu r hr s β Q complex_function_pairing
  have h_loc_4019 : ∀ i, ∃ j, σ (h_loc_7685 j) = β i ∧ C (σ compatible_differential_systems)⁻¹ * (differential_regularity j).map σ = Q i := fun i =>
    exponential_polynomial_representation_comparison h_loc_10636 complex_function_pairing.1 complex_function_pairing.2.1 complex_function_pairing.2.2.1 h_loc_5029.1 h_loc_5029.2.1
      (fun m => (complex_function_pairing.2.2.2 m).symm.trans (h_loc_5029.2.2.2 m)) i
  choose f h_lt_674 h_mem_1557 using h_loc_4019
  have h_loc_10418 : ∀ i j, (Q i).coeff j = σ ((differential_regularity (f i)).coeff j * compatible_differential_systems⁻¹) := by
    intro i j
    rw [← h_mem_1557 i, coeff_C_mul, coeff_map, map_mul, map_inv₀]
    ring
  have h_loc_19600 : ∀ x : K, positivity_bound (B k H) x → number_field_height x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : positivity_bound ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := log_height_property K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : number_field_height x = formHeight_1 ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, number_field_height (x * y) ≤ number_field_height x + number_field_height y :=
    fun x y => (ideal_logarithm_bound period_matrix_bound_principle_holds K x y).1
  have hinv : ∀ x : K, number_field_height x⁻¹ = number_field_height x := fun x => by
    simpa using ideal_arithmetic_bound period_matrix_bound_principle_holds K x (-1)
  have h_le_7797 : ∀ i j, number_field_height ((differential_regularity (f i)).coeff j * compatible_differential_systems⁻¹) ≤ 2 * (B k H : ℝ) := by
    intro i j
    have h1 := hmul ((differential_regularity (f i)).coeff j) compatible_differential_systems⁻¹
    rw [hinv] at h1
    have h2 := h_loc_19600 _ (hQb (f i) j)
    have h3 := h_loc_19600 _ h_loc_20842
    linarith
  obtain ⟨h_arg_14588, h_loc_12658⟩ : ∃ h_arg_14588 : Fin s → K, h_arg_14588 = fun i => h_loc_7685 (f i) := ⟨_, rfl⟩
  obtain ⟨eK, h_le_1624⟩ : ∃ eK : Fin s → K,
      eK = fun i => (differential_regularity (f i)).coeff (dominantDegree_1 β Q) * compatible_differential_systems⁻¹ := ⟨_, rfl⟩
  have h_loc_24720 : ∀ i, σ (h_arg_14588 i) = β i := fun i => by rw [h_loc_12658]; exact h_lt_674 i
  have h_loc_19962 : ∀ i, σ (eK i) = (Q i).coeff (dominantDegree_1 β Q) := fun i => by
    rw [h_le_1624, h_loc_10418]
  have hlead : ∀ m, dominantLead_1 β Q m =
      (scaled_exponential_sum (fun i => σ (eK i)) (fun i => σ (h_arg_14588 i)) (dominantModulus_1 β) m).re := by
    intro m
    simp only [dominantLead_1, scaled_exponential_sum, dominantIndices_1, h_loc_24720, h_loc_19962]
  have hα0 : ∀ i, h_arg_14588 i ≠ 0 := fun i h0 => complex_function_pairing.2.1 i (by rw [← h_loc_24720 i, h0, map_zero])
  have h_le_594 : ∀ i, number_field_height (h_arg_14588 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := h_loc_19600 _ (h_loc_12144 (f i))
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    rw [h_loc_12658]; push_cast; linarith
  have h_le_7546 : ∀ i, number_field_height (eK i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    rw [h_le_1624]; push_cast; exact h_le_7797 i _
  have hneg : ∃ m₁, (scaled_exponential_sum (fun i => σ (eK i)) (fun i => σ (h_arg_14588 i))
      (dominantModulus_1 β) m₁).re < 0 := by
    obtain ⟨m₁, hm₁⟩ := h_arg_14084
    exact ⟨m₁, by rw [← hlead]; exact hm₁⟩
  obtain ⟨m, hm1, par_101, h_subset_68⟩ := embedding_height_threshold_estimate σ τ hτ s (2 * B k H) h_arg_14588 eK
    (dominantModulus_1 β) hα0 h_le_594 h_le_7546 hneg M
  rw [← hlead] at h_subset_68
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have h_le_7055 : dominantDegree_1 β Q ≤ k := by
    refine Finset.sup_le fun i _ => ?_
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hcard : (dominantIndices_1 β).card ≤ k :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hs)
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      obtain ⟨m₁, hm₁⟩ := h_arg_14084
      rw [dominantLead_1, dominantIndices_1, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, Complex.zero_re] at hm₁
      exact absurd hm₁ (lt_irrefl 0)
    · exact h0
  refine ⟨m, hm1, ?_, ?_⟩
  · refine lt_of_lt_of_le par_101 (Nat.add_le_add_left ?_ M)
    unfold iterated_size_bound
    exact le_trans (Finset.le_sup (f := fun d => submodule_height_bound_1 s d (2 * B k H))
      (Finset.mem_range.2 (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        submodule_height_bound_1 n d (2 * B k H)) (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  have h_monic_27 : combined_size_bound B N k H ≤ m := hM.trans hm1
  have h_loc_4948 : N k H ≤ m := (le_max_left _ _).trans h_monic_27
  have hTm : submodule_height_bound s (Module.finrank ℚ K) (2 * B k H) * k * k *
      3 ^ (Module.finrank ℚ K * (2 * B k H)) + 1 ≤ m := by
    refine le_trans (Nat.add_le_add_right ?_ 1) ((le_max_right _ _).trans h_monic_27)
    exact le_trans (Finset.le_sup (f := fun d => submodule_height_bound s d (2 * B k H) * k * k *
        3 ^ (d * (2 * B k H))) (Finset.mem_range.2 (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        submodule_height_bound n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H)))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  set e := dominantDegree_1 β Q with he
  set ρ := dominantModulus_1 β with hρ
  set preserves_invariant_tensors := submodule_height_bound s (Module.finrank ℚ K) (2 * B k H) with hMg
  set Cb : ℝ := (3 : ℝ) ^ (Module.finrank ℚ K * (2 * B k H)) with h_loc_3918
  have h_le_8146 : (0 : ℝ) < preserves_invariant_tensors := by
    rw [hMg]
    exact Nat.cast_pos.2 (by unfold submodule_height_bound positivity_index_bound; positivity)
  have h_loc_15676 : (preserves_invariant_tensors : ℝ) * k * k * Cb + 1 ≤ m := by
    rw [h_loc_3918]; exact_mod_cast hTm
  have h_le_4188 : 0 ≤ Cb := by rw [h_loc_3918]; positivity
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) ≤ (preserves_invariant_tensors : ℝ) * k * k * Cb := by positivity
    linarith
  have h_le_2578 : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ (preserves_invariant_tensors : ℝ) * k * k * Cb := by positivity
    linarith
  have h_mem_835 : ∀ i ∈ dominantIndices_1 β, ‖β i‖ = ρ := fun i hi => (Finset.mem_filter.1 hi).2
  have h_lt_505 : 0 < ρ := by
    have h1 : ‖β ⟨0, hs0⟩‖₊ ≤ Finset.univ.sup fun i => ‖β i‖₊ :=
      Finset.le_sup (f := fun i => ‖β i‖₊) (Finset.mem_univ _)
    have h2 : ‖β ⟨0, hs0⟩‖ ≤ ρ := by
      rw [hρ, dominantModulus_1]; exact_mod_cast h1
    exact lt_of_lt_of_le (norm_pos_iff.2 (complex_function_pairing.2.1 _)) h2
  have h_le_2103 : ∀ i j, ‖(Q i).coeff j‖ ≤ Cb := by
    intro i j
    rw [h_loc_10418, h_loc_3918]
    refine ((num_103 K).2.2.2.2.2 σ _).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans
      (exp_nat_le_three_pow_1 (Module.finrank ℚ K * (2 * B k H)))
    push_cast
    exact mul_le_mul_of_nonneg_left (h_le_7797 i j) (Nat.cast_nonneg _)
  obtain ⟨com_108, h_arg_12819⟩ : ∃ com_108 : ℂ, com_108 = ∑ i ∈ dominantIndices_1 β,
      ∑ j ∈ Finset.range e, (Q i).coeff j * (m : ℂ) ^ j * β i ^ m := ⟨_, rfl⟩
  have factorial_smul_divided_power : dominantPart_1 β Q m m = (m : ℝ) ^ e * dominantLead_1 β Q m + com_108.re := by
    have hsplit : ∑ i ∈ dominantIndices_1 β, (Q i).eval ((m : ℝ) : ℂ) * β i ^ m =
        ((m : ℝ) ^ e : ℝ) * ∑ i ∈ dominantIndices_1 β, (Q i).coeff e * β i ^ m + com_108 := by
      rw [h_arg_12819, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree < e + 1 := by
        rw [he]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (Q i).natDegree) hi)
      rw [Complex.ofReal_natCast, eval_eq_sum_range' hdi, Finset.sum_range_succ, add_mul,
        Finset.sum_mul]
      push_cast
      ring
    rw [dominantPart_1, hsplit, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have h_loc_5629 : ∀ i ∈ dominantIndices_1 β, ∀ j ∈ Finset.range e,
      (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    intro i hi j hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, h_mem_835 i hi]
    have h_le_2117 : (m : ℝ) * (m : ℝ) ^ j ≤ (m : ℝ) ^ e := by
      rw [← pow_succ']; exact pow_le_pow_right₀ h_le_2578 (Finset.mem_range.1 hj)
    have h1 : ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) ≤ Cb * (m : ℝ) ^ e :=
      mul_le_mul (h_le_2103 i j) h_le_2117 (by positivity) h_le_4188
    calc (m : ℝ) * (‖(Q i).coeff j‖ * (m : ℝ) ^ j * ρ ^ m)
        = ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) * ρ ^ m := by ring
      _ ≤ Cb * (m : ℝ) ^ e * ρ ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg h_lt_505.le _)
      _ = Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have h_mem_588 : (m : ℝ) * ‖com_108‖ ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    have hX : 0 ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by positivity
    have hce : ((dominantIndices_1 β).card : ℝ) * e ≤ k * k := by
      exact_mod_cast Nat.mul_le_mul hcard h_le_7055
    calc (m : ℝ) * ‖com_108‖
        ≤ (m : ℝ) * ∑ i ∈ dominantIndices_1 β, ∑ j ∈ Finset.range e,
            ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hm0.le
          rw [h_arg_12819]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i ∈ dominantIndices_1 β, ∑ j ∈ Finset.range e,
            (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ dominantIndices_1 β, ∑ _j ∈ Finset.range e, Cb * ((m : ℝ) ^ e * ρ ^ m) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h_loc_5629 i hi j hj
      _ = ((dominantIndices_1 β).card : ℝ) * e * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ k * k * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := mul_le_mul_of_nonneg_right hce hX
      _ = k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have hP0 : 0 < (m : ℝ) ^ e * ρ ^ m := by positivity
  have exists_homogeneous_specialization : (k : ℝ) * k * Cb < m / preserves_invariant_tensors := by
    rw [lt_div_iff₀ h_le_8146]
    linarith
  have h1 : (m : ℝ) * dominantLead_1 β Q m ≤ -(ρ ^ m) * (m / preserves_invariant_tensors) := by
    have h2 : (m : ℝ) * (-(ρ ^ m) / preserves_invariant_tensors) = -(ρ ^ m) * (m / preserves_invariant_tensors) := by ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h_subset_68 hm0.le
  have h3 : (m : ℝ) * com_108.re ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hm0.le).trans h_mem_588
  have h4 : (m : ℝ) ^ e * ((m : ℝ) * dominantLead_1 β Q m) ≤
      (m : ℝ) ^ e * (-(ρ ^ m) * (m / preserves_invariant_tensors)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg hm0.le _)
  have h5 : (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / preserves_invariant_tensors) < 0 :=
    mul_neg_of_pos_of_neg hP0 (by linarith)
  have e1 : (m : ℝ) * dominantPart_1 β Q m m =
      (m : ℝ) ^ e * ((m : ℝ) * dominantLead_1 β Q m) + (m : ℝ) * com_108.re := by
    rw [factorial_smul_divided_power]; ring
  have e2 : (m : ℝ) ^ e * (-(ρ ^ m) * (m / preserves_invariant_tensors)) + k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) =
      (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / preserves_invariant_tensors) := by ring
  have hV : dominantPart_1 β Q m m < 0 := by
    have abv_100 : (m : ℝ) * dominantPart_1 β Q m m < 0 := by linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg hm0.le hcon]
  have h_loc_25190 := hS k H a u hu r hr s β Q complex_function_pairing hs0 m h_loc_4948
  by_contra hcon
  push Not at hcon
  have hu0 : (0 : ℝ) ≤ u (skolemPeriod_1 k * m + r) := by exact_mod_cast hcon
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 hV.le]

theorem computable_of_sign_threshold (h_loc_10636 : skolem_positivity_property) (h_loc_23090 : skolem_positivity_criterion_3)
    (hF : exists_computable_skolem_positivity_bound) (hS : SignThresholdEffective_1) : skolem_positivity_condition_1 := by
  obtain ⟨B, hBc, hB⟩ := hF
  obtain ⟨N, h_le_2560, hN⟩ := hS
  exact ⟨combined_size_bound B N, iterated_size_bound B, computable_combined_threshold hBc h_le_2560,
    computable_derived_bound hBc, threshold_bounds_of_threshold h_loc_10636 h_loc_23090 hB hN⟩

end w_arith.Roth_1.Positivity_1
