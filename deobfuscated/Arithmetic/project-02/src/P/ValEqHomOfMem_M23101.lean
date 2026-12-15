module
public import P.EvalWeightedHomogeneousScale_M41776

@[expose] public section

noncomputable section
namespace w_arith.V.has_negligible_height
open NumberField Height Module AbcStatement_1 MvPolynomial

section Values
variable {K F : Type} [Field K] [Field F]

private lemma val_eq_hom_of_mem (z : FieldValuedPoint K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold FieldValuedPoint.val; simp [h]

private lemma place_val_zero (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem _)]; exact map_zero z.φ

private lemma val_100 (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem _)]; exact map_one z.φ

private lemma specialization_bound_of_alg_size (z : FieldValuedPoint K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [val_eq_hom_of_mem z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma jacobian_eq_derivation_jacobian (P : Pair) (u : Fin P.n → P.K) : der_108 P.aev_100 u = P.der_117 u := by
  rw [der_108, Pair.der_117, ← Matrix.det_transpose]; rfl

private lemma fg_top_of_polynomial_reconstruction (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG := by
  classical
  exact ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.integral_comparison_eq]⟩

private lemma adelic_height_one_eq_zero {F B ι : Type} [Field F] [NumberField F] [IsEmpty ι] (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : adelic_height (fun _ => (1 : F)) u a b = 0 := by
  simp [adelic_height]

private lemma log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))

private lemma coordinate_height_le_weighted_scale (coordinate : log_height_coord_le_of_first_eq_one) (P : Pair) {F : Type} [Field F] [NumberField F]
    (z : FieldValuedPoint P.K F) (i : Fin (P.M + 1)) : ht (z.val (P.x i)) ≤ eval_weighted_homogeneous_scale P z := by
  have h0 : z.val (P.x 0) = 1 := by rw [P.x_zero, val_100]
  unfold ht eval_weighted_homogeneous_scale
  gcongr
  exact coordinate F P.M (fun i => z.val (P.x i)) h0 i

private abbrev embedded_coordinate_family (P : Pair) (𝒰 : Fra_100 P) (X : FieldWithFinitelyGeneratedSubfield) (ι : P.K →+* X.K) : Type :=
  {p : 𝒰.B × (Fin X.s → Fin P.n) // der_108 X.D (ι ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}

private lemma exists_finite_orbit_approximation (𝒟 : Set ℕ) (gate : FiniteIndexData 𝒟) (P : Pair) (𝒰 : Fra_100 P) (X : FieldWithFinitelyGeneratedSubfield)
    (ι : P.K →+* X.K) [Fintype (embedded_coordinate_family P 𝒰 X ι)] :
    ∃ Adj_101 Gg : Finset X.K, (∀ y ∈ Adj_101, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : FieldValuedPoint X.K F) (J : ℝ),
        0 < J → (∀ g ∈ Gg, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
        (∀ y ∈ Adj_101, ht (z.val y) ≤ ρ * J) → (∀ g ∈ Gg, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * d * J ≤ adelic_height (fun β : embedded_coordinate_family P 𝒰 X ι => z.val (der_108 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
          (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a b →
        ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
          eval (fun i => z.val (X.T i)) H = 0 := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ∅, by simp, fun δ hδ C => ⟨0, fun d _ c _ => ⟨1, one_pos, ?_⟩⟩⟩
    intro F _ _ hd z J blo_104 _ _ _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β : embedded_coordinate_family P 𝒰 X ι => z.val (der_108 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) = fun _ => 1 := by
      funext β; rw [der_108, Matrix.det_isEmpty, val_100]
    rw [h1, adelic_height_one_eq_zero] at hle
    have h_loc_9470 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    exact absurd hle (not_le.mpr (mul_pos (mul_pos hδ h_loc_9470) blo_104))
  · obtain ⟨Adj_101, Gg, h_mem_2392, -, -, hg⟩ := gate X hs (embedded_coordinate_family P 𝒰 X ι) (fun β => ι ∘ 𝒰.u β.1.1 ∘ β.1.2)
      (fun β i => (map_ne_zero ι).mpr (𝒰.ne_zero _ _)) (fun β => β.2)
    refine ⟨Adj_101, Gg, h_mem_2392, fun δ hδ C => ?_⟩
    obtain ⟨e, he⟩ := hg δ hδ C
    refine ⟨e, fun d hd c hc => ?_⟩
    obtain ⟨ρ, hρ, h⟩ := he d hd c hc
    exact ⟨ρ, hρ, fun F _ _ hF z J _ hG hD hS hC a b hle => h F hF z J hG hD hS hC a b hle⟩

theorem number_field_absolute_value_property_8 : admissible_degree_set_of_finite_index := by
  intro exists_bounded_rational_representation coordinate compare contraction 𝒟 gate P 𝒰 ε hε γ _ X c ι T₀ hκ hT hgen
  classical
  obtain ⟨period_function_space, C0, analytic_geometry, hlo_118⟩ := exists_bounded_rational_representation P.K (Fin (P.M + 1)) P.x (Finset.univ.image 𝒰.gen)
    (fun f _ => by rw [P.integral_comparison_eq]; exact IntermediateField.mem_top)
  obtain ⟨ψ, Sc, Gc, N, h_arg_9571, -, -, hcon⟩ := contraction X P.K (fg_top_of_polynomial_reconstruction P) ι P.n P.aev_100 T₀ hT 𝒰.B 𝒰.u 𝒰.ne_zero
    (fun a => by rw [jacobian_eq_derivation_jacobian]; exact 𝒰.section_derivative_matrix_ne_zero a)
  obtain ⟨Adj_101, Gg, h_mem_2392, hg⟩ := exists_finite_orbit_approximation 𝒟 gate P 𝒰 X ι
  obtain ⟨extend_with_witnesses, C1, integral_finset, hR1⟩ := exists_bounded_rational_representation X.K γ c (Sc ∪ Adj_101) (fun f hf => by
    rw [← hκ]; rcases Finset.mem_union.1 hf with h | h
    exacts [h_arg_9571 f h, h_mem_2392 f h])
  obtain ⟨G2, card_common_zeros_le_of_not_dvd, finite_group_eq, h_le_389⟩ := exists_bounded_rational_representation X.K (γ ⊕ 𝒰.sta_100) (Sum.elim c (ι ∘ 𝒰.gen)) Gg
    (fun f _ => by rw [hgen]; exact IntermediateField.mem_top)
  obtain ⟨arithmetic_matrix_subgroup, h_loc_17460, h_le_4151⟩ : ∃ arithmetic_matrix_subgroup : Finset P.K, (∀ β i, 𝒰.u β i ∈ arithmetic_matrix_subgroup) ∧ ∀ β, P.der_117 (𝒰.u β) ∈ arithmetic_matrix_subgroup :=
    ⟨Finset.univ.image (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2) ∪ Finset.univ.image (fun β => P.der_117 (𝒰.u β)),
      fun β i => Finset.mem_union_left _ (Finset.mem_image_of_mem (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2)
        (Finset.mem_univ (β, i))),
      fun β => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun β => P.der_117 (𝒰.u β))
        (Finset.mem_univ β))⟩
  set h_loc_10932 : ℝ := (Fintype.card γ : ℝ)
  set A : ℝ := C1 * (1 + h_loc_10932)
  have hA : 0 ≤ A := mul_nonneg integral_finset (by positivity)
  obtain ⟨e, he⟩ := hg (ε / 2) (by positivity)
    (card_common_zeros_le_of_not_dvd * (1 + h_loc_10932 + Fintype.card 𝒰.sta_100 * (C0 * (P.M + 2))))
  refine ⟨period_function_space ∪ arithmetic_matrix_subgroup ∪ arithmetic_matrix_subgroup.image (·⁻¹), Gc ∪ Gg ∪ extend_with_witnesses ∪ G2, e, fun d hd η hη => ?_⟩
  obtain ⟨h_arg_4960, h_le_5044, hgd⟩ := he d hd η hη
  have hA1 : 0 < A + 1 := by linarith
  have hN1 : 0 < (N : ℝ) + Sc.card * A + 1 := by positivity
  obtain ⟨ρ, h_lt_505, h_le_5827, h_le_2977, h_le_5372⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * (A + 1) ≤ h_arg_4960 ∧
      ρ * (N + Sc.card * A + 1) ≤ ε / 2 :=
    ⟨min 1 (min (h_arg_4960 / (A + 1)) ((ε / 2) / (N + Sc.card * A + 1))),
      lt_min one_pos (lt_min (div_pos h_le_5044 hA1) (div_pos (by positivity) hN1)), min_le_left _ _,
      (le_div_iff₀ hA1).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ hN1).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ρ, h_lt_505, ?_⟩
  intro F _ _ hF z₀ z hG₀ hG h_loc_2985 hcst h_arg_10105
  obtain ⟨hdisc, a, b, hab⟩ := h_arg_10105
  have hco_100 : ∀ g ∈ Gc, g ∈ z.A := fun g h => hG g (by simp [h])
  have h_le_422 : ∀ g ∈ Gg, g ∈ z.A := fun g h => hG g (by simp [h])
  have continuous_matrix_eq : ∀ g ∈ extend_with_witnesses, g ∈ z.A := fun g h => hG g (by simp [h])
  have differential_eq : ∀ g ∈ G2, g ∈ z.A := fun g h => hG g (by simp [h])
  have hne_106 : ∀ g ∈ period_function_space, g ∈ z₀.A := fun g h => hG₀ g (by simp [h])
  have com_102 : ∀ y ∈ arithmetic_matrix_subgroup, y ≠ 0 → z₀.val y ≠ 0 := fun y hy hy0 => specialization_bound_of_alg_size z₀ hy0
    (hG₀ y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
    (hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
  set s0 := eval_weighted_homogeneous_scale P z₀ with h_arg_8832
  have h_loc_9470 : (0 : ℝ) < d := by rw [← hF]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_le_6177 : 1 ≤ ρ * s0 := le_trans (by linarith [log_abs_discr_nonneg_2 F]) hdisc
  have h_lt_803 : 0 < s0 := lt_of_not_ge fun h => by
    have := mul_nonpos_of_nonneg_of_nonpos h_lt_505.le h; linarith
  have hs0 : 1 ≤ s0 := by have := mul_le_mul_of_nonneg_right h_le_5827 h_lt_803.le; linarith
  have h_le_6154 : ∑ j, ht (z.val (c j)) ≤ h_loc_10932 * (ρ * s0) := by
    calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, ρ * s0 := Finset.sum_le_sum fun j _ => hcst j
      _ = h_loc_10932 * (ρ * s0) := by simp [h_loc_10932]
  have hS1 : ∀ f ∈ Sc ∪ Adj_101, ht (z.val f) ≤ A * (ρ * s0) := fun f hf =>
    calc ht (z.val f) ≤ C1 * (1 + ∑ j, ht (z.val (c j))) := hR1 F z continuous_matrix_eq f hf
      _ ≤ C1 * ((1 + h_loc_10932) * (ρ * s0)) := mul_le_mul_of_nonneg_left (by linarith) integral_finset
      _ = A * (ρ * s0) := by ring
  obtain ⟨a', b', hab'⟩ := compare F 𝒰.B (embedded_coordinate_family P 𝒰 X ι) (Fin P.n) (Fin X.s) Sc
    (fun β => z₀.val (P.der_117 (𝒰.u β))) (fun β i => z₀.val (𝒰.u β i))
    (fun β => z.val (der_108 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i))))
    (fun k => z.val k) (z.val ψ) N (hcon F z hco_100).1 (fun β => com_102 _ (h_le_4151 β) (𝒰.section_derivative_matrix_ne_zero β))
    (fun β i => com_102 _ (h_loc_17460 β i) (𝒰.ne_zero β i)) (fun w μ hμ hk β => by
      obtain ⟨e', eva_108, h1, h3⟩ := (hcon F z hco_100).2 w μ hμ (fun y hy => hk ⟨y, hy⟩) β
      have hj : z.val (ι (der_108 P.aev_100 (𝒰.u β))) = z₀.val (P.der_117 (𝒰.u β)) := by
        rw [jacobian_eq_derivation_jacobian]; exact h_loc_2985 (Sum.inr (Sum.inr β))
      refine ⟨⟨(β, e'), fun h0 => eva_108 (by rw [h0, place_val_zero])⟩,
        fun i' => ⟨e' i', h_loc_2985 (Sum.inr (Sum.inl (β, e' i')))⟩, ?_, ?_⟩
      · rw [← hj]; exact h1
      · intro hw; rw [← hj]; exact h3 hw) a b
  rw [hF] at hab'
  have hlh : logHeight (fun i => z₀.val (P.x i)) = d * s0 := by
    rw [h_arg_8832, eval_weighted_homogeneous_scale, hF]; field_simp
  rw [hlh] at hab
  have hK : (N : ℝ) + ∑ k : Sc, ht (z.val k) ≤ ε / 2 * s0 := by
    have e1 : ∑ k : Sc, ht (z.val k) ≤ Sc.card * (A * (ρ * s0)) := by
      calc ∑ k : Sc, ht (z.val k) ≤ ∑ _k : Sc, A * (ρ * s0) :=
            Finset.sum_le_sum fun k _ => hS1 k (Finset.mem_union_left _ k.2)
        _ = Sc.card * (A * (ρ * s0)) := by simp
    have e2 : (N : ℝ) ≤ N * (ρ * s0) := le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_6177
    have spe_100 : ((N : ℝ) + Sc.card * A) * ρ ≤ ε / 2 := by linarith
    have finite_prime_condition_of_max_valuation_diff : ((N : ℝ) + Sc.card * A) * (ρ * s0) ≤ ε / 2 * s0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right spe_100 h_lt_803.le
    linarith
  have hfin : ε / 2 * d * s0 ≤ adelic_height (fun β : embedded_coordinate_family P 𝒰 X ι => z.val (der_108 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
      (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a' b' := by
    have := mul_le_mul_of_nonneg_left hK h_loc_9470.le
    linarith
  have h_le_5125 : 0 ≤ ρ * A := mul_nonneg h_lt_505.le hA
  have h_le_6956 : ρ ≤ h_arg_4960 := by linarith
  have hD : 1 + Real.log |(discr F : ℝ)| ≤ h_arg_4960 * s0 :=
    hdisc.trans (mul_le_mul_of_nonneg_right h_le_6956 h_lt_803.le)
  have h_le_3484 : ∀ y ∈ Adj_101, ht (z.val y) ≤ h_arg_4960 * s0 := fun y hy => by
    have := hS1 y (Finset.mem_union_right _ hy)
    have h2 : A * ρ ≤ h_arg_4960 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 h_lt_803.le
    linarith
  have hx : ∑ k, ht (z₀.val (P.x k)) ≤ (P.M + 1) * s0 := by
    calc ∑ k, ht (z₀.val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), s0 := Finset.sum_le_sum fun k _ => coordinate_height_le_weighted_scale coordinate P z₀ k
      _ = (P.M + 1) * s0 := by simp
  have h_loc_18392 : ∀ i, ht (z₀.val (𝒰.gen i)) ≤ C0 * (P.M + 2) * s0 := fun i =>
    calc ht (z₀.val (𝒰.gen i)) ≤ C0 * (1 + ∑ k, ht (z₀.val (P.x k))) :=
          hlo_118 F z₀ hne_106 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      _ ≤ C0 * ((P.M + 2) * s0) := mul_le_mul_of_nonneg_left (by linarith) analytic_geometry
      _ = C0 * (P.M + 2) * s0 := by ring
  have h_mem_990 : ∀ g ∈ Gg, ht (z.val g) ≤ card_common_zeros_le_of_not_dvd * (1 + h_loc_10932 + Fintype.card 𝒰.sta_100 * (C0 * (P.M + 2))) * s0 :=
    fun g hg => by
      have h1 := h_le_389 F z differential_eq g hg
      rw [Fintype.sum_sum_type] at h1
      have h2 : ∑ i : 𝒰.sta_100, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))) ≤
          Fintype.card 𝒰.sta_100 * (C0 * (P.M + 2) * s0) := by
        calc _ ≤ ∑ _i : 𝒰.sta_100, C0 * (P.M + 2) * s0 := Finset.sum_le_sum fun i _ => by
              simp only [Sum.elim_inr, Function.comp_apply]; rw [h_loc_2985 i]; exact h_loc_18392 i
          _ = _ := by simp
      have h3 : ∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) ≤ h_loc_10932 * s0 := by
        simp only [Sum.elim_inl]
        have := mul_le_mul_of_nonneg_right h_le_5827 h_lt_803.le
        have h_le_2063 : 0 ≤ h_loc_10932 := by positivity
        exact h_le_6154.trans (mul_le_mul_of_nonneg_left (by linarith) h_le_2063)
      calc ht (z.val g) ≤ card_common_zeros_le_of_not_dvd * (1 + (∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) +
            ∑ i : 𝒰.sta_100, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))))) := h1
        _ ≤ card_common_zeros_le_of_not_dvd * ((1 + h_loc_10932 + Fintype.card 𝒰.sta_100 * (C0 * (P.M + 2))) * s0) :=
            mul_le_mul_of_nonneg_left (by linarith) finite_group_eq
        _ = _ := by ring
  exact hgd F hF z s0 h_lt_803 h_le_422 hD h_le_3484 h_mem_990 a' b' hfin

end w_arith.V.has_negligible_height
