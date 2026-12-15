import P.WeierstrassLevelStructure_M40062
import P.IdealEstimateLinearIndependence_M28107
import P.VojtaConjectureHolds_M69347

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm Module
open scoped nonZeroDivisors

section Helpers
variable {F : Type} [Field F] [NumberField F]

private lemma house_le_of_infinite_places_le (α : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w α ≤ B) :
    house α ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w α).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

omit [NumberField F] in
private lemma infinite_place_nat_cast_2 (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply, map_natCast, Complex.norm_natCast]

private lemma bound_of_house_le_exp (v : 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) :
    lie_hom_of_commutator v ≤ b := by
  unfold lie_hom_of_commutator
  rw [← Real.log_exp b]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (Real.one_le_exp hb) h)

private lemma log_degree_bound_le_twice_height_1 : Real.log (3 * degree_exponential_bound F) ≤ 2 * logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hR := log_discriminant_nonneg_3 F
  have abv_100 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hsplit : Real.log (3 * degree_exponential_bound F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
    unfold degree_exponential_bound
    rw [show 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [hsplit]
  unfold logarithmic_field_height
  nlinarith

private lemma mul_height_option_le_prod {ι : Type} (s : Finset ι) (x : ι → F) :
    Height.mulHeight (fun j : Option s => j.elim (1 : F) fun i => x i) ≤
      ∏ i : s, Height.mulHeight₁ (x i) := by
  classical
  let T : s → Fin 2 → F := fun i => ![1, x i]
  have hT : ∀ i, T i ≠ 0 := fun i h => by simpa [T] using congrFun h 0
  let g : Option s → (s → Fin 2) := fun j => j.elim (fun _ => 0) fun i a => if a = i then 1 else 0
  have hcomp : (fun j : Option s => j.elim (1 : F) fun i => x i) =
      (fun I : s → Fin 2 => ∏ a, T a (I a)) ∘ g := by
    funext j
    cases j with
    | none => simp [g, T]
    | some i =>
      simp only [Function.comp, g, T, Option.elim]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  rw [hcomp]
  refine (Height.mulHeight_comp_le g _).trans (le_of_eq ?_)
  rw [Height.mulHeight_fun_prod_eq hT]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Height.mulHeight₁_eq_mulHeight, Height.mulHeight_swap]

end Helpers

theorem finite_place_condition_holds_3 : logarithmic_height_finite_place_condition := by
  intro F _ _ ι s x
  classical
  set d : ℕ := finrank ℚ F with hd
  have has_matrix_derivative_at_ratio : 0 < d := Module.finrank_pos
  have hden : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : F) * x i) := fun i => by
    obtain ⟨n, hn, -, h⟩ := NumberField.exists_nat_le_mulHeight₁ (x i)
    exact ⟨n, hn, h⟩
  choose n hn hint using hden
  set D : ℕ := ∏ i ∈ s, n i with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hn i
  have hlt_101 : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD0
  let b : ι → 𝓞 F := fun i => ⟨(n i : F) * x i, hint i⟩
  let a : ι → 𝓞 F := fun i => ((∏ j ∈ s.erase i, n j : ℕ) : 𝓞 F) * b i
  have ha : ∀ i ∈ s, ((a i : 𝓞 F) : F) = (D : F) * x i := fun i hi => by
    have hb : ((b i : 𝓞 F) : F) = (n i : F) * x i := rfl
    simp only [a]
    push_cast
    exact (congrArg (fun y => (∏ j ∈ s.erase i, (n j : F)) * y) hb).trans
      (by rw [hD, ← Finset.mul_prod_erase s n hi]; push_cast; ring)
  let t : Option s → 𝓞 F := fun j => j.elim (D : 𝓞 F) fun i => a i
  have exc_101 : t ≠ 0 := fun h => hD0 (by simpa [t] using congrFun h none)
  have h_loc_9666 : ((t none : 𝓞 F) : F) = D := by simp [t]
  have h_loc_24380 : ∀ i : s, ((t (some i) : 𝓞 F) : F) = (D : F) * x i := fun i => ha i i.2
  have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one exc_101
  set Φ : ℝ := ∏ᶠ v : FinitePlace F, ⨆ j, v ((t j : 𝓞 F) : F) with hΦ
  set M : InfinitePlace F → ℝ := fun w => ⨆ j, w ((t j : 𝓞 F) : F) with hM
  have h_loc_17493 : ∀ w j, w ((t j : 𝓞 F) : F) ≤ M w := fun w j => Finite.le_ciSup_of_le j le_rfl
  have h_loc_17611 : ∀ w, (D : ℝ) ≤ M w := fun w => by
    have h := h_loc_17493 w none
    rwa [h_loc_9666, infinite_place_nat_cast_2] at h
  have h_lt_1269 : ∀ w, 0 < M w := fun w => hlt_101.trans_le (h_loc_17611 w)
  have h_loc_5813 : (fun j => ((t j : 𝓞 F) : F)) ≠ 0 := fun h => hDF (by simpa [h_loc_9666] using congrFun h none)
  set H : ℝ := Height.mulHeight (fun j => ((t j : 𝓞 F) : F)) with hH
  have h_lt_1015 : 0 < H := Height.mulHeight_pos _
  have h_mem_2347 : H = (∏ w : InfinitePlace F, M w ^ w.mult) * Φ := NumberField.mulHeight_eq h_loc_5813
  have h_le_121 : Real.log H / d ≤ ∑ i ∈ s, AbcStatement_1.ht (x i) := by
    have htx : (fun j => ((t j : 𝓞 F) : F)) = (D : F) • (fun j : Option s => j.elim (1 : F) fun i => x i) := by
      funext j
      cases j with
      | none => simp [h_loc_9666]
      | some i => simp [h_loc_24380 i]
    have h1 : H ≤ ∏ i : s, Height.mulHeight₁ (x i) := by
      rw [hH, htx, Height.mulHeight_smul_eq_mulHeight _ hDF]
      exact mul_height_option_le_prod s x
    have h2 : Real.log H ≤ ∑ i ∈ s, Height.logHeight₁ (x i) := by
      refine (Real.log_le_log h_lt_1015 h1).trans (le_of_eq ?_)
      rw [Real.log_prod (fun i _ => Height.mulHeight₁_ne_zero _)]
      exact Finset.sum_coe_sort s (fun i => Height.logHeight₁ (x i))
    simp only [AbcStatement_1.ht, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
  set c : ℝ := Real.exp (Real.log H / d) with hc
  have hcd : c ^ d = H := by
    rw [hc, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0), Real.exp_log h_lt_1015]
  set A : Ideal (𝓞 F) := Ideal.span (Set.range t) with hA
  have h_ne_zero_861 : A ≠ ⊥ := fun h => by
    have hmem : t none ∈ A := Ideal.subset_span ⟨none, rfl⟩
    rw [h, Ideal.mem_bot] at hmem
    exact hDF (by rw [← h_loc_9666, hmem]; simp)
  have hAF : (A : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 h_ne_zero_861
  set I : FractionalIdeal (𝓞 F)⁰ F :=
    (A : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.spanSingleton _ (D : F) with hI
  have hI0 : I ≠ 0 :=
    mul_ne_zero (inv_ne_zero hAF) (FractionalIdeal.spanSingleton_ne_zero_iff.2 hDF)
  have h_loc_11534 : Φ = ((A.absNorm : ℕ) : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hfin
  have h_loc_18969 : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = (D : ℝ) ^ d * Φ := by
    rw [hI, map_mul, map_inv₀, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton,
      show (D : F) = algebraMap ℚ F (D : ℚ) by simp, Algebra.norm_algebraMap, h_loc_11534]
    push_cast
    rw [abs_of_nonneg (by positivity), mul_comm]
  set iterated_twisted_derivation : InfinitePlace F → ℝ := fun w => c * D / M w with h_le_1960
  have h_le_1119 : ∀ w, 0 < iterated_twisted_derivation w := fun w => div_pos (mul_pos (Real.exp_pos _) hlt_101) (h_lt_1269 w)
  have height_bound_prod : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, iterated_twisted_derivation w ^ w.mult := by
    have hP : 0 < ∏ w : InfinitePlace F, M w ^ w.mult := Finset.prod_pos fun w _ => pow_pos (h_lt_1269 w) _
    apply le_of_eq
    simp only [h_le_1960, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← hd, mul_pow,
      hcd, h_mem_2347, h_loc_18969]
    field_simp
  obtain ⟨u, h_mem_1432, hu⟩ := ideal_estimate_linear_independence F I iterated_twisted_derivation hI0 h_le_1119 height_bound_prod
  have h_loc_4218 : I * (A : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton _ (D : F) := by
    rw [hI, mul_right_comm, inv_mul_cancel₀ hAF, one_mul]
  have hmem : ∀ j, ∃ z : 𝓞 F, (z : F) * D = u * ((t j : 𝓞 F) : F) := fun j => by
    have h1 : ((t j : 𝓞 F) : F) ∈ (A : FractionalIdeal (𝓞 F)⁰ F) :=
      (FractionalIdeal.mem_coeIdeal _).2 ⟨t j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
    have h2 := FractionalIdeal.mul_mem_mul h_mem_1432 h1
    rw [h_loc_4218, FractionalIdeal.mem_spanSingleton] at h2
    obtain ⟨z, hz⟩ := h2
    exact ⟨z, by rw [← hz, Algebra.smul_def]⟩
  set μ := degree_exponential_bound F with hμ
  have hu3 : ∀ w : InfinitePlace F, w u ≤ 3 * μ * c * D / M w := fun w => by
    have := (hu w).2
    simp only [h_le_1960] at this
    rw [mul_div_assoc] at this ⊢
    linarith [show 3 * μ * (c * D / M w) = 3 * μ * c * (D / M w) by ring]
  have hμ0 : 0 ≤ μ := by rw [hμ]; unfold degree_exponential_bound; positivity
  have h_loc_5752 : ∀ j, ∀ w : InfinitePlace F, w (u * ((t j : 𝓞 F) : F)) ≤ 3 * μ * c * D := fun j w => by
    rw [map_mul]
    calc w u * w ((t j : 𝓞 F) : F) ≤ 3 * μ * c * D / M w * M w :=
          mul_le_mul (hu3 w) (h_loc_17493 w j) (apply_nonneg _ _) ((apply_nonneg w u).trans (hu3 w))
      _ = 3 * μ * c * D := div_mul_cancel₀ _ (h_lt_1269 w).ne'
  obtain ⟨m, hm⟩ := hmem none
  rw [h_loc_9666] at hm
  have h_loc_24055 : (m : F) = u := mul_right_cancel₀ hDF hm
  have hy : ∀ i ∈ s, ∃ z : 𝓞 F, (z : F) = (m : F) * x i := fun i hi => by
    obtain ⟨z, hz⟩ := hmem (some ⟨i, hi⟩)
    rw [h_loc_24380] at hz
    exact ⟨z, mul_right_cancel₀ hDF (by rw [hz, h_loc_24055]; ring)⟩
  choose! y hy using hy
  have h_mem_1693 : ∀ w : InfinitePlace F, ∀ z : F, w (z * D) = w z * D := fun w z => by
    rw [map_mul, infinite_place_nat_cast_2]
  have h_loc_21605 : ∀ w : InfinitePlace F, w (m : F) ≤ 3 * μ * c := fun w => by
    have h := h_loc_5752 none w
    rw [h_loc_9666, ← h_loc_24055, h_mem_1693] at h
    exact le_of_mul_le_mul_right h hlt_101
  have filter_le_at_top : ∀ i ∈ s, ∀ w : InfinitePlace F, w (y i : F) ≤ 3 * μ * c := fun i hi w => by
    have h := h_loc_5752 (some ⟨i, hi⟩) w
    rw [h_loc_24380, show u * ((D : F) * x i) = ((m : F) * x i) * D by rw [← h_loc_24055]; ring, h_mem_1693, ← hy i hi] at h
    exact le_of_mul_le_mul_right h hlt_101
  have h_lt_965 : 0 < μ := by rw [hμ]; unfold degree_exponential_bound; positivity
  have h_loc_544 : 0 ≤ ∑ i ∈ s, AbcStatement_1.ht (x i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_le_5108 : 0 ≤ logarithmic_field_height F := by
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    unfold logarithmic_field_height
    have := Real.log_nonneg exists_normalized_moment_derivative
    have := log_discriminant_nonneg_3 F
    positivity
  have hB0 : 0 ≤ ∑ i ∈ s, AbcStatement_1.ht (x i) + 2 * logarithmic_field_height F := by linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 3 * μ * c ≤ Real.exp (∑ i ∈ s, AbcStatement_1.ht (x i) + 2 * logarithmic_field_height F) := by
    rw [hc, ← Real.exp_log (by positivity : (0 : ℝ) < 3 * μ), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [log_degree_bound_le_twice_height_1 (F := F)])
  obtain ⟨wei_121⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine ⟨m, y, fun h0 => ?_, ?_, fun i hi => ⟨hy i hi, ?_⟩⟩
  · have h1 := (hu wei_121).1
    rw [← h_loc_24055, h0] at h1
    simp only [map_zero] at h1
    linarith [mul_pos h_lt_965 (h_le_1119 wei_121)]
  · exact bound_of_house_le_exp m hB0 (house_le_of_infinite_places_le _ fun w => (h_loc_21605 w).trans parabolic_lie_automorphism_exp_of_nilpotent_ad)
  · exact bound_of_house_le_exp (y i) hB0 (house_le_of_infinite_places_le _ fun w => (filter_le_at_top i hi w).trans parabolic_lie_automorphism_exp_of_nilpotent_ad)

end w_arith.AllDegreesForm_1
