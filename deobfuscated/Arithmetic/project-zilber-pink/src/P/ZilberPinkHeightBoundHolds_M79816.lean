import P.ExistsSymplecticActionWithShift_M15912
import P.EvalAddEqMul_M59845
import P.WeierstrassDerivativeIndependence_M72897

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.mul_pair_matrix_eq_mul_single
open Matrix Complex Filter Topology
open MatrixSubmoduleGeometry (PeriodUniformization eval_product_coeff_relation mixed_monomial_coordinate DifferentiablePointGerm FiberDegreeCompatibility exists_bounded_radical_certificate)

private theorem mixed_monomial_coordinate_zero {ι : Type} : mixed_monomial_coordinate (0 : ι → ℤ) = 0 := by
  funext i; simp [mixed_monomial_coordinate]

private theorem mixed_monomial_coordinate_add {ι : Type} (a b : ι → ℤ) : mixed_monomial_coordinate (a + b) = mixed_monomial_coordinate a + mixed_monomial_coordinate b := by
  funext i; simp [mixed_monomial_coordinate]

variable {ι : Type} [Fintype ι]

private theorem vanish_on_complex_direction {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : DifferentiablePointGerm E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    PeriodUniformization E q f (MatrixSubmoduleGeometry.exists_uniform_bound_of_small_sq_integral J t w) * exp ((Real.pi * ‖t‖ ^ 2 * exists_bounded_radical_certificate E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.exists_uniform_residue_bound q w
  have h_loc_17422 : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, PeriodUniformization, MatrixSubmoduleGeometry.exists_uniform_bound_of_small_sq_integral, h]
  have h_exists_106 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => h_loc_17422 _)
  have hI : g I = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) h_exists_106 (Set.mem_univ I)
  simpa [hg, PeriodUniformization, MatrixSubmoduleGeometry.exists_uniform_bound_of_small_sq_integral, MatrixSubmoduleGeometry.eval_product_coeff_relation, Complex.exp_ne_zero] using hI

private theorem vanish_on_line_of_dyadic_zeros {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : DifferentiablePointGerm E J f) (q w : ι → ℝ) (h : ∀ n : ℕ, f ((1 / 2 ^ n : ℝ) • w + q) = 0) (t : ℝ) :
    f (t • w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    PeriodUniformization E q f (MatrixSubmoduleGeometry.exists_uniform_bound_of_small_sq_integral J t w) * exp ((Real.pi * ‖t‖ ^ 2 * exists_bounded_radical_certificate E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.exists_uniform_residue_bound q w
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ n : ℕ, g ((1 / 2 ^ n : ℝ) : ℂ) = 0 := by
    intro n
    simp only [hg, PeriodUniformization, MatrixSubmoduleGeometry.exists_uniform_bound_of_small_sq_integral, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rw [h n]
    simp
  have h_exists_106 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / 2 ^ n : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 / 2 ^ n : ℝ)) atTop (𝓝 0) := by
          have h2 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
          simpa [one_div, Function.comp_def] using h2
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)
  have exc_101 : g (t : ℂ) = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) h_exists_106 (Set.mem_univ _)
  simp only [hg, PeriodUniformization, MatrixSubmoduleGeometry.exists_uniform_bound_of_small_sq_integral, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at exc_101
  simpa [MatrixSubmoduleGeometry.eval_product_coeff_relation, Complex.exp_ne_zero] using exc_101

variable [DecidableEq ι]

private theorem vanish_on_translated_lattice {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) (hN : 0 < N) (hL : ∀ a : ι → ℤ, N • a ∈ L)
    (hf : DifferentiablePointGerm E J f) (hz : ∀ n : ℕ, ∀ a ∈ L, f ((1 / 2 ^ n : ℝ) • w + mixed_monomial_coordinate a) = 0) :
    ∃ W ∈ FiberDegreeCompatibility J w, ∀ x ∈ W, f x = 0 := by
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | w ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + mixed_monomial_coordinate a) = 0}
  have h_loc_17868 : Submodule.span ℝ {w} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact vanish_on_line_of_dyadic_zeros hf (mixed_monomial_coordinate a) w (fun n => hz n a ha) c
  obtain ⟨U, h_le_5373, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance P ⟨_, h_loc_17868⟩
  have scaled_span_pow_mul_mem : ∀ V ∈ P, U ≤ V → V ≤ U := fun V hV hUV => by
    by_contra hVU
    exact hmax V hV (lt_of_le_of_ne hUV fun e => hVU (e ▸ le_rfl))
  have blo_104 : ∀ x ∈ U, J *ᵥ x ∈ U := by
    intro x hx
    let V := U ⊔ U.map (Matrix.mulVecLin J)
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left h_le_5373.1, fun v wed_100 a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 wed_100
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hy
      have := vanish_on_complex_direction hf (u + mixed_monomial_coordinate a) u' fun t => by
        rw [← add_assoc]
        exact h_le_5373.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + mixed_monomial_coordinate a = J *ᵥ u' + (u + mixed_monomial_coordinate a) by abel]
    exact scaled_span_pow_mul_mem V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases MatrixSubmoduleGeometry.weierstrass_derivative_independence ι U L N hN hL with log_height_rat_cast_le_1 | ⟨v, hvU, wed_100⟩
  · refine ⟨U, ⟨log_height_rat_cast_le_1, blo_104, h_le_5373.1⟩, fun x hx => ?_⟩
    simpa [mixed_monomial_coordinate_zero] using h_le_5373.2 x hx 0 L.zero_mem
  · exfalso
    let S : Set (ι → ℝ) := {x | ∃ u ∈ U, ∃ a ∈ L, x = u + mixed_monomial_coordinate a}
    have hS : ∀ x ∈ closure S, f x = 0 := by
      have hsub : S ⊆ f ⁻¹' {0} := by
        rintro _ ⟨u, hu, a, ha, rfl⟩
        exact h_le_5373.2 u hu a ha
      exact fun x hx => closure_minimal hsub (isClosed_singleton.preimage hf.cont) hx
    have log_height_add_le_of_finrank_le : ∀ y ∈ S, ∀ x ∈ closure S, x + y ∈ closure S := by
      rintro _ ⟨u, hu, a, ha, rfl⟩ x hx
      refine map_mem_closure (f := fun x => x + (u + mixed_monomial_coordinate a)) (by fun_prop) hx ?_
      rintro _ ⟨u', hu', a', ha', rfl⟩
      refine ⟨u' + u, U.add_mem hu' hu, a' + a, L.add_mem ha' ha, ?_⟩
      simp only [mixed_monomial_coordinate_add]
      abel
    let V := U ⊔ Submodule.span ℝ {v}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left h_le_5373.1, fun x hx a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (log_height_add_le_of_finrank_le _ ⟨u, hu, a, ha, rfl⟩ _ (wed_100 c))
      rwa [show c • v + (u + mixed_monomial_coordinate a) = u + c • v + mixed_monomial_coordinate a by abel] at this
    exact hvU (scaled_span_pow_mul_mem V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

private def weighted_relation_submodule {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (w : ι → ℝ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + mixed_monomial_coordinate a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j hj a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j hj a ha, hζ j hj a ha, add_zero]
  zero_mem' := by
    intro j _ a ha
    simp
  smul_mem' := by
    intro c ξ hξ j hj a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hξ j hj a ha, mul_zero]

private lemma lattice_bound_antitone_step {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (w : ι → ℝ) (n : ℕ) :
    weighted_relation_submodule r f L w (n + 1) ≤ weighted_relation_submodule r f L w n := by
  intro ξ hξ j hj a ha
  have hj2 : |2 * j| ≤ 2 ^ (n + 1) := by
    rw [abs_mul, pow_succ]
    have : |(2 : ℤ)| = 2 := by norm_num
    rw [this]
    linarith
  have h := hξ (2 * j) hj2 a ha
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at h
  exact h

theorem zilber_pink_height_bound_holds : is_admissible_matrix.galois_equivariant_correspondence_growth.height_condition_finitely_generated_subfield := by
  intro ι _ _ E J r f L N w W hN hL hf hW hξ
  set V := weighted_relation_submodule r f L w
  have hanti : Antitone V := antitone_nat_of_succ_le (lattice_bound_antitone_step r f L w)
  have eva_108 : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, h_ne_zero_246, h_loc_6851⟩ := hξ n
    have hmem : ξ ∈ V n := h_loc_6851
    rw [h, Submodule.mem_bot] at hmem
    exact h_ne_zero_246 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have szp_100 : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, h_mem_739, h_ne_zero_246⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (eva_108 n₀)
  have hF : DifferentiablePointGerm E J fun p => ∑ i, ξ i * f i p := (MatrixSubmoduleGeometry.uniform_lie_comparison_holds ι E J).2.2 r ξ f hf
  have hz : ∀ n : ℕ, ∀ a ∈ L, (fun p => ∑ i, ξ i * f i p) ((1 / 2 ^ n : ℝ) • w + mixed_monomial_coordinate a) = 0 := by
    intro n a ha
    have h1 : |(1 : ℤ)| ≤ 2 ^ n := by
      rw [abs_one]; exact one_le_pow₀ (by norm_num)
    have := szp_100 n h_mem_739 1 h1 a ha
    simpa using this
  obtain ⟨W', hW', house_zero_2⟩ := vanish_on_translated_lattice L N w hN hL hF hz
  exact ⟨ξ, h_ne_zero_246, fun x hx => house_zero_2 x (hW.2 hW' hx)⟩

end is_admissible_matrix.mul_pair_matrix_eq_mul_single
