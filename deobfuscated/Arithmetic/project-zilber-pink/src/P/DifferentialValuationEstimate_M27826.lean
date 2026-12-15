import Mathlib
import P.DifferentialFamilyEstimate_M15750

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K.ContinuousDerivative_3

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem differential_valuation_estimate_1 (h1 : coordinate_field) (h_loc_13632 : smooth_action_condition_2) (h2b : differential_order_extension_from_graph) (h_lt_1297 : controlled_differential_factorization_prod_map) (h_loc_20182 : differentiability_condition_46) (h_loc_1004 : differential_continuity_condition_1) (h5 : EffectiveFiberHypotheses)
    (abv_100 : continuous_derivative_condition_5) (C : ScaledLaurentMonomialData X) (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V)
    (Z : Finset X) (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2)
    (hb : Monotone b) (h_subset_84 : differential_valuation_family_bound C b) (hN : ControlledMovingFrame C α ξ) (hFI : ControlledDifferentialFactorization C α ξ K c) (hF : differential_order_condition_1 C α F)
    (hdim : finrank ℝ V + 2 = finrank ℝ X) (hH : regular_on C.U (fun x => (F x, c x)))
    (int_109 : ∀ x ∈ Z, x ∈ C.U ∧ (F x, c x) = 0) :
    (Z.card : ℝ) ≤ 2 * (16 * ((α : ℝ) * K + 3) + 4) * b (M ^ 9) := by
  classical
  have hS := hN.smooth
  obtain ⟨ρ, hρ, h_lt_505, h_loc_19504⟩ := hN.homogeneous_dehomogenization_bound
  set R₀ : ℝ := ∑ x ∈ Z, ρ x with hR₀
  have h_le_3826 : ∀ x ∈ Z, ρ x ≤ R₀ := fun x hx =>
    Finset.single_le_sum (f := ρ) (fun y hy => h_lt_505 y (int_109 y hy).1) hx
  set is_admissible_complex_vector : Set X := {x | x ∈ C.U ∧ ρ x ≤ R₀ + 1} with hKc
  have hKU : is_admissible_complex_vector ⊆ C.U := fun x hx => hx.1
  obtain ⟨ε, hε, h_loc_2874⟩ := (h_loc_20182 X _ _ _ hH).2.2 is_admissible_complex_vector (h_loc_19504 _) hKU
  obtain ⟨B, hB⟩ := (h_loc_19504 (R₀ + 1)).exists_bound_of_continuousOn (f := c)
    (hFI.diff.continuousOn.mono hKU)
  have hcd : ∀ x ∈ C.U, DifferentiableAt ℝ c x := fun x hx =>
    (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F y, c y)) x ζ = (fderiv ℝ F x ζ, fderiv ℝ c x ζ) := by
    intro x hx ζ
    rw [(differentiable_at_of_order h1 hS hF hx).fderiv_prodMk (hcd x hx)]; rfl
  set W : ℝ := 16 * ((α : ℝ) * K + 3) + 4 with hW
  have h_ne_zero_699 : 0 ≤ W := by positivity
  have key : ∀ G : ℕ, (G : ℝ) * Z.card ≤ b (M ^ 9) * (W * (2 * G + 16 * |B| / ε + 8)) := by
    intro G
    set d : Fin G → V × ℂ := fun g => (0, Complex.exp (((g : ℝ) / G : ℝ) * Complex.I)) with hd
    obtain ⟨R, -, h_le_389, hex⟩ := h_loc_1004 X _ C.U _ ρ R₀ (Z × Fin G) (fun i => i.1.1) (fun i => d i.2) hH
      ((h1 X C).1 hS ℝ α ρ (norm_bound_of_generated_degree h1 hρ)) h_loc_19504 fun i => ⟨(int_109 _ i.1.2).1, h_le_3826 _ i.1.2, fun h =>
        Complex.exp_ne_zero _ (congrArg Prod.snd h)⟩
    choose τ σ hτ hL h0 h_le_7878 ζ hζ1 h_le_3679 using hex
    have hL' : ∀ i, Lift C.U (fun x => (F x, c x)) 0 (d i.2) 0 (τ i) (σ i) := fun i => by
      have := hL i
      simp only [(int_109 _ i.1.2).2] at this
      exact this
    set e : Z × Fin G → X := fun i => σ i (τ i) with he
    have heU : ∀ i, e i ∈ C.U ∧ (F (e i), c (e i)) = τ i • d i.2 := fun i => by
      simpa using (hL' i).2 (τ i) ⟨(hτ i).le, le_rfl⟩
    have heF : ∀ i, F (e i) = 0 := fun i => by simpa [hd] using congrArg Prod.fst (heU i).2
    have h_le_1624 : ∀ i, e i ∈ is_admissible_complex_vector := fun i => ⟨(heU i).1, by rw [h_le_7878 i]; exact h_le_389.le⟩
    have h_loc_654 : differential_order_condition_1 C α (fun x => ρ x - R) :=
      norm_bound_of_generated_degree h1 (.congr (fun x _ => by ring) (.add hρ (.mono (Nat.zero_le _) (.const (-R)))))
    have h_mem_1606 : ∀ x ∈ C.U, ∀ z, fderiv ℝ (fun y => (F y, ρ y - R)) x z =
        (fderiv ℝ F x z, fderiv ℝ ρ x z) := by
      intro x hx z
      rw [(differentiable_at_of_order h1 hS hF hx).fderiv_prodMk (differentiable_at_of_order h1 hS h_loc_654 hx), fderiv_sub_const]; rfl
    obtain ⟨n, a, a', s, hn, hcov, h_exists_154⟩ := differential_family_estimate_2 h1 h_loc_13632 h2b h_lt_1297 h_loc_20182 h5 C M α K b ξ c
      (fun x => (F x, ρ x - R)) (Finset.univ.image e) hM hX hα2 hα hb h_subset_84 hN hFI (differential_order_closure hF h_loc_654)
      (by rw [finrank_prod, finrank_self]; omega) is_admissible_complex_vector (h_loc_19504 _) hKU
      (fun x hx h => ⟨hx, by have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this; linarith⟩)
      (fun x hx z coordinate_height_bound_one hz2 => (hH.2.2 x hx).1 (by
        rw [h_mem_1606 x hx] at coordinate_height_bound_one
        rw [hfd x hx, map_zero, hz2, show fderiv ℝ F x z = 0 from congrArg Prod.fst coordinate_height_bound_one]; rfl))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨(heU i).1, by rw [heF i, h_le_7878 i, sub_self]; rfl, ?_⟩
        rintro ⟨v, r⟩
        obtain ⟨z, hz⟩ := (hH.2.2 _ (heU i).1).2 (v, 0)
        rw [hfd _ (heU i).1] at hz
        have shifted_commutator_sandwich_eq_zero : fderiv ℝ F (e i) (ζ i) = 0 := by
          have := hζ1 i
          rw [hfd _ (heU i).1] at this
          exact congrArg Prod.fst this
        have mul_106 : fderiv ℝ ρ (e i) (ζ i) ≠ 0 := h_le_3679 i
        refine ⟨z + ((r - fderiv ℝ ρ (e i) z) / fderiv ℝ ρ (e i) (ζ i)) • ζ i, ?_⟩
        rw [h_mem_1606 _ (heU i).1, map_add, map_add, map_smul, map_smul, shifted_commutator_sandwich_eq_zero, smul_zero, add_zero,
          show fderiv ℝ F (e i) z = v from congrArg Prod.fst hz, smul_eq_mul]
        congr 1
        field_simp
        ring)
    choose sec_103 tt h_loc_16547 hst using fun i => hcov (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    have hsep : ∀ (p p' : Z) (g : Fin G) (s' : V × ℂ → X),
        ContinuousOn s' (ball (F (e (p, g)), c (e (p, g))) ε) →
        s' (F (e (p, g)), c (e (p, g))) = e (p, g) →
        (∀ v ∈ ball (F (e (p, g)), c (e (p, g))) ε, s' v ∈ C.U ∧ (F (s' v), c (s' v)) = v) →
        (F (e (p', g)), c (e (p', g))) ∈ ball (F (e (p, g)), c (e (p, g))) ε →
        e (p', g) = s' (F (e (p', g)), c (e (p', g))) → p = p' := by
      intro p p' g s' bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data normal_level_polynomial_bound
      have := coefficient_property_of_finite_expansion h_loc_20182 hH (hτ (p, g)).le (hτ (p', g)).le (hL' (p, g)) (hL' (p', g)) s' bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data normal_level_polynomial_bound
      rw [h0, h0] at this
      exact Subtype.ext this
    set E : Fin n → Fin G → Finset ℝ := fun j g =>
      (Finset.univ.filter fun p : Z => sec_103 (p, g) = j).image fun p => tt (p, g) with hE
    have h_loc_3361 : ∀ j g, ∀ t ∈ E j g, ∃ p : Z, tt (p, g) = t ∧ t ∈ Ioo (a j) (a' j) ∧ s j t = e (p, g) := by
      intro j g t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain rfl := (Finset.mem_filter.1 hp).2
      exact ⟨p, rfl, h_loc_16547 _, hst _⟩
    have hcard : ∀ g, ∑ j, (E j g).card = Z.card := by
      intro g
      have : ∀ j, (E j g).card = (Finset.univ.filter fun p : Z => sec_103 (p, g) = j).card := by
        intro j
        refine Finset.card_image_of_injOn fun p hp p' hp' hpp => ?_
        have e1 := (Finset.mem_filter.1 hp).2
        have e2 := (Finset.mem_filter.1 hp').2
        have spe_100 : e (p', g) = e (p, g) := by
          rw [← hst (p, g), ← hst (p', g), e1, e2]; exact congrArg _ hpp.symm
        obtain ⟨s', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := h_loc_2874 _ (h_le_1624 (p, g))
        exact hsep p p' g s' bracket_quadratic_form_le definable_formula_exists_arrays eva_104 (by rw [spe_100]; exact mem_ball_self hε) (by rw [spe_100]; exact definable_formula_exists_arrays.symm)
      simp only [this]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      simp
    have bounded_field_representation_one : ∀ j, (∑ g, ((E j g).card : ℝ)) ≤ W * (2 * G + 16 * |B| / ε + 8) := by
      intro j
      obtain ⟨hc, hp, κ', h_arg_14523, Φ, Φ', hk⟩ := h_exists_154 j
      have hF0 : ∀ t ∈ Icc (a j) (a' j), F (s j t) = 0 := fun t ht => congrArg Prod.fst (hp t ht).2
      refine abv_100 (a j) (a' j) _ |B| ε G (fun t => c (s j t)) κ' h_arg_14523 Φ Φ' (E j) hε (by positivity)
        (abs_nonneg _) (fun t ht => ?_) (fun g t ht => ?_) (fun g t ht t' ht' hlt => ?_)
      · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := hk t ht
        obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := hp t (Ioo_subset_Icc_self ht)
        refine ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le, le_trans (hB _ ⟨u1, ?_⟩) (le_abs_self _)⟩
        have := congrArg Prod.snd mem_subfield_of_algebraic_sequence
        simp only [Prod.snd_zero] at this
        linarith
      · obtain ⟨p, -, u1, mem_subfield_of_algebraic_sequence⟩ := h_loc_3361 j g t ht
        refine ⟨u1, ?_⟩
        have triple_sub_one_mul_eq_zero : c (e (p, g)) = τ (p, g) • Complex.exp (((g : ℝ) / G : ℝ) * Complex.I) :=
          congrArg Prod.snd (heU (p, g)).2
        show (c (s j t) * _).im = 0
        rw [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, Complex.real_smul, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel]
        simp
      · by_contra hcon
        push Not at hcon
        obtain ⟨p, v0, v1, v2⟩ := h_loc_3361 j g t ht
        obtain ⟨p', wei_121, tez_100, twm_100⟩ := h_loc_3361 j g t' ht'
        have hsub : Icc t t' ⊆ Icc (a j) (a' j) := Icc_subset_Icc v1.1.le tez_100.2.le
        obtain ⟨s', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := h_loc_2874 _ (h_le_1624 (p, g))
        have hball : ∀ x ∈ Icc t t', (F (s j x), c (s j x)) ∈ ball (F (e (p, g)), c (e (p, g))) ε := by
          intro x hx
          rw [mem_ball, Prod.dist_eq, hF0 x (hsub hx), heF, dist_self, ← v2, dist_eq_norm]
          exact max_lt hε (hcon x hx)
        have hcont : ContinuousOn (fun x => (F (s j x), c (s j x))) (Icc t t') :=
          hH.2.1.continuousOn.comp (hc.mono hsub) fun x hx => (hp x (hsub hx)).1
        have := (h_loc_20182 X _ _ _ hH).1 t t' (s j) (fun x => s' (F (s j x), c (s j x))) (hc.mono hsub)
          (bracket_quadratic_form_le.comp hcont hball)
          (fun x hx => ⟨(hp x (hsub hx)).1, (eva_104 _ (hball x hx)).1, (eva_104 _ (hball x hx)).2.symm⟩)
          ⟨t, ⟨le_rfl, hlt.le⟩, by show s j t = s' _; rw [v2]; exact definable_formula_exists_arrays.symm⟩ t' ⟨hlt.le, le_rfl⟩
        have hpp := hsep p p' g s' bracket_quadratic_form_le definable_formula_exists_arrays eva_104 (by rw [← twm_100]; exact hball t' ⟨hlt.le, le_rfl⟩)
          (by rw [← twm_100]; exact this)
        rw [← v0, ← wei_121, hpp] at hlt
        exact lt_irrefl _ hlt
    calc (G : ℝ) * Z.card = ∑ g : Fin G, ∑ j, ((E j g).card : ℝ) := by
          simp only [← Nat.cast_sum, hcard]; simp
      _ = ∑ j, ∑ g : Fin G, ((E j g).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, W * (2 * G + 16 * |B| / ε + 8) := Finset.sum_le_sum fun j _ => bounded_field_representation_one j
      _ = n * (W * (2 * G + 16 * |B| / ε + 8)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  by_contra hcon
  push Not at hcon
  obtain ⟨G, hG⟩ := exists_nat_gt (b (M ^ 9) * (W * (16 * |B| / ε + 8)) / (Z.card - 2 * W * b (M ^ 9)))
  rw [div_lt_iff₀ (by linarith)] at hG
  have := key G
  linarith

end ContinuousDifferentiability_1.K.ContinuousDerivative_3

namespace ContinuousDifferentiability_1.K

open Module ContinuousDerivative_3

theorem dominates_ackermann_of_coordinate_hypotheses (h1 : coordinate_field) (h_loc_13632 : smooth_action_condition_2) (h2b : differential_order_extension_from_graph) (h_lt_1297 : controlled_differential_factorization_prod_map) (h_loc_20182 : differentiability_condition_46) (h_loc_1004 : differential_continuity_condition_1) (h5 : EffectiveFiberHypotheses)
    (abv_100 : continuous_derivative_condition_5) : dominates_ackermann := by
  intro X V _ _ _ _ _ _ C M K b ξ c F Z hM hK hX hb h_subset_84 hN hFI hF int_109
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hS := hN.smooth
  have hdim : finrank ℝ (V × ℂ) = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun y => (F y, c y)) x₀).toLinearMap
      (int_109 x₀ hx₀).2.2).finrank_eq.symm
  obtain ⟨μ, A, k, g, -, -, hμ, hA, -, -⟩ := hFI.ex
  obtain ⟨J, blo_104, h_loc_13515⟩ := ((h1 X C).2.2.1 (V × ℂ) (M + M)
    (fun x => ((fderiv ℝ F x).prod (A x)).comp (ξ x))
    (fun e => differential_order_closure (differential_order_directional_derivative h1 hN hF e) (differential_order_mono_1 (hA e) (by omega)))).1 hdim
  have hJ2 : GeneratedDegreeBound C (2 * M ^ 2) J := .mono (by nlinarith) blo_104
  have hiff : ∀ x ∈ C.U, J x ≠ 0 ↔ Function.Bijective (fderiv ℝ (fun y => (F y, c y)) x) := by
    intro x hx
    have hcd : DifferentiableAt ℝ c x :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
    have e : ⇑(fderiv ℝ (fun y => (F y, c y)) x) =
        (Equiv.prodCongr (Equiv.refl V) (Equiv.mulLeft₀ (μ x) (hμ x hx).1)) ∘
          ((fderiv ℝ F x).prod (A x)) := by
      funext z
      rw [(differentiable_at_of_order h1 hS hF hx).fderiv_prodMk hcd]
      exact Prod.ext rfl ((hμ x hx).2 z)
    rw [h_loc_13515 x, e, Equiv.comp_bijective]
    exact Function.Bijective.of_comp_iff (⇑((fderiv ℝ F x).prod (A x))) (hN.bij x hx)
  obtain ⟨hN1, h_arg_2443⟩ := (h_lt_1297 X X C M ξ (by omega) hN).1 _ J hJ2
  have h_loc_18083 : 100 ≤ M ^ 2 := by nlinarith
  have h_loc_10984 : 10 * M ≤ M ^ 2 := by nlinarith
  have h_loc_3471 := differential_valuation_estimate_1 h1 h_loc_13632 h2b h_lt_1297 h_loc_20182 h_loc_1004 h5 abv_100 (C.exists_column_choice_for_det_product J) M (M + 2 * M ^ 2 + 2) K
    (fun m => b (m + 2 * M ^ 2 + 3)) ξ c F Z hM hX (by omega) (by omega)
    (fun _ _ h => hb (by omega)) ((h2b X C b _ hS).2.1 J hJ2 h_subset_84) hN1 (h_arg_2443 K c hFI)
    (fun l => generated_degree_bound_extend J (.mono (by omega) (hF l)))
    (by rw [← hdim, finrank_prod, Complex.finrank_real_complex])
    ⟨hN1.smooth.1, (((h1 X C).1 hS V M F hF).prodMk hFI.diff).mono fun x hx => hx.1,
      fun x hx => (hiff x hx.1).1 hx.2⟩
    fun x hx => ⟨⟨(int_109 x hx).1, (hiff x (int_109 x hx).1).2 (int_109 x hx).2.2⟩, (int_109 x hx).2.1⟩
  have log_height_nat_cast_le_finrank_mul : Z.card ≤ 2 * (16 * ((M + 2 * M ^ 2 + 2) * K + 3) + 4) * b (M ^ 9 + 2 * M ^ 2 + 3) := by
    exact_mod_cast h_loc_3471
  have h_loc_102 : M ^ 2 ≤ M ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hlo_156 : 10 * M ^ 9 ≤ M ^ 10 := by rw [pow_succ' M 9]; exact Nat.mul_le_mul_right _ hM
  refine log_height_nat_cast_le_finrank_mul.trans (Nat.mul_le_mul ?_ (hb (by omega)))
  have finite_prime_condition_of_max_valuation_diff : M ^ 4 = M ^ 2 * M ^ 2 := by ring
  have bracket_quadratic_form_le : (M + 2 * M ^ 2 + 2) * K ≤ 3 * M ^ 2 * K := Nat.mul_le_mul_right _ (by omega)
  have definable_formula_exists_arrays : 100 * (M ^ 2 * K) ≤ K * M ^ 4 := by rw [finite_prime_condition_of_max_valuation_diff]; nlinarith [Nat.zero_le (M ^ 2 * K)]
  have eva_104 : 100 ≤ M ^ 2 * K := by nlinarith
  nlinarith

end ContinuousDifferentiability_1.K
