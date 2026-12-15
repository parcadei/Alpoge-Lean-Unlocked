import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (exists_bounded_radical_certificate)

private lemma hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma integral_le_mul_of_pointwise_le {Y : Type} {m : ℕ} (R : BoundaryClosedFlags Y m) (g g' : Y → ℝ≥0∞) (K : ℝ≥0∞)
    (hK : K ≠ ⊤) (h : ∀ x ∈ R.Ω, g x ≤ K * g' x) : R.paired_integrals_eq_diagonal g ≤ K * R.paired_integrals_eq_diagonal g' := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  rw [← lintegral_const_mul' K _ hK]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => h x x.2.1

private lemma exp_neg_le_inverse_power (k : ℕ) (hk : 0 < k) (m : ℕ) (s A t u v : ℝ) (wed_100 : v = t + m * u)
    (hs0 : 0 ≤ s) (hA : 0 < A) (hs : s ≤ A * Real.exp (k * t)) :
    ENNReal.ofReal (Real.exp (-v)) ≤
      ENNReal.ofReal (A ^ (k : ℝ)⁻¹) * (ENNReal.ofReal s ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal (Real.exp u ^ m)⁻¹) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hneg : -(k : ℝ)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hk')
  rcases hs0.eq_or_lt with hs' | hs'
  · rw [← hs', ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hneg, ENNReal.top_mul, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hA _)).ne'
    · exact (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos (Real.exp_pos u) m))).ne'
  · rw [ENNReal.ofReal_rpow_of_pos hs', ← ENNReal.ofReal_mul (Real.rpow_nonneg hs'.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have exh_100 : Real.log s ≤ Real.log A + k * t := by
      have := Real.log_le_log hs' hs
      rwa [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have height_ratio_le := mul_le_mul_of_nonneg_right exh_100 (inv_nonneg.2 hk'.le)
    rw [add_mul, mul_comm (k : ℝ) t, mul_assoc, mul_inv_cancel₀ hk'.ne', mul_one] at height_ratio_le
    rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hs', ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add, wed_100]
    exact Real.exp_le_exp.2 (by linarith)

private lemma exists_basis_of_finite_section_span {Y : Type} [TopologicalSpace Y] {m : ℕ} (R : BoundaryClosedFlags Y m) (w : Y → ℝ)
    (hS : (Submodule.span ℂ (R.derivation_coordinate_valuation w) : Set (Y → ℂ)) = R.derivation_coordinate_valuation w)
    [Module.Finite ℂ (Submodule.span ℂ (R.derivation_coordinate_valuation w))] :
    ∃ W : Fin (dim (R.derivation_coordinate_valuation w)) → Y → ℂ, (∀ i, W i ∈ R.derivation_coordinate_valuation w) ∧ LinearIndependent ℂ W := by
  let b := Module.finBasis ℂ (Submodule.span ℂ (R.derivation_coordinate_valuation w))
  refine ⟨fun i => (b i : Y → ℂ), fun i => ?_, ?_⟩
  · have h := (b i).2
    rw [← SetLike.mem_coe, hS] at h
    exact h
  · exact b.linearIndependent.map' (Submodule.span ℂ (R.derivation_coordinate_valuation w)).subtype (Submodule.ker_subtype _)

private lemma exists_exp_bound_of_coordinate_valuation {Y : Type} [TopologicalSpace Y] {m r : ℕ} (R : BoundaryClosedFlags Y m) (w : Y → ℝ) (W : Fin r → Y → ℂ)
    (hW : ∀ i, W i ∈ R.derivation_coordinate_valuation w) : ∃ A : ℝ, 0 < A ∧ ∀ x ∈ R.Ω, sq_le_sum_norm_pow_sq W x ≤ A * Real.exp (w x) := by
  choose C hC using fun i => (hW i).2.2
  refine ⟨∑ i, |C i| + 1, by positivity, fun x hx => ?_⟩
  calc sq_le_sum_norm_pow_sq W x = ∑ i, ‖W i x‖ ^ 2 := rfl
    _ ≤ ∑ i, |C i| * Real.exp (w x) := Finset.sum_le_sum fun i _ =>
        (hC i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    _ ≤ (∑ i, |C i| + 1) * Real.exp (w x) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma weighted_section_integral_estimate {n r k : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (U : BoundaryClosedFlags X (n + 1)) (π : X' → X) (W : Fin r → X → ℂ) (φ ψ : X → ℝ) (A : ℝ) (hk : 0 < k) (hA : 0 < A)
    (hφ : ∀ x, φ x = ψ x + (2 * n + 4) * U.α x)
    (hW : ∀ x ∈ U.Ω, sq_le_sum_norm_pow_sq W x ≤ A * Real.exp (k * (ψ x + U.α x))) (F : X' → ℂ)
    (hF : F ∈ (U.pull π).exists_polynomial_of_independent_ratios ((U.pull π).vanishing_of_torsion_vanishing (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * (n + 1) + 1))) :
    F ∈ (U.pull π).exists_spanning_families_of_power_bound (φ ∘ π) := by
  obtain ⟨h_loc_577, hF0, h_monic_9⟩ := hF
  refine ⟨h_loc_577, hF0, lt_of_le_of_lt (integral_le_mul_of_pointwise_le _ _ _ (ENNReal.ofReal (A ^ (k : ℝ)⁻¹))
    ENNReal.ofReal_ne_top ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_monic_9)⟩
  intro x hx
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le)
  show ENNReal.ofReal (Real.exp (-φ (π x))) ≤ _
  have h_loc_21361 : 1 + exists_bounded_radical_certificate (U.p (π x)) = Real.exp (U.α (π x)) :=
    (Real.exp_log (add_pos_of_pos_of_nonneg one_pos (hyperbolic_bound_nonneg _))).symm
  have h := exp_neg_le_inverse_power k hk (2 * (n + 1) + 1) (sq_le_sum_norm_pow_sq W (π x)) A (ψ (π x) + U.α (π x)) (U.α (π x))
    (φ (π x)) (by rw [hφ]; push_cast; ring) (hyperbolic_bound_nonneg _) hA (hW _ hx)
  rw [← h_loc_21361] at h
  exact h

theorem prime_sum_measure : prime_sum_measure_criterion_1 := by
  intro l differential_continuity_16 diamond n d X X' _ _ U π φ hU hπ hφ
  have h_loc_25180 : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span (l.germ_control_of_bounded_norm (n + 1) X U hU).2.2.2.2.2.2.1
  obtain ⟨ψ, h_loc_8435, hψφ⟩ : ∃ ψ : X → ℝ, ψ = φ - (2 * n + 4 : ℝ) • U.α ∧
      ∀ x, φ x = ψ x + (2 * n + 4) * U.α x :=
    ⟨_, rfl, fun x => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  rw [← h_loc_8435]
  have hψ : U.IsMeromorphicUnitAtCusp ψ := h_loc_8435 ▸ Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ h_loc_25180)
  obtain ⟨positive_matrix_family_data, -, -, -, -, h_arg_6156, -⟩ := l.cover (n + 1) X X' U π d hU hπ
  have : Module.Finite ℂ (Submodule.span ℂ ((U.pull π).exists_spanning_families_of_power_bound (φ ∘ π))) :=
    ((l.module_condition (n + 1) X' (U.pull π) positive_matrix_family_data).2 _ (h_arg_6156 φ hφ)).1
  have key : ∀ c, c < U.compact_chart_density_gluing ψ → (d : ℝ) * c ≤ (n + 1).factorial * dim ((U.pull π).exists_spanning_families_of_power_bound (φ ∘ π)) := by
    intro c hc
    obtain ⟨k, h_cont_126, val_151⟩ :=
      (((differential_continuity_16 n X U ψ c hU hψ).2 hc 1 one_pos).and_eventually (eventually_ge_atTop 1)).exists
    have hk : 0 < k := val_151
    have exists_spanning_coordinates : U.IsMeromorphicUnitAtCusp ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ h_loc_25180))
    have : Module.Finite ℂ (Submodule.span ℂ (U.derivation_coordinate_valuation ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) :=
      ((l.module_condition (n + 1) X U hU).2 _ exists_spanning_coordinates).2.1
    obtain ⟨W, h_loc_281, h_loc_20369⟩ := exists_basis_of_finite_section_span U ((k : ℝ) • (ψ + (1 : ℝ) • U.α))
      ((l.mass (n + 1) X U hU).2.2.1 _)
    have h_linIndep_59 : LinearIndependent ℂ fun i => U.Ω.indicator (W i) := by
      have h : (fun i => U.Ω.indicator (W i)) = W := by
        funext i x
        by_cases hx : x ∈ U.Ω
        · exact Set.indicator_of_mem hx _
        · rw [Set.indicator_of_notMem hx, (h_loc_281 i).2.1 x hx]
      rw [h]
      exact h_loc_20369
    obtain ⟨s, F, hds, h_arg_1169, h_loc_16142⟩ :=
      diamond (n + 1) k _ d X X' U π W hU hπ hk (fun i => (h_loc_281 i).1) h_linIndep_59
    obtain ⟨A, hA, h_le_5096⟩ := exists_exp_bound_of_coordinate_valuation U ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) W h_loc_281
    have h_le_7189 : ∀ x ∈ U.Ω, sq_le_sum_norm_pow_sq W x ≤ A * Real.exp (k * (ψ x + U.α x)) := fun x hx => by
      have h := h_le_5096 x hx
      simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul] using h
    have h_mem_664 : ∀ j, F j ∈ (U.pull π).exists_spanning_families_of_power_bound (φ ∘ π) := fun j =>
      weighted_section_integral_estimate U π W φ ψ A hk hA hψφ h_le_7189 (F j) (h_loc_16142 j)
    have h_loc_15195 : s ≤ dim ((U.pull π).exists_spanning_families_of_power_bound (φ ∘ π)) := by
      have h1 := finrank_span_eq_card h_arg_1169
      rw [Fintype.card_fin] at h1
      rw [← h1]
      exact Submodule.finrank_mono (Submodule.span_mono (range_subset_iff.2 h_mem_664))
    have h_lt_380 : (0 : ℝ) < (k : ℝ) ^ (n + 1) := by positivity
    have h1 : (d : ℝ) * dim (U.derivation_coordinate_valuation ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) ≤ (k : ℝ) ^ (n + 1) * s := by
      exact_mod_cast hds
    have h2 : (s : ℝ) ≤ dim ((U.pull π).exists_spanning_families_of_power_bound (φ ∘ π)) := by exact_mod_cast h_loc_15195
    have h3 : c * (k : ℝ) ^ (n + 1) ≤
        (n + 1).factorial * (dim (U.derivation_coordinate_valuation ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ) := by exact_mod_cast h_cont_126
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have eq_zero_of_rat_mul_integral : (0 : ℝ) ≤ (n + 1).factorial := Nat.cast_nonneg _
    refine le_of_mul_le_mul_right ?_ h_lt_380
    calc (d : ℝ) * c * (k : ℝ) ^ (n + 1) = d * (c * (k : ℝ) ^ (n + 1)) := by ring
      _ ≤ d * ((n + 1).factorial * (dim (U.derivation_coordinate_valuation ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 has_matrix_derivative_at_ratio
      _ = (n + 1).factorial * (d * dim (U.derivation_coordinate_valuation ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) := by ring
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * s) := mul_le_mul_of_nonneg_left h1 eq_zero_of_rat_mul_integral
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * dim ((U.pull π).exists_spanning_families_of_power_bound (φ ∘ π))) := by gcongr
      _ = (n + 1).factorial * dim ((U.pull π).exists_spanning_families_of_power_bound (φ ∘ π)) * (k : ℝ) ^ (n + 1) := by ring
  by_contra hlt
  push Not at hlt
  have hd : (0 : ℝ) < d := by
    rcases (Nat.cast_nonneg (α := ℝ) d).eq_or_lt with h | h
    · rw [← h, zero_mul] at hlt
      exact absurd hlt (not_lt.2 (by positivity))
    · exact h
  have hq : ((n + 1).factorial * (dim ((U.pull π).exists_spanning_families_of_power_bound (φ ∘ π)) : ℝ)) / d < U.compact_chart_density_gluing ψ :=
    (div_lt_iff₀ hd).2 (by linarith)
  obtain ⟨c, hc1, nor_101⟩ := exists_between hq
  have h1 := (div_lt_iff₀ hd).1 hc1
  have h2 := key c nor_101
  linarith

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
