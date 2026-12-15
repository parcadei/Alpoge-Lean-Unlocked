module

public import P.HomogeneousSystemOfIntegralExtension_M89446
import P.VanishingOfTorsionVanishing_M32309

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (admissible_polynomial_family_estimate j κ) := by unfold admissible_polynomial_family_estimate; infer_instance
theorem measurable_fraction_generators (s t : B → ℝ≥0) : Measurable (polynomial_expression_bound_map_of_monomials s t) := by
  unfold polynomial_expression_bound_map_of_monomials
  fun_prop
theorem measurable_quotient_parameter : Measurable (elliptic_quotient_parameter : Ari_100 B → B → ℝ) := by
  unfold elliptic_quotient_parameter
  fun_prop
private theorem measurable_set_forall_arithmetic_family {q : B → Ari_100 B → Prop} (h : ∀ β, MeasurableSet {ω | q β ω}) :
    MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h
private theorem measurable_quotient_parameter_1 (β : B) : Measurable fun ω : Ari_100 B => elliptic_quotient_parameter ω β := (measurable_pi_apply β).comp measurable_quotient_parameter
namespace HomogeneousEliminationData
variable (P : HomogeneousEliminationData)
theorem measurable_set_arithmetic_family : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) :=
  measurable_set_forall_arithmetic_family fun β => (measurableSet_le measurable_const (measurable_quotient_parameter_1 β)).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun ω : Ari_100 B => (ω β).2))
theorem measurable_set_prime_functions : MeasurableSet (P.prime_function_set : Set (Ari_100 B)) := by
  refine P.measurable_set_arithmetic_family.inter (.union ?_ (measurableSet_le measurable_const (by fun_prop)))
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun β => measurableSet_le measurable_const (measurable_quotient_parameter_1 β)
theorem measurable_set_prime_arithmetic_families : MeasurableSet (P.prime_arithmetic_families : Set (Ari_100 B)) :=
  measurable_set_forall_arithmetic_family fun β => (measurableSet_le measurable_const (measurable_quotient_parameter_1 β)).inter
    (measurableSet_lt (measurable_quotient_parameter_1 β) measurable_const)
theorem measurable_set_bounded_product_ring : MeasurableSet (P.BoundedProductRing : Set (Ari_100 B)) :=
  P.measurable_set_prime_arithmetic_families.inter <| measurable_set_forall_arithmetic_family fun β =>
    have h : Measurable fun ω : Ari_100 B => (ω β).2 := by fun_prop
    (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)
theorem measurable_coordinates : Measurable (P.y : Ari_100 B → B → ℝ) := by
  unfold y
  fun_prop
theorem measurable_set_arithmetic_family_1 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.arithmetic_families_of_functions G) :=
  P.measurable_set_prime_arithmetic_families.inter ((by fun_prop : Measurable fun (ω : Ari_100 B) β => (ω β).2) h)
theorem measurable_set_prime_transform {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.admissible_function_families G) :=
  P.measurable_set_prime_arithmetic_families.inter (P.measurable_coordinates h)

private theorem measure_arithmetic_family_inter (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.prime_arithmetic_families ∩ {ω : Ari_100 B | (fun β => g (ω β)) ∈ G}) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hmp := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi (fun _ : B => volume) (fun _ : B => volume) fun _ => hg)
  have height_bound_scaled_monomial : MeasurableSet (Set.univ.pi fun _ : B => Set.Ico P.A (P.A + P.Δ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol := hmp.measure_preimage (height_bound_scaled_monomial.prod h).nullMeasurableSet
  rw [Measure.volume_eq_prod (B → ℝ), Measure.prod_prod, Real.volume_pi_Ico] at hvol
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hΔ] at hvol
  rw [← hvol]
  congr 1
  ext ω
  simp [prime_arithmetic_families, elliptic_quotient_parameter, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

theorem volume_arithmetic_family (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.arithmetic_families_of_functions G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.measure_arithmetic_family_inter hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
theorem volume_scaled_set (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.admissible_function_families G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.measure_arithmetic_family_inter hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntegrableFunctions_4.vanishing_of_torsion_vanishing j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (Ari_100 B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (height_bound_scaled_monomial : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(admissible_polynomial_family_estimate j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have h_ne_140 : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_ne_140
  have h_loc_17422 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntegrableFunctions_4.measure_error_le j hκ hS hfin fun ω hω => IntegrableFunctions_4.arithmetic_family_local_bound j hκ hε hε' hA hAN hN (height_bound_scaled_monomial ω hω)
  rw [h_loc_17422] at h
  simpa only [hr, mul_assoc] using h
end HomogeneousEliminationData

private theorem exists_gaussian_decay_threshold (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists

private theorem exists_radius_div_square_le (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists

private theorem constant_family_cardinality_scaling (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntegrableFunctions_4.vanishing_of_torsion_vanishing j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntegrableFunctions_4.vanishing_of_torsion_vanishing, IntegrableFunctions_4.scale_variance_eq_div_sq _ hσ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring

theorem exists_scaled_affine_parameters (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : HomogeneousEliminationData, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.AffineRelationSystem j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (bounded_real_vectors B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β =>
      add_le_add_left (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ β))) 1⟩
  obtain ⟨A, hA₁, hAn, h_loc_18716⟩ := exists_gaussian_decay_threshold b hn hε
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have h_lt_557 : 0 < ν := by positivity
  have h_le_6752 : ν ≤ ε := div_le_self hε.le hA₁
  have h_loc_1235 : A * ν = ε := by rw [hν]; field_simp
  set c := (IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntegrableFunctions_4.kernel_value_pos _ one_pos _) (by positivity)
  obtain ⟨ρ, hρ, h_le_4946, htail⟩ := exists_radius_div_square_le (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (c := ε ^ 2 * (c * (ε * ν) ^ b)) (by positivity)
  have hv₀ : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨A, ρ, c * (ν / b) ^ b, max 3 (8 / (ε * (ε * ν))), hA, mul_pos hc₀ hv₀, fun σ h_ne_zero_819 => ?_⟩
  have h_le_3774 : 3 ≤ σ := (le_max_left _ _).trans h_ne_zero_819
  have hσ : 0 < σ := by linarith
  have h_loc_15676 : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans h_ne_zero_819)
  let P : HomogeneousEliminationData :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntegrableFunctions_4.vanishing_of_torsion_vanishing j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using constant_family_cardinality_scaling j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos h_lt_557 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have h_mem_1866 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have exists_chain_preimage := @P.flat B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← h_loc_1235]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, epsilon_le_one_div_hundred := hε', discriminant_eq := rfl, cartan_matrix_a_pos_def := mul_pos hA hσ
        exi_138 := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        five_mul_le_radius := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        measurable_box_condition := fun G hG hG' => exists_chain_preimage hG' (P.measurable_set_arithmetic_family_1 hG) (P.volume_arithmetic_family hΔ.le hG) ?_
        measurable_box_condition_1 := fun G hG hG' => exists_chain_preimage hG' (P.measurable_set_prime_transform hG) (P.volume_scaled_set hΔ.le hG) ?_
        tail := ?_
        scalar_nonneg := show 0 ≤ A * σ / (2 * n) by positivity
        field_tower_derivation_property_of_uniformity := fun β => ?_
        small := ?_ }
    · rintro ω ⟨wed_100, hx⟩ β
      have h₁ := wed_100 β
      have h₂ := hG' _ hx β
      simp only [elliptic_quotient_parameter, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨wed_100, hx⟩ β
      have h₁ := wed_100 β
      have h₂ := hG' _ hx β
      simp only [elliptic_quotient_parameter, HomogeneousEliminationData.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntegrableFunctions_4.measure_coordinate_tail_le j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (h_le_6752.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_loc_18716 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (le_volume_bounded_vectors hN) hr₀.le

end Ari_102.Pri_101.prime_power_bound_condition
