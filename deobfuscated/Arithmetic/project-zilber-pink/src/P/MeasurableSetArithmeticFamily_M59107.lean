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
  unfold polynomial_expression_bound_map_of_monomials; fun_prop
theorem measurable_quotient_parameter : Measurable (elliptic_quotient_parameter : Ari_100 B → B → ℝ) := by
  unfold elliptic_quotient_parameter; fun_prop
namespace HomogeneousEliminationData
variable (P : HomogeneousEliminationData)
theorem measurable_set_arithmetic_family : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := by
  unfold represents_uniformized_map elliptic_quotient_parameter; measurability
theorem measurable_set_prime_functions : MeasurableSet (P.prime_function_set : Set (Ari_100 B)) := by
  unfold prime_function_set elliptic_quotient_parameter
  exact P.measurable_set_arithmetic_family.inter
    (.union (by measurability) (measurableSet_le measurable_const (by fun_prop)))
theorem measurable_set_prime_arithmetic_families : MeasurableSet (P.prime_arithmetic_families : Set (Ari_100 B)) := by
  unfold prime_arithmetic_families elliptic_quotient_parameter; measurability
theorem measurable_set_bounded_product_ring : MeasurableSet (P.BoundedProductRing : Set (Ari_100 B)) := by
  unfold BoundedProductRing prime_arithmetic_families elliptic_quotient_parameter; measurability
theorem measurable_coordinates : Measurable (P.y : Ari_100 B → B → ℝ) := by
  unfold y; fun_prop
theorem measurable_set_arithmetic_family_1 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.arithmetic_families_of_functions G) :=
  P.measurable_set_prime_arithmetic_families.inter (h.preimage (f := fun ω : Ari_100 B => fun β => (ω β).2) (by fun_prop))
theorem measurable_set_prime_transform {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.admissible_function_families G) :=
  P.measurable_set_prime_arithmetic_families.inter (h.preimage P.measurable_coordinates)

private theorem measure_arithmetic_family_inter (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.prime_arithmetic_families ∩ {ω : Ari_100 B | (fun β => g (ω β)) ∈ G}) =
      ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hF := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi _ _ fun _ : B => hg)
  refine Eq.trans ?_ ((hF.measure_preimage (((MeasurableSet.univ_pi fun _ : B =>
    measurableSet_Ico (a := P.A) (b := P.A + P.Δ)).prod h).nullMeasurableSet)).trans ?_)
  · congr 1
    ext ω
    exact ⟨fun h => ⟨fun i _ => h.1 i, h.2⟩, fun h => ⟨fun i => h.1 i trivial, h.2⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp [ENNReal.ofReal_pow hΔ]

theorem volume_arithmetic_family (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.arithmetic_families_of_functions G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.measure_arithmetic_family_inter hΔ (g := fun u => u.2) (measurePreserving_add_prod (volume : Measure ℝ) volume) h
theorem volume_scaled_set (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.admissible_function_families G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.measure_arithmetic_family_inter hΔ (g := fun u => P.A + P.Δ - u.1) (((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_sub_left volume _)).comp (Measure.measurePreserving_swap.comp
    (measurePreserving_prod_add (volume : Measure ℝ) volume))) h

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ)
    (hAN : P.A * P.N = P.ε * κ) (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ)
    (hr : P.r = (IntegrableFunctions_4.vanishing_of_torsion_vanishing j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (Ari_100 B)}
    (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (height_bound_scaled_monomial : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(admissible_polynomial_family_estimate j κ).real S - P.r * volume.real G| ≤
      10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hsub : G ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) (4 * P.N) := fun x hx =>
    Set.mem_univ_pi.2 fun β => hG x hx β
  have hfin : volume S ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans_lt
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne
  have h_loc_306 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    simp only [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _)]
  have := IntegrableFunctions_4.measure_error_le j hκ hS hfin fun ω hω =>
    IntegrableFunctions_4.arithmetic_family_local_bound j hκ hε hε' hA hAN hN (height_bound_scaled_monomial ω hω)
  simpa only [h_loc_306, hr, mul_assoc] using this
end HomogeneousEliminationData

private theorem exists_gaussian_decay_threshold (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have ht : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 4 * n)))).mul_const ((3 : ℝ) ^ b)
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (ht.eventually (eventually_le_nhds (by positivity))))).exists

private theorem exists_radius_div_square_le (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c :=
  ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).eventually
      (eventually_le_nhds hc)))).exists

private theorem constant_family_cardinality_scaling (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntegrableFunctions_4.vanishing_of_torsion_vanishing j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B *
        σ ^ Fintype.card B =
      (IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntegrableFunctions_4.vanishing_of_torsion_vanishing, IntegrableFunctions_4.scale_variance_eq_div_sq _ hσ, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  field_simp
  ring

theorem exists_scaled_affine_parameters (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : HomogeneousEliminationData, P.A = A * σ ∧ P.N = ε / A * σ ∧
      P.R = ρ * σ ∧
      P.ε = ε ∧ P.AffineRelationSystem j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (bounded_real_vectors B P.N) := by
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β => by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := j) (Finset.mem_univ β)) 1⟩
  obtain ⟨A, hA1, h_le_2700, h_loc_4851⟩ := exists_gaussian_decay_threshold (Fintype.card B) hn hε
  have hA : 0 < A := by linarith
  have congruent_one_pow : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card B)) hε.le]
  set ν := ε / A
  have h_loc_5653 : 0 < ν := by positivity
  have h_le_6752 : ν ≤ ε := div_le_self hε.le hA1
  have h_loc_1235 : A * ν = ε := mul_div_cancel₀ ε hA.ne'
  have hd : ∀ κ : ℝ, 0 < κ → ∀ ω, 0 < IntegrableFunctions_4.vanishing_of_torsion_vanishing j κ ω := fun κ hκ ω =>
    Finset.prod_pos fun β _ => IntegrableFunctions_4.kernel_value_pos _ hκ _
  set c := (IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0)) * (ε * ν) ^ Fintype.card B
  have hc0 : 0 < c := mul_pos (hd 1 one_pos _) (by positivity)
  obtain ⟨ρ, hρ, h_le_4946, h_loc_19504⟩ := exists_radius_div_square_le (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (by positivity : 0 < ε ^ 2 * (c * (ε * ν) ^ Fintype.card B))
  have height_cons_one_le_sum : 0 < (ν / Fintype.card B) ^ Fintype.card B := by
    rcases (Fintype.card B).eq_zero_or_pos with h | h
    · simp [h]
    · exact pow_pos (div_pos h_loc_5653 (Nat.cast_pos.2 h)) _
  refine ⟨A, ρ, c * (ν / Fintype.card B) ^ Fintype.card B, max 3 (8 / (ε ^ 2 * ν)), hA,
    mul_pos hc0 height_cons_one_le_sum, fun σ hσ => ?_⟩
  have h_mem_1640 : 3 ≤ σ := le_of_max_le_left hσ
  have h_loc_7241 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 * ν)).1 (le_of_max_le_right hσ)
  have h_le_6533 : 0 < σ := by linarith
  have hκ : (0 : ℝ) < σ ^ 2 := by positivity
  have hn' := hn.ne'
  have hσ' := h_le_6533.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = (IntegrableFunctions_4.vanishing_of_torsion_vanishing j (σ ^ 2) fun _ => (A * σ, 0)) *
      (ε * (ν * σ)) ^ Fintype.card B := ⟨_, rfl⟩
  have hrs : r * σ ^ Fintype.card B = c := by
    rw [hr, ← mul_assoc ε ν σ]; exact constant_family_cardinality_scaling j A (ε * ν) h_le_6533
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (hd _ hκ _) (by positivity)
  obtain ⟨P, h_loc_6093, hPN, h_loc_10157, hPR, hPε, h_le_7967, hPs⟩ : ∃ P : HomogeneousEliminationData, P.A = A * σ ∧ P.N = ν * σ ∧
      P.Δ = ε * (ν * σ) ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.r = r ∧ P.s = A * σ / (2 * n) :=
    ⟨⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have lie_103 : 0 < P.N := by rw [hPN]; positivity
  have h_ne_zero_829 : 0 ≤ P.Δ := by rw [h_loc_10157]; positivity
  have h_mem_1866 : P.Δ ≤ P.N := by rw [h_loc_10157, hPN]; nlinarith [mul_pos h_loc_5653 h_le_6533]
  have h_ne_zero_861 : 0 < P.A := by rw [h_loc_6093]; positivity
  have hAN : P.A * P.N = P.ε * σ ^ 2 := by rw [h_loc_6093, hPN, hPε]; linear_combination σ ^ 2 * h_loc_1235
  have hNN : P.N ^ 2 ≤ P.ε ^ 2 * σ ^ 2 := by rw [hPN, hPε, ← mul_pow]; gcongr
  have h_loc_5812 : P.r = (IntegrableFunctions_4.vanishing_of_torsion_vanishing j (σ ^ 2) fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B := by
    rw [h_le_7967, h_loc_6093, h_loc_10157, hr]
  have height_bound_scaled_monomial : ∀ {G : Set (B → ℝ)}, (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
      (∀ ω ∈ P.arithmetic_families_of_functions G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) ∧
      ∀ ω ∈ P.admissible_function_families G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N := by
    intro G hG
    refine ⟨fun ω hω β => ?_, fun ω hω β => ?_⟩
    all_goals
      have h1 := hω.1 β
      have h2 := hG _ hω.2 β
      simp only [elliptic_quotient_parameter, HomogeneousEliminationData.y] at h1 h2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨P, h_loc_6093, hPN, hPR, hPε, ⟨hPε ▸ hε, hPε ▸ hε', by rw [h_loc_10157, hPε, hPN], ?_, h_ne_zero_861,
    ?_, h_le_7967 ▸ hr0, fun G hG h_loc_1919 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') h_ne_zero_861.le h_ne_zero_829 hAN hNN h_loc_5812 h_loc_1919
      (P.measurable_set_arithmetic_family_1 hG) (P.volume_arithmetic_family h_ne_zero_829 hG) (height_bound_scaled_monomial h_loc_1919).1,
    fun G hG h_loc_1919 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') h_ne_zero_861.le h_ne_zero_829 hAN hNN h_loc_5812 h_loc_1919
      (P.measurable_set_prime_transform hG) (P.volume_scaled_set h_ne_zero_829 hG) (height_bound_scaled_monomial h_loc_1919).2, ?_, by rw [hPs]; positivity,
    ?_, ?_⟩, ?_⟩
  · rw [hPε, h_loc_10157]; linarith [show ε * (ε * (ν * σ)) = σ * (ε ^ 2 * ν) by ring]
  · rw [hPN, hPR, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_4946 h_le_6533.le
  · refine (IntegrableFunctions_4.measure_coordinate_tail_le j hκ (by rw [hPR]; positivity)).trans ?_
    rw [hPR, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hσ'), hPε, h_le_7967, h_loc_10157]
    convert h_loc_19504 using 2
    rw [← hrs]; ring
  · intro β
    rw [hPs, h_loc_6093, h_loc_10157, hPN]
    have hq : 5 * σ ≤ A * σ / (4 * n) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [h_le_2700, h_le_6533]
    have h4 := div_le_div₀ (by positivity)
      (le_add_of_nonneg_right (a := A * σ) (by positivity : 0 ≤ ε * (ν * σ))) (by positivity)
      (hjn β)
    have : ν * σ ≤ σ := by nlinarith only [h_le_6752, congruent_one_pow, h_le_6533]
    linarith [show A * σ / (2 * n) = 2 * (A * σ / (4 * n)) by ring,
      show A * σ / n = 4 * (A * σ / (4 * n)) by ring]
  · rw [hPs, hPN, hPε, h_loc_10157, show -(A * σ / (2 * n)) ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 by
      field_simp; ring]
    have := mul_le_mul_of_nonneg_right h_loc_4851
      (pow_nonneg (by positivity : (0 : ℝ) ≤ ν * σ) (Fintype.card B))
    convert this using 1 <;> ring
  · rw [h_le_7967]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_volume_bounded_vectors lie_103) hr0.le)
    rw [hPN, ← hrs]; ring

end Ari_102.Pri_101.prime_power_bound_condition
