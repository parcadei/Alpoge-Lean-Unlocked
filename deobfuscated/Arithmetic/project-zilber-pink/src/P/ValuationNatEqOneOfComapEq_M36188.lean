import P.ExistsIntegralLiftOfInteger_M40516
import P.ExistsQuarticDuplicationMatrix_M02927

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F.AnalyticContinuity_3

open Filter Topology

noncomputable section

def valuation_nat_eq_one_of_comap_eq {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : Fin (N - s) → ℂ :=
  fun i => u ⟨s + i, by have := i.isLt; omega⟩

def generic_point_degree_comparison {N : ℕ} (s : ℕ) (v : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then v ⟨i - s, by have := i.isLt; omega⟩ else 0

theorem coordinate_comparison_identity {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : generic_point_degree_comparison s (valuation_nat_eq_one_of_comap_eq s u) = exists_zero_free_specialization_1 s u := by
  funext i
  simp only [generic_point_degree_comparison, valuation_nat_eq_one_of_comap_eq, exists_zero_free_specialization_1]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]
    congr 1
    apply Fin.ext
    show s + ((i : ℕ) - s) = (i : ℕ)
    omega
  · rw [dif_neg h, if_pos (by omega)]

def coordinate_extension_1 {N : ℕ} (s : ℕ) : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := generic_point_degree_comparison s
  map_add' a b := by
    funext i
    simp only [generic_point_degree_comparison, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    funext i
    simp only [generic_point_degree_comparison, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def restrict_transformed_coordinates {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) → ℂ :=
  fun w => φ (w.1, w.2.1, A.symm (generic_point_degree_comparison s w.2.2))

theorem analytic_at_restrict_transformed_coordinates {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    {φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    AnalyticAt ℂ (restrict_transformed_coordinates s A φ) 0 := by
  let L : ((Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ)) →ₗ[ℂ]
      ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
    LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (A.symm.toLinearMap ∘ₗ coordinate_extension_1 s))
  have h1 : AnalyticAt ℂ (⇑(LinearMap.toContinuousLinearMap L)) 0 :=
    ContinuousLinearMap.analyticAt _ _
  rw [LinearMap.coe_toContinuousLinearMap'] at h1
  have h2 : AnalyticAt ℂ φ (L 0) := by rw [map_zero]; exact hφ
  have h3 : restrict_transformed_coordinates s A φ = φ ∘ ⇑L := by
    funext w
    simp [restrict_transformed_coordinates, L, coordinate_extension_1]
  rw [h3]
  exact h2.comp h1

def kernel_quotient_map {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) :=
  (w.1, w.2.1, valuation_nat_eq_one_of_comap_eq s (A w.2.2))

theorem continuous_kernel_quotient_map {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    Continuous (kernel_quotient_map (r := r) (p := p) s A) := by
  have hA : Continuous (fun t : Fin N → ℂ => A t) := A.toLinearMap.continuous_of_finiteDimensional
  have wed_100 : Continuous (fun u : Fin N → ℂ => valuation_nat_eq_one_of_comap_eq s u) := continuous_pi fun i => continuous_apply _
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk (wed_100.comp (hA.comp continuous_snd.snd)))

theorem kernel_quotient_map_zero {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    kernel_quotient_map (r := r) (p := p) s A 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  simp [kernel_quotient_map, valuation_nat_eq_one_of_comap_eq]

def projective_residue_value {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : ℂ :=
  ∏ i, w.2.2 (J i) ^ β i

theorem analytic_at_projective_residue {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ) :
    AnalyticAt ℂ (projective_residue_value (r := r) (p := p) J β) 0 := by
  unfold projective_residue_value
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  have h : AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 (J i)) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (J i)).comp
      ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0
  exact h.pow _

theorem norm_triple_lt {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] (a : E) (b : F) (c : G) (r : ℝ) (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (hc : ‖c‖ < r) : ‖(a, b, c)‖ < r := by
  have h1 : ‖(b, c)‖ < r := by rw [Prod.norm_def]; exact max_lt hb hc
  rw [Prod.norm_def]; exact max_lt ha h1

def PolarizedPeriodData (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (D + 1)

theorem card_bounded_multiindices_1 (k D : ℕ) : (PolarizedPeriodData k D).card = (D + 1) ^ k := by
  simp [PolarizedPeriodData, Fintype.card_piFinset]

theorem mem_multiindex_box_iff {k D : ℕ} {β : Fin k → ℕ} : β ∈ PolarizedPeriodData k D ↔ ∀ i, β i ≤ D := by
  simp [PolarizedPeriodData, Fintype.mem_piFinset]

def weighted_auxiliary_polynomial (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) : MvPolynomial (Fin k) ℂ :=
  ∑ β ∈ PolarizedPeriodData k D, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
    ((ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i))

theorem cyclotomic_coordinate_series_identity (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) :
    MvPolynomial.eval y (weighted_auxiliary_polynomial k D T ω) =
      ∑ β ∈ PolarizedPeriodData k D, (ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i) * ∏ i, y i ^ β i := by
  simp only [weighted_auxiliary_polynomial, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

theorem weighted_auxiliary_polynomial_ne_zero (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (hT : T ≠ 0)
    (h : ∃ β ∈ PolarizedPeriodData k D, ω β ≠ 0) : weighted_auxiliary_polynomial k D T ω ≠ 0 := by
  classical
  obtain ⟨h_ne_zero_720, h_ne_zero_1056, eva_108⟩ := h
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.equivFunOnFinite.symm h_ne_zero_720)) h0
  rw [MvPolynomial.coeff_zero, weighted_auxiliary_polynomial, MvPolynomial.coeff_sum, Finset.sum_eq_single h_ne_zero_720] at hc
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
    have : (ω h_ne_zero_720 : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, h_ne_zero_720 i) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast eva_108) (pow_ne_zero _ (by exact_mod_cast hT))
    exact this hc
  · intro β _ hβ
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he
    exact hβ (Finsupp.equivFunOnFinite.symm.injective he)
  · intro h; exact absurd h_ne_zero_1056 h

theorem weighted_auxiliary_polynomial_degree_le (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) :
    (weighted_auxiliary_polynomial k D T ω).totalDegree ≤ k * D := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hb := mem_multiindex_box_iff.1 hβ
  calc ∑ i, id ((Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by simp
    _ ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => hb i
    _ = k * D := by simp

theorem eval_weighted_auxiliary_polynomial (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) (z : Fin k → ℤ)
    (hz : ∀ i, ((T : ℝ) : ℂ) * y i = z i) :
    MvPolynomial.eval y (weighted_auxiliary_polynomial k D T ω) = ((∑ β ∈ PolarizedPeriodData k D, ω β * ∏ i, z i ^ β i : ℤ) : ℂ) := by
  rw [cyclotomic_coordinate_series_identity]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hz i]

theorem int_eq_zero_of_norm_lt_one (z : ℤ) (h : ‖(z : ℂ)‖ < 1) : z = 0 := by
  rw [Complex.norm_intCast] at h
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

theorem exists_degree_dominating_constraints (k n b : ℕ) (η : ℝ) (hη : 0 < η) (hk : 1 ≤ k) (hb : b ≤ k - 1) :
    ∃ D : ℕ, 8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b ≤ (D + 1) ^ k := by
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (2 * k + 3) / η + 1 := ⟨_, rfl⟩
  have hq : 0 ≤ (2 * (k : ℝ) + 3) / η := by positivity
  have h_le_3207 : 1 ≤ c0 := by rw [hc0]; linarith
  refine ⟨⌈8 * n * c0 ^ (k - 1)⌉₊, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈8 * n * c0 ^ (k - 1)⌉₊ := ⟨_, rfl⟩
  rw [← hD]
  have hD1 : (8 * n * c0 ^ (k - 1) : ℝ) ≤ D := by rw [hD]; exact Nat.le_ceil _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ≤ c0 * (D + 1) := by
    have h1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (2 * k * D + 3) / η by positivity)
    have h2 : (2 * k * D + 3 : ℝ) / η ≤ (2 * k + 3) / η * (D + 1) := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    have h3 : c0 * (D + 1) = (2 * k + 3) / η * (D + 1) + (D + 1) := by rw [hc0]; ring
    linarith
  have hbase : (1:ℝ) ≤ c0 * (D + 1) := by nlinarith
  have key : ((8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b : ℕ) : ℝ) ≤ (((D + 1) ^ k : ℕ) : ℝ) := by
    push_cast
    have form_nonneg_of_mem : (0 : ℝ) ≤ 8 * n := by positivity
    calc 8 * (n:ℝ) * (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ^ b ≤ 8 * n * (c0 * (D + 1)) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' b) form_nonneg_of_mem
      _ ≤ 8 * n * (c0 * (D + 1)) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hb) form_nonneg_of_mem
      _ = 8 * n * c0 ^ (k - 1) * ((D:ℝ) + 1) ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ ((D:ℝ) + 1) * ((D:ℝ) + 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((D:ℝ) + 1) ^ k := by
          rw [← pow_succ']
          congr 1
          omega
  exact_mod_cast key

theorem analytic_growth_estimate_1 {ι Γ K : Type} [Fintype Γ] [Fintype K] (B : Finset ι) (ω : ι → ℤ) (τ : ι → ℝ)
    (complex_function_growth_condition X complex_matrix_function_condition e ε0 : ℝ) (orbit_approximation : Γ → ℂ) (complex_coordinate_components : K → ℂ) (ch : ι → Γ → K → ℂ) (φv : ι → Γ → ℂ)
    (differential_condition : 0 < complex_function_growth_condition) (hX : 0 ≤ X) (h_loc_15807 : 0 ≤ complex_matrix_function_condition) (he : 0 ≤ e)
    (h_le_4907 : ∀ β ∈ B, 0 ≤ τ β) (hτ : ∀ β ∈ B, τ β ≤ complex_function_growth_condition) (hω : ∀ β ∈ B, |(ω β : ℝ)| ≤ X)
    (hM : ∀ γ, ‖orbit_approximation γ‖ ≤ complex_matrix_function_condition) (h_loc_17970 : ∀ α, ‖complex_coordinate_components α‖ ≤ 1)
    (hφ : ∀ β ∈ B, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * complex_coordinate_components α‖ ≤ e)
    (hL : ∀ γ α, ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / complex_function_growth_condition : ℝ) : ℂ) * ch β γ α)‖ ≤ ε0) :
    ‖∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * orbit_approximation γ‖ ≤
      complex_function_growth_condition * (Fintype.card Γ * Fintype.card K * (complex_matrix_function_condition * ε0)) +
        B.card * (X * complex_function_growth_condition * (Fintype.card Γ * (e * complex_matrix_function_condition))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = ∑ γ, ∑ α, orbit_approximation γ * complex_coordinate_components α *
      ((complex_function_growth_condition : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / complex_function_growth_condition : ℝ) : ℂ) * ch β γ α)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) *
      ∑ γ, (φv β γ - ∑ α, ch β γ α * complex_coordinate_components α) * orbit_approximation γ := ⟨_, rfl⟩
  have h_loc_3370 : (complex_function_growth_condition : ℂ) ≠ 0 := by exact_mod_cast differential_condition.ne'
  have hQ' : Q = ∑ β ∈ B, ∑ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * complex_coordinate_components α * orbit_approximation γ) := by
    rw [hQ]
    calc _ = ∑ γ, ∑ α, ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * complex_coordinate_components α * orbit_approximation γ) := by
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          push_cast
          field_simp
      _ = ∑ γ, ∑ β ∈ B, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * complex_coordinate_components α * orbit_approximation γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsplit : ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * orbit_approximation γ = Q + R := by
    rw [hQ', hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : ∀ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * complex_coordinate_components α * orbit_approximation γ) =
        (ω β : ℂ) * (τ β : ℂ) * ((∑ α, ch β γ α * complex_coordinate_components α) * orbit_approximation γ) := by
      intro γ
      rw [Finset.sum_mul, Finset.mul_sum]
    simp only [h1]
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hQb : ‖Q‖ ≤ complex_function_growth_condition * (Fintype.card Γ * Fintype.card K * (complex_matrix_function_condition * ε0)) := by
    rw [hQ]
    calc ‖∑ γ, ∑ α, orbit_approximation γ * complex_coordinate_components α *
          ((complex_function_growth_condition : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / complex_function_growth_condition : ℝ) : ℂ) * ch β γ α))‖
        ≤ ∑ h_arg_7046 : Γ, ∑ _α : K, complex_matrix_function_condition * (complex_function_growth_condition * ε0) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos differential_condition]
          have h1 : ‖orbit_approximation γ‖ * ‖complex_coordinate_components α‖ ≤ complex_matrix_function_condition := by
            calc ‖orbit_approximation γ‖ * ‖complex_coordinate_components α‖ ≤ complex_matrix_function_condition * 1 := mul_le_mul (hM γ) (h_loc_17970 α) (norm_nonneg _) h_loc_15807
              _ = complex_matrix_function_condition := mul_one _
          have h2 : complex_function_growth_condition * ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / complex_function_growth_condition : ℝ) : ℂ) * ch β γ α)‖ ≤ complex_function_growth_condition * ε0 :=
            mul_le_mul_of_nonneg_left (hL γ α) differential_condition.le
          exact mul_le_mul h1 h2 (by positivity) h_loc_15807
      _ = complex_function_growth_condition * (Fintype.card Γ * Fintype.card K * (complex_matrix_function_condition * ε0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hRb : ‖R‖ ≤ B.card * (X * complex_function_growth_condition * (Fintype.card Γ * (e * complex_matrix_function_condition))) := by
    rw [hR]
    have h_loc_5629 : ∀ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
        ∑ γ, (φv β γ - ∑ α, ch β γ α * complex_coordinate_components α) * orbit_approximation γ‖ ≤ X * complex_function_growth_condition * (Fintype.card Γ * (e * complex_matrix_function_condition)) := by
      intro β hβ
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (h_le_4907 β hβ)]
      have hs : ‖∑ γ, (φv β γ - ∑ α, ch β γ α * complex_coordinate_components α) * orbit_approximation γ‖ ≤ Fintype.card Γ * (e * complex_matrix_function_condition) := by
        calc _ ≤ ∑ h_arg_7046 : Γ, e * complex_matrix_function_condition := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
              rw [norm_mul]
              exact mul_le_mul (hφ β hβ γ) (hM γ) (norm_nonneg _) he
          _ = Fintype.card Γ * (e * complex_matrix_function_condition) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : |(ω β : ℝ)| * τ β ≤ X * complex_function_growth_condition := mul_le_mul (hω β hβ) (hτ β hβ) (h_le_4907 β hβ) hX
      exact mul_le_mul h1 hs (norm_nonneg _) (mul_nonneg hX differential_condition.le)
    calc _ ≤ ∑ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
          ∑ γ, (φv β γ - ∑ α, ch β γ α * complex_coordinate_components α) * orbit_approximation γ‖ := norm_sum_le _ _
      _ ≤ ∑ _β ∈ B, X * complex_function_growth_condition * (Fintype.card Γ * (e * complex_matrix_function_condition)) := Finset.sum_le_sum h_loc_5629
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hQb hRb)

theorem nondegenerate_matrix_of_analytic_condition (hF : analytic_decomposition_mod_polynomials) : nondegenerate_matrix_conditions := by
  intro h_loc_16074 N ℓ s k T hT S π A P h_exists_155 h_loc_8193 hk hsk J h_arg_12368 hInt
  obtain ⟨-, -, h_arg_4108, -⟩ := h_loc_16074
  obtain ⟨η, hη, h_arg_3574⟩ := h_exists_155
  obtain ⟨hsN, h_loc_5708, h_loc_547⟩ := h_loc_8193
  have h_loc_16952 : linear_coordinate_polynomial_condition A P := ⟨hsN, fun j => ⟨(h_loc_547 j).1, (h_loc_547 j).2.1, (h_loc_547 j).2.2.1⟩⟩
  obtain ⟨n, M, hM, hlo_136⟩ := hF π.r π.p N s A P h_loc_16952
  have hb : N - s ≤ k - 1 := by omega
  obtain ⟨D, hD⟩ := exists_degree_dominating_constraints k n (N - s) η hη hk hb
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = ⌈(2 * k * D + 3 : ℝ) / η⌉₊ := ⟨_, rfl⟩
  rw [← hn'] at hD
  have h_lt_362 : 0 < n' := by rw [hn']; exact Nat.ceil_pos.2 (by positivity)
  have h_loc_12604 : (2 * k * D + 3 : ℝ) ≤ η * n' := by
    have := Nat.le_ceil ((2 * k * D + 3 : ℝ) / η)
    rw [← hn', div_le_iff₀ hη] at this
    linarith
  refine ⟨k * D, ?_⟩
  choose φ H hφ hH h_loc_5482 using fun β : Fin k → ℕ =>
    hlo_136 (projective_residue_value (r := π.r) (p := π.p) J β) (analytic_at_projective_residue J β)
  choose C c h_loc_24499 hCe using fun (β : Fin k → ℕ) (γ : Fin n) =>
    h_arg_4108 (Fin π.r) (Fin π.p) (Fin (N - s)) (restrict_transformed_coordinates s A (φ β γ)) (analytic_at_restrict_transformed_coordinates s A (hφ β γ).1) n'
  have e1 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ γ, ‖M γ w‖ ≤ ‖M γ 0‖ + 1 := by
    rw [Filter.eventually_all]
    intro γ
    exact ((hM γ).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun w hw => hw.le
  have e2 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ PolarizedPeriodData k D,
      projective_residue_value J β w = ∑ γ, φ β γ w * M γ w + ∑ j, H β j w * P j w :=
    (Filter.eventually_all_finset _).2 fun β _ => h_loc_5482 β
  have spe_100 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ PolarizedPeriodData k D, ∀ γ,
      φ β γ w = restrict_transformed_coordinates s A (φ β γ) (kernel_quotient_map s A w) := by
    refine (Filter.eventually_all_finset _).2 fun β _ => Filter.eventually_all.2 fun γ => ?_
    refine (hφ β γ).2.mono fun w hw => ?_
    rw [hw]
    simp only [restrict_transformed_coordinates, kernel_quotient_map, coordinate_comparison_identity]
  have finite_prime_condition_of_max_valuation_diff := (Filter.eventually_all_finset (PolarizedPeriodData k D)).2 fun β _ =>
    Filter.eventually_all.2 fun γ =>
      ((continuous_kernel_quotient_map (r := π.r) (p := π.p) s A).tendsto' 0 0 (kernel_quotient_map_zero s A)).eventually (hCe β γ)
  obtain ⟨ε, hε, h_le_2735⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (spe_100.and finite_prime_condition_of_max_valuation_diff)))
  obtain ⟨h_arg_6589, h_arg_3050⟩ : ∃ h_arg_6589 : ℝ, h_arg_6589 = ∑ β ∈ PolarizedPeriodData k D, ∑ γ, |C β γ| := ⟨_, rfl⟩
  have h_le_3902 : 0 ≤ h_arg_6589 := by rw [h_arg_3050]; positivity
  have h_le_5179 : ∀ β ∈ PolarizedPeriodData k D, ∀ γ, |C β γ| ≤ h_arg_6589 := by
    intro β hβ γ
    rw [h_arg_3050]
    calc |C β γ| ≤ ∑ γ', |C β γ'| :=
          Finset.single_le_sum (f := fun γ' => |C β γ'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ γ)
      _ ≤ ∑ β' ∈ PolarizedPeriodData k D, ∑ γ', |C β' γ'| :=
          Finset.single_le_sum (f := fun β' => ∑ γ', |C β' γ'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hβ
  obtain ⟨h_arg_8713, h_arg_7077⟩ : ∃ h_arg_8713 : ℝ, h_arg_8713 = ∑ γ, (‖M γ 0‖ + 1) := ⟨_, rfl⟩
  have h_le_8831 : 0 ≤ h_arg_8713 := by rw [h_arg_7077]; positivity
  have h_le_8107 : ∀ γ, ‖M γ 0‖ + 1 ≤ h_arg_8713 := fun γ => by
    rw [h_arg_7077]
    exact Finset.single_le_sum (f := fun γ' => ‖M γ' 0‖ + 1) (fun _ _ => by positivity)
      (Finset.mem_univ γ)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖LinearMap.toContinuousLinearMap A.toLinearMap‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have h_loc_14065 : ∀ t : Fin N → ℂ, ‖A t‖ ≤ a * ‖t‖ := fun t => by
    rw [ha]
    have := (LinearMap.toContinuousLinearMap A.toLinearMap).le_opNorm t
    simpa using this
  obtain ⟨add_le_of_power_bounds, h_le_1937⟩ : ∃ add_le_of_power_bounds : ℕ, add_le_of_power_bounds = (D + 1) ^ k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = n * n' ^ (N - s) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 4 * Q * h_arg_8713 + 2 * add_le_of_power_bounds * h_arg_6589 + 7 := ⟨_, rfl⟩
  have h_le_4032 : 0 ≤ c1 := by rw [hc1]; positivity
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = add_le_of_power_bounds * (c1 * (n * (h_arg_8713 * (h_arg_6589 * (a ^ n' + 1))))) := ⟨_, rfl⟩
  have h_le_5150 : 0 ≤ K0 := by rw [hK0]; positivity
  have h_loc_7910 : ∀ c' : ℝ, 0 < c' → Tendsto (fun m => T m ^ (-c')) IrreducibleChartCriterion (𝓝 0) :=
    fun c' hc' => (tendsto_rpow_neg_atTop hc').comp hT
  have h_loc_10874 : 0 < η * n' := mul_pos hη (by exact_mod_cast h_lt_362)
  have height_aeval_le : ∀ᶠ m in IrreducibleChartCriterion, max 1 (2 * K0 + 1) ≤ T m := hT.eventually_ge_atTop _
  have exists_partial_specialization_lift : ∀ᶠ m in IrreducibleChartCriterion, ‖π.lam m‖ < ε := by
    have := π.tendsto_lambda_at_top.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
    exact this.mono fun m hm => by simpa [Metric.mem_ball, dist_zero_right] using hm
  have power_series_evaluation : ∀ᶠ m in IrreducibleChartCriterion, T m ^ (-η) < min ε (1 / (a + 1)) :=
    (tendsto_order.1 (h_loc_7910 η hη)).2 _ (lt_min hε (by positivity))
  have h_lt_143 : ∀ᶠ m in IrreducibleChartCriterion, T m ^ (-(η * n')) < ε := (tendsto_order.1 (h_loc_7910 _ h_loc_10874)).2 ε hε
  have h_le_1219 : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ‖x.1‖ ≤ T m ^ (-η) := h_arg_3574
  have h_le_4277 : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ‖π.exists_fixed_tripotent_of_idempotent m x.2‖ ≤ T m ^ (-(η * n')) := h_loc_5708 (η * n')
  have h_mem_1185 : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, coordinate_threshold_condition T J m x := hInt
  have h_mem_1298 : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∀ j, P j (π.arg m x) = 0 := by
    have := Filter.eventually_all.2 fun j => (h_loc_547 j).2.2.2
    exact this.mono fun m hm x hx j => (hm j x hx).1
  filter_upwards [height_aeval_le, exists_partial_specialization_lift, power_series_evaluation, h_lt_143, h_le_1219, h_le_4277, h_mem_1185, h_mem_1298] with m h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582
  have pol_110 : 1 ≤ T m := le_trans (le_max_left _ _) h1
  have hTK : 2 * K0 + 1 ≤ T m := le_trans (le_max_right _ _) h1
  have adj_101 : 0 < T m := by linarith
  obtain ⟨complex_function_growth_condition, differential_condition⟩ : ∃ complex_function_growth_condition : ℝ, complex_function_growth_condition = T m ^ (k * D) := ⟨_, rfl⟩
  have h_le_1376 : 1 ≤ complex_function_growth_condition := by rw [differential_condition]; exact one_le_pow₀ pol_110
  have hτ : ∀ β ∈ PolarizedPeriodData k D, T m ^ (∑ i, β i) ≤ complex_function_growth_condition := by
    intro β hβ
    rw [differential_condition]
    apply pow_le_pow_right₀ pol_110
    calc ∑ i, β i ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => mem_multiindex_box_iff.1 hβ i
      _ = k * D := by simp
  have hw0 : dist ((π.lam m, 0, 0) : π.W N) 0 < ε := by
    rw [dist_zero_right]
    exact norm_triple_lt _ _ _ _ h2 (by simpa using hε) (by simpa using hε)
  have hcb : ∀ β ∈ PolarizedPeriodData k D, ∀ γ α, ‖c β γ α (π.lam m)‖ ≤ h_arg_6589 := fun β hβ γ α =>
    (((h_le_2735 hw0).2.2.2 β hβ γ).1 α).trans ((le_abs_self _).trans (h_le_5179 β hβ γ))
  obtain ⟨ch, hch⟩ : ∃ ch : (Fin k → ℕ) → Fin n → (Fin (N - s) → Fin n') → ℂ,
      ch = fun β γ α => if ∑ i, (α i : ℕ) < n' then c β γ α (π.lam m) else 0 := ⟨_, rfl⟩
  obtain ⟨τ, h_diff_5⟩ : ∃ τ : (Fin k → ℕ) → ℝ, τ = fun β => T m ^ (∑ i, β i) := ⟨_, rfl⟩
  obtain ⟨cf, h_arg_2379⟩ : ∃ cf : Fin n × (Fin (N - s) → Fin n') → (Fin k → ℕ) → ℂ,
      cf = fun q β => (((τ β / complex_function_growth_condition : ℝ)) : ℂ) * ch β q.1 q.2 := ⟨_, rfl⟩
  have h_le_3899 : ∀ β ∈ PolarizedPeriodData k D, ∀ γ α, ‖ch β γ α‖ ≤ h_arg_6589 := by
    intro β hβ γ α
    rw [hch]
    beta_reduce
    split_ifs
    · exact hcb β hβ γ α
    · simpa using h_le_3902
  have h_le_4732 : ∀ β ∈ PolarizedPeriodData k D, 0 ≤ τ β := fun β _ => by rw [h_diff_5]; exact pow_nonneg adj_101.le _
  have hτ' : ∀ β ∈ PolarizedPeriodData k D, τ β ≤ complex_function_growth_condition := fun β hβ => by rw [h_diff_5]; exact hτ β hβ
  have hcf : ∀ q, ∀ β ∈ PolarizedPeriodData k D, ‖cf q β‖ ≤ h_arg_6589 := by
    intro q β hβ
    rw [h_arg_2379]
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hei_103 : |τ β / complex_function_growth_condition| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (h_le_4732 β hβ) (by linarith))]
      exact (div_le_one (by linarith)).2 (hτ' β hβ)
    exact (mul_le_mul hei_103 (h_le_3899 β hβ q.1 q.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_le_5030 : 0 ≤ 4 * complex_function_growth_condition * Q * h_arg_8713 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg Q)) h_le_8831
  have h_le_4282 : 0 ≤ 2 * (add_le_of_power_bounds : ℝ) * h_arg_6589 := mul_nonneg (by positivity) h_le_3902
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈4 * complex_function_growth_condition * Q * h_arg_8713 + 2 * add_le_of_power_bounds * h_arg_6589 + 6⌉₊ := ⟨_, rfl⟩
  have h_loc_866 : 4 * complex_function_growth_condition * Q * h_arg_8713 + 2 * add_le_of_power_bounds * h_arg_6589 + 6 ≤ X := by rw [hX]; exact Nat.le_ceil _
  have h_loc_801 : (X : ℝ) < 4 * complex_function_growth_condition * Q * h_arg_8713 + 2 * add_le_of_power_bounds * h_arg_6589 + 6 + 1 := by
    rw [hX]; exact Nat.ceil_lt_add_one (by linarith)
  have h_loc_24704 : (6 : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have h_loc_15242 : Fintype.card (Fin n × (Fin (N - s) → Fin n')) = Q := by
    rw [hQ]; simp [Fintype.card_prod]
  have hBc : (PolarizedPeriodData k D).card = add_le_of_power_bounds := by rw [h_le_1937]; exact card_bounded_multiindices_1 k D
  have hcard := EllipticFunctionArithmetic.H.PolynomialDerivative.ceil_power_growth_bound X (PolarizedPeriodData k D).card
    (2 * Fintype.card (Fin n × (Fin (N - s) → Fin n'))) h_arg_6589 h_le_3902 hX1
    (by rw [hBc]; linarith)
    (by
      rw [hBc, h_loc_15242, h_le_1937, hQ]
      calc 4 * (2 * (n * n' ^ (N - s))) = 8 * n * n' ^ (N - s) := by ring
        _ ≤ _ := hD)
    (by rw [hBc, h_le_1937]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
  obtain ⟨ω, h_loc_21183, h_loc_14743, h_loc_1216⟩ := EllipticFunctionArithmetic.H.PolynomialDerivative.exists_small_relation_of_card_bound (PolarizedPeriodData k D) cf h_arg_6589 hcf X hX1 hcard
  refine ⟨weighted_auxiliary_polynomial k D (T m) ω, weighted_auxiliary_polynomial_ne_zero k D (T m) ω adj_101.ne' h_loc_21183, weighted_auxiliary_polynomial_degree_le k D (T m) ω, ?_⟩
  intro x hx
  choose z hz using h7 x hx
  have hint := eval_weighted_auxiliary_polynomial k D (T m) ω (fun i => x.1 (J i)) z hz
  have h_le_7083 : dist (π.arg m x) 0 < ε := by
    rw [dist_zero_right]
    exact norm_triple_lt _ _ _ _ h2 ((abv_100 x hx).trans_lt h4)
      ((h5 x hx).trans_lt (h3.trans_le (min_le_left _ _)))
  obtain ⟨hMb, commuting_matrix_polynomial_relation, factorial_smul_divided_power, h_loc_18247⟩ := h_le_2735 h_le_7083
  have wed_100 : ‖valuation_nat_eq_one_of_comap_eq s (A x.1)‖ ≤ a * T m ^ (-η) := by
    have h_loc_21736 : ‖valuation_nat_eq_one_of_comap_eq s (A x.1)‖ ≤ ‖A x.1‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (A x.1) _
    exact h_loc_21736.trans ((h_loc_14065 x.1).trans (mul_le_mul_of_nonneg_left (h5 x hx) ha0))
  have hv1 : ‖valuation_nat_eq_one_of_comap_eq s (A x.1)‖ ≤ 1 := by
    have h_loc_24669 : T m ^ (-η) < 1 / (a + 1) := h3.trans_le (min_le_right _ _)
    have hpos : 0 ≤ T m ^ (-η) := Real.rpow_nonneg adj_101.le _
    rw [lt_div_iff₀ (by linarith)] at h_loc_24669
    have h_loc_102 : T m ^ (-η) * (a + 1) = a * T m ^ (-η) + T m ^ (-η) := by ring
    have : a * T m ^ (-η) ≤ 1 := by linarith
    exact wed_100.trans this
  have com_102 : MvPolynomial.eval (fun i => x.1 (J i)) (weighted_auxiliary_polynomial k D (T m) ω) =
      ∑ β ∈ PolarizedPeriodData k D, (ω β : ℂ) * ((T m ^ (∑ i, β i) : ℝ) : ℂ) *
        ∑ γ, φ β γ (π.arg m x) * M γ (π.arg m x) := by
    rw [cyclotomic_coordinate_series_identity]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hs := commuting_matrix_polynomial_relation β hβ
    have h_loc_8439 : ∑ j, H β j (π.arg m x) * P j (π.arg m x) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h_loc_9582 x hx j, mul_zero]
    rw [h_loc_8439, add_zero] at hs
    rw [← hs]
    simp only [projective_residue_value, HomogeneousEliminationData.arg]
    push_cast
    ring
  obtain ⟨complex_coordinate_components, h_arg_1430⟩ : ∃ complex_coordinate_components : (Fin (N - s) → Fin n') → ℂ,
      complex_coordinate_components = fun α => ∏ i, valuation_nat_eq_one_of_comap_eq s (A x.1) i ^ (α i : ℕ) := ⟨_, rfl⟩
  obtain ⟨orbit_approximation, h_arg_2420⟩ : ∃ orbit_approximation : Fin n → ℂ, orbit_approximation = fun γ => M γ (π.arg m x) := ⟨_, rfl⟩
  obtain ⟨φv, h_arg_3137⟩ : ∃ φv : (Fin k → ℕ) → Fin n → ℂ, φv = fun β γ => φ β γ (π.arg m x) :=
    ⟨_, rfl⟩
  have h_loc_17970 : ∀ α, ‖complex_coordinate_components α‖ ≤ 1 := by
    intro α
    rw [h_arg_1430]
    beta_reduce
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hv1)
  have h_loc_24619 : ∀ γ, ‖orbit_approximation γ‖ ≤ h_arg_8713 := fun γ => by
    rw [h_arg_2420]; exact (hMb γ).trans (h_le_8107 γ)
  have he0 : 0 ≤ h_arg_6589 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
    mul_nonneg h_le_3902 (add_nonneg (pow_nonneg (mul_nonneg ha0 (Real.rpow_nonneg adj_101.le _)) _)
      (Real.rpow_nonneg adj_101.le _))
  have h_loc_7993 : ∀ β ∈ PolarizedPeriodData k D, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * complex_coordinate_components α‖ ≤
      h_arg_6589 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) := by
    intro β hβ γ
    have hT' := (h_loc_18247 β hβ γ).2
    beta_reduce at hT'
    rw [← factorial_smul_divided_power β hβ γ] at hT'
    have hsum : ∑ α, ch β γ α * complex_coordinate_components α = ∑ α : Fin (N - s) → Fin n',
        (if ∑ i, (α i : ℕ) < n' then c β γ α (kernel_quotient_map s A (π.arg m x)).1 *
          ∏ i, (kernel_quotient_map s A (π.arg m x)).2.2 i ^ (α i : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hch, h_arg_1430]
      beta_reduce
      split_ifs <;> simp [kernel_quotient_map, HomogeneousEliminationData.arg]
    rw [hsum, h_arg_3137]
    beta_reduce
    refine hT'.trans ?_
    have h_loc_6260 : ‖(kernel_quotient_map s A (π.arg m x)).2.1‖ ≤ T m ^ (-(η * n')) := abv_100 x hx
    have h_loc_23247 : ‖(kernel_quotient_map s A (π.arg m x)).2.2‖ ^ n' ≤ (a * T m ^ (-η)) ^ n' :=
      pow_le_pow_left₀ (norm_nonneg _) wed_100 n'
    have hpos : 0 ≤ ‖(kernel_quotient_map s A (π.arg m x)).2.2‖ ^ n' + ‖(kernel_quotient_map s A (π.arg m x)).2.1‖ := by
      positivity
    calc C β γ * (‖(kernel_quotient_map s A (π.arg m x)).2.2‖ ^ n' + ‖(kernel_quotient_map s A (π.arg m x)).2.1‖)
        ≤ h_arg_6589 * (‖(kernel_quotient_map s A (π.arg m x)).2.2‖ ^ n' + ‖(kernel_quotient_map s A (π.arg m x)).2.1‖) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h_le_5179 β hβ γ)) hpos
      _ ≤ h_arg_6589 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
          mul_le_mul_of_nonneg_left (add_le_add h_loc_23247 h_loc_6260) h_le_3902
  have h_mem_1307 : ∀ β ∈ PolarizedPeriodData k D, |(ω β : ℝ)| ≤ (X : ℝ) := fun β _ => by exact_mod_cast h_loc_14743 β
  have hL : ∀ γ α, ‖∑ β ∈ PolarizedPeriodData k D, (ω β : ℂ) * (((τ β / complex_function_growth_condition : ℝ) : ℂ) * ch β γ α)‖ ≤ 2 / X := by
    intro γ α
    have h := h_loc_1216 (γ, α)
    rw [h_arg_2379] at h
    exact h
  have h_loc_9143 := analytic_growth_estimate_1 (PolarizedPeriodData k D) ω τ complex_function_growth_condition X h_arg_8713
    (h_arg_6589 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n')))) (2 / X) orbit_approximation complex_coordinate_components ch φv
    (by linarith) (Nat.cast_nonneg _) h_le_8831 he0 h_le_4732 hτ' h_mem_1307 h_loc_24619 h_loc_17970 h_loc_7993 hL
  have h_loc_15598 : MvPolynomial.eval (fun i => x.1 (J i)) (weighted_auxiliary_polynomial k D (T m) ω) =
      ∑ β ∈ PolarizedPeriodData k D, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * orbit_approximation γ := by
    rw [com_102, h_diff_5, h_arg_3137, h_arg_2420]
  rw [← h_loc_15598] at h_loc_9143
  have h_le_8713 : Fintype.card (Fin (N - s) → Fin n') = n' ^ (N - s) := by simp
  rw [Fintype.card_fin, h_le_8713, hBc] at h_loc_9143
  have h_lt_565 : (0 : ℝ) < X := by linarith
  have h_loc_16921 : (Q : ℝ) = n * n' ^ (N - s) := by rw [hQ]; push_cast; ring
  have hilbert_function_bounds : complex_function_growth_condition * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (h_arg_8713 * (2 / X))) ≤ 1 / 2 := by
    rw [show complex_function_growth_condition * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (h_arg_8713 * (2 / X))) = 2 * (complex_function_growth_condition * Q * h_arg_8713) / X by
      rw [h_loc_16921]; field_simp]
    rw [div_le_iff₀ h_lt_565]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T m ^ (-(η * n')) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg adj_101.le _
  have h_loc_13551 : (a * T m ^ (-η)) ^ n' = a ^ n' * u := by
    rw [mul_pow, hu, ← Real.rpow_natCast (T m ^ (-η)), ← Real.rpow_mul adj_101.le]
    congr 2
    ring
  have h_loc_1774 : u * T m ^ (2 * (k * D) + 3) ≤ 1 := by
    have hle : u ≤ T m ^ (-((2 * (k * D) + 3 : ℕ) : ℝ)) := by
      rw [hu]
      apply Real.rpow_le_rpow_of_exponent_le pol_110
      push_cast
      linarith
    rw [Real.rpow_neg adj_101.le, Real.rpow_natCast] at hle
    have hp : 0 < T m ^ (2 * (k * D) + 3) := pow_pos adj_101 _
    calc u * T m ^ (2 * (k * D) + 3) ≤ (T m ^ (2 * (k * D) + 3))⁻¹ * T m ^ (2 * (k * D) + 3) :=
          mul_le_mul_of_nonneg_right hle hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have h_loc_8274 : (X : ℝ) ≤ c1 * complex_function_growth_condition := by
    have h7 : 2 * (add_le_of_power_bounds : ℝ) * h_arg_6589 + 7 ≤ (2 * add_le_of_power_bounds * h_arg_6589 + 7) * complex_function_growth_condition :=
      le_mul_of_one_le_right (by linarith) h_le_1376
    have h_loc_9582 : c1 * complex_function_growth_condition = 4 * complex_function_growth_condition * Q * h_arg_8713 + (2 * add_le_of_power_bounds * h_arg_6589 + 7) * complex_function_growth_condition := by rw [hc1]; ring
    linarith
  have dual_tangent_relation : (add_le_of_power_bounds : ℝ) * (X * complex_function_growth_condition * (n * (h_arg_6589 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) * h_arg_8713)))
      < 1 / 2 := by
    rw [h_loc_13551, ← hu]
    have hy0 : 0 ≤ complex_function_growth_condition ^ 2 * u := by positivity
    have hyT : complex_function_growth_condition ^ 2 * u * T m ≤ 1 := by
      have h_le_3293 : T m ≤ T m ^ 3 := le_self_pow₀ pol_110 (by norm_num)
      calc complex_function_growth_condition ^ 2 * u * T m ≤ complex_function_growth_condition ^ 2 * u * T m ^ 3 := mul_le_mul_of_nonneg_left h_le_3293 hy0
        _ = u * T m ^ (2 * (k * D) + 3) := by rw [differential_condition]; ring
        _ ≤ 1 := h_loc_1774
    have h_cont_24 : (add_le_of_power_bounds : ℝ) * (X * complex_function_growth_condition * (n * (h_arg_6589 * (a ^ n' * u + u) * h_arg_8713))) ≤ K0 * (complex_function_growth_condition ^ 2 * u) := by
      rw [hK0]
      have h_mem_588 : 0 ≤ (add_le_of_power_bounds : ℝ) * (complex_function_growth_condition * (n * (h_arg_6589 * (a ^ n' * u + u) * h_arg_8713))) := by positivity
      calc (add_le_of_power_bounds : ℝ) * (X * complex_function_growth_condition * (n * (h_arg_6589 * (a ^ n' * u + u) * h_arg_8713)))
          = (X : ℝ) * ((add_le_of_power_bounds : ℝ) * (complex_function_growth_condition * (n * (h_arg_6589 * (a ^ n' * u + u) * h_arg_8713)))) := by ring
        _ ≤ (c1 * complex_function_growth_condition) * ((add_le_of_power_bounds : ℝ) * (complex_function_growth_condition * (n * (h_arg_6589 * (a ^ n' * u + u) * h_arg_8713)))) :=
          mul_le_mul_of_nonneg_right h_loc_8274 h_mem_588
        _ = _ := by ring
    refine h_cont_24.trans_lt ?_
    by_contra hcon
    push Not at hcon
    have hA1 := mul_le_mul_of_nonneg_right hcon (show (0 : ℝ) ≤ T m by linarith)
    have hA2 : K0 * (complex_function_growth_condition ^ 2 * u) * T m ≤ K0 := by
      rw [mul_assoc]; exact mul_le_of_le_one_right h_le_5150 hyT
    linarith
  have hlt : ‖MvPolynomial.eval (fun i => x.1 (J i)) (weighted_auxiliary_polynomial k D (T m) ω)‖ < 1 := by
    push_cast at h_loc_9143
    refine h_loc_9143.trans_lt ?_
    linarith
  rw [hint] at hlt ⊢
  rw [int_eq_zero_of_norm_lt_one _ hlt, Int.cast_zero]

end

end AnalyticFieldExtensions_1.F.AnalyticContinuity_3
