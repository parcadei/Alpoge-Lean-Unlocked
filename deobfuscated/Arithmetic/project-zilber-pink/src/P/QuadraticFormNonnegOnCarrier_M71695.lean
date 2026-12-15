import Mathlib
import P.LieRepresentationOfAdjointGeneration_M35830
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open MeasureTheory Metric

theorem matrix_pos_def_of_mem_1 (D : IsHypersurfacePresentation) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) : (D.exists_exponential_summability x).PosDef := by
  have h1 : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset (homogeneous_system_of_integral_extension D.L) D.y₀ hx
  simp only [homogeneous_system_of_integral_extension, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem quadratic_form_nonneg_on_carrier (D : IsHypersurfacePresentation) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ quadratic_forms_eq_sum_embeddings D x v := by
  have h := (matrix_pos_def_of_mem_1 D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [quadratic_forms_eq_sum_embeddings] using h

theorem quadratic_form_neg_1 (D : IsHypersurfacePresentation) (y v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D y (-v) = quadratic_forms_eq_sum_embeddings D y v := by
  simp [quadratic_forms_eq_sum_embeddings, Matrix.mulVec_neg]

theorem quadratic_form_of_eigenvector (D : IsHypersurfacePresentation) (y v : complex_coordinate_condition D.n ℝ) (l : ℝ) : v ⬝ᵥ (l • D.exists_exponential_summability y) *ᵥ v = l * quadratic_forms_eq_sum_embeddings D y v := by
  have e : (l • D.exists_exponential_summability y) *ᵥ v = l • (D.exists_exponential_summability y *ᵥ v) := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [e, dotProduct_smul, smul_eq_mul, quadratic_forms_eq_sum_embeddings]

theorem quadratic_form_comparison_estimate (h_arg_10455 : differential_measure_condition) (D : IsHypersurfacePresentation) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (c₀ : ℕ)
    (hcomp : ∀ y ∈ D.X, ∀ v, quadratic_forms_eq_sum_embeddings D y v ≤ (1 + √(deriv_div_sub_of_eigenvectors D x y)) ^ c₀ * quadratic_forms_eq_sum_embeddings D x v)
    {δ r A : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hA : 1 ≤ A) (h_le_1793 : (1 + √r) ^ c₀ * r / δ ≤ A)
    (s : Finset (complex_coordinate_condition D.n ℝ)) (hs : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ deriv_div_sub_of_eigenvectors D y y') :
    ((s.filter (fun y => deriv_div_sub_of_eigenvectors D x y ≤ r)).card : ℝ) ≤ (3 * A) ^ D.n := by
  set l : ℝ := (1 + √r) ^ c₀ / δ with hl
  have hlo_200 : 0 < l := by rw [hl]; positivity
  set s' := (s.filter (fun y => deriv_div_sub_of_eigenvectors D x y ≤ r)).image (fun y => y - x) with hs'
  have hcard : s'.card = (s.filter (fun y => deriv_div_sub_of_eigenvectors D x y ≤ r)).card :=
    Finset.card_image_of_injective _ sub_left_injective
  have hP : (s'.card : ℝ) ≤ (2 * √(l * r) + 1) ^ D.n := by
    apply h_arg_10455 D.n (l • D.exists_exponential_summability x) (√(l * r)) s' ((matrix_pos_def_of_mem_1 D hx).smul hlo_200) (Real.sqrt_nonneg _)
    intro v wed_100
    simp only [hs', Finset.mem_image, Finset.mem_filter] at wed_100
    obtain ⟨y, ⟨hy, hyr⟩, rfl⟩ := wed_100
    constructor
    · rw [quadratic_form_of_eigenvector, Real.sq_sqrt (mul_nonneg hlo_200.le hr)]
      exact mul_le_mul_of_nonneg_left hyr hlo_200.le
    · intro w hw hvw
      simp only [hs', Finset.mem_image, Finset.mem_filter] at hw
      obtain ⟨y', ⟨hy', h_loc_7533⟩, rfl⟩ := hw
      have eva_108 : y ≠ y' := fun h => hvw (by rw [h])
      have hsep : δ ≤ deriv_div_sub_of_eigenvectors D y y' := (hs y hy).2 y' hy' eva_108
      have h_loc_20036 := (hs y hy).1
      have hc := hcomp y h_loc_20036 (y' - y)
      have hsub : y - x - (y' - x) = -(y' - y) := by abel
      rw [hsub, quadratic_form_of_eigenvector, quadratic_form_neg_1]
      have hmono : (1 + √(deriv_div_sub_of_eigenvectors D x y)) ^ c₀ ≤ (1 + √r) ^ c₀ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Real.sqrt_le_sqrt hyr
        linarith
      have form_nonneg_of_mem := quadratic_form_nonneg_on_carrier D hx (y' - y)
      rw [hl, div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
      calc δ ≤ quadratic_forms_eq_sum_embeddings D y (y' - y) := hsep
        _ ≤ (1 + √(deriv_div_sub_of_eigenvectors D x y)) ^ c₀ * quadratic_forms_eq_sum_embeddings D x (y' - y) := hc
        _ ≤ (1 + √r) ^ c₀ * quadratic_forms_eq_sum_embeddings D x (y' - y) := mul_le_mul_of_nonneg_right hmono form_nonneg_of_mem
  rw [← hcard]
  refine hP.trans ?_
  apply pow_le_pow_left₀ (by positivity)
  have h1 : l * r ≤ A := by
    rw [hl]
    calc (1 + √r) ^ c₀ / δ * r = (1 + √r) ^ c₀ * r / δ := by ring
      _ ≤ A := h_le_1793
  have h2 : √(l * r) ≤ A := by
    calc √(l * r) ≤ √(A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  linarith

theorem choose_mul_pow_le_one_add_pow (m q : ℕ) {u : ℝ} (hu : 0 ≤ u) : (m.choose q : ℝ) * u ^ q ≤ (1 + u) ^ m := by
  by_cases hq : q ≤ m
  · rw [add_comm, add_pow]
    have hmem : q ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have h := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
      (fun i _ => by positivity) hmem
    calc (m.choose q : ℝ) * u ^ q = u ^ q * 1 ^ (m - q) * (m.choose q : ℝ) := by rw [one_pow, mul_one, mul_comm]
      _ ≤ _ := h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    positivity

theorem factorial_growth_estimate (q c₀ k j : ℕ) (hc₀ : 0 < c₀) (hk : 8 * q ≤ k) (h_loc_4624 : 8 ≤ k) :
    ((j : ℝ) + 1) ^ q ≤ 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * (q.factorial : ℝ) *
      (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ (k / 4) := by
  set m := k / 4 with hm
  set u : ℝ := (j : ℝ) / ((k : ℝ) * c₀) with hu
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_le_3207 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h_loc_9582 : k ≤ 8 * (m + 1 - q) := by omega
  have h_loc_16894 : (k : ℝ) ≤ 8 * ((m + 1 - q : ℕ) : ℝ) := by exact_mod_cast h_loc_9582
  have hch := Nat.pow_le_choose (α := ℝ) q m
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  rw [div_le_iff₀ hfac] at hch
  have h_le_5788 : (k : ℝ) ^ q ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by
    have h1 : (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := pow_le_pow_left₀ h_lt_380.le h_loc_16894 q
    calc (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := h1
      _ = 8 ^ q * ((m + 1 - q : ℕ) : ℝ) ^ q := by rw [mul_pow]
      _ ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by gcongr
  have h_loc_10850 := choose_mul_pow_le_one_add_pow m q hu0
  have bounded_field_representation_one : 1 ≤ (1 + u) ^ m := one_le_pow₀ (by linarith)
  have h_mem_1544 : (j : ℝ) ^ q = ((k : ℝ) * c₀) ^ q * u ^ q := by
    rw [hu, ← mul_pow]
    congr 1
    field_simp
  have hK0 : (j : ℝ) ^ q ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by
    rw [h_mem_1544]
    calc ((k : ℝ) * c₀) ^ q * u ^ q = (k : ℝ) ^ q * ((c₀ : ℝ) ^ q * u ^ q) := by ring
      _ ≤ (8 ^ q * ((m.choose q : ℝ) * q.factorial)) * ((c₀ : ℝ) ^ q * u ^ q) :=
          mul_le_mul_of_nonneg_right h_le_5788 (by positivity)
      _ = (8 * (c₀ : ℝ)) ^ q * q.factorial * ((m.choose q : ℝ) * u ^ q) := by ring
      _ ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m :=
          mul_le_mul_of_nonneg_left h_loc_10850 (by positivity)
  have hj2 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ q := by positivity
      have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_zero, zero_add, one_pow]
      nlinarith
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h
      calc ((j : ℝ) + 1) ^ q ≤ (2 * (j : ℝ)) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
        _ = 2 ^ q * (j : ℝ) ^ q := by ring
        _ ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
          have : (0:ℝ) ≤ 2 ^ q := by positivity
          nlinarith
  have hK1 : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial := by
    have hc1 : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
    have a : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q := one_le_pow₀ (by linarith)
    have b : (1 : ℝ) ≤ q.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero q)
    nlinarith
  have hX : 0 ≤ (1 + u) ^ m := by positivity
  have h_loc_24483 : (0 : ℝ) ≤ 2 ^ q := by positivity
  have h3 : (1 + u) ^ m ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by nlinarith
  have h4 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * ((1 + u) ^ m + (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m) :=
    hj2.trans (mul_le_mul_of_nonneg_left (by linarith) h_loc_24483)
  have h5 := mul_le_mul_of_nonneg_left h3 h_loc_24483
  rw [pow_succ]
  nlinarith

theorem sum_reciprocal_squares_le_two (S : Finset ℕ) : ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, S ⊆ Finset.range N :=
    ⟨S.sup id + 1, fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  have hS : S.image (fun j : ℕ => j + 1) ⊆ Finset.Ioo 0 (N + 1) := by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    have := Finset.mem_range.1 (hN hj)
    simp only [Finset.mem_Ioo]
    omega
  have hsum := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e2 : (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 2 := by norm_num
  calc ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 = ∑ i ∈ S.image (fun j : ℕ => j + 1), ((i : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [one_div]
        push_cast
        ring
    _ ≤ ∑ i ∈ Finset.Ioo 0 (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ 2 := by linarith

def shifted_ratio_inv_pow (k c₀ m j : ℕ) : ℝ := 1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m

theorem quadratic_form_comparison_2 (h_loc_5254 : zilber_pink_height_conjecture) (h_arg_10455 : differential_measure_condition) (n c₀ c : ℕ) (hc₀ : 0 < c₀)
    (hN : ∀ D : IsHypersurfacePresentation, D.n ≤ n → ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < lie_representation_of_adjoint_generation D x y ∧ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / c₀) ≤ 1 ∧
      (∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ c₀ * quadratic_forms_eq_sum_embeddings D y v))
    (hc1 : c₀ ≤ c) (nor_101 : 8 * ((c₀ + 1) * n + 2) ≤ c) (hc3 : n ≤ c) (hlo_110 : 8 ≤ c)
    (h_loc_9592 : 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n ≤ c) :
    ∀ D : IsHypersurfacePresentation, D.n ≤ n → ∀ (δ R : ℝ) (k : ℕ) (s : Finset (complex_coordinate_condition D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
      (∀ y ∈ s, y ∈ D.X ∧ R ≤ deriv_div_sub_of_eigenvectors D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ deriv_div_sub_of_eigenvectors D y y') →
        ∑ y ∈ s, √(lie_representation_of_adjoint_generation D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4) := by
  intro D h_exists_127 δ R k s x hx hδ hδ1 hR h_loc_24255 hs
  set q := (c₀ + 1) * n + 2 with hq
  set m := k / 4 with hm
  set K : ℝ := 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * ((q.factorial : ℕ) : ℝ) with hK
  set inverse_matrix_relations : ℝ := (3 : ℝ) * 3 ^ c₀ with h_loc_1940
  have h_le_1314 : 2 * K * inverse_matrix_relations ^ n ≤ (c : ℝ) := h_loc_9592
  have h_loc_4624 : 8 ≤ k := by omega
  have h_le_5788 : 8 * q ≤ k := by omega
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_loc_4143 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hcc : (c₀ : ℝ) ≤ c := by exact_mod_cast hc1
  have h_loc_16502 : (0 : ℝ) < c := by linarith
  set T : ℝ := 1 + 1 / (k * δ) with hT
  have pol_110 : 1 ≤ T := by
    have : 0 ≤ 1 / ((k : ℝ) * δ) := by positivity
    rw [hT]; linarith
  set b : ℝ := 1 + R / c with hb
  have hb1 : 1 ≤ b := by
    have : 0 ≤ R / (c : ℝ) := by positivity
    rw [hb]; linarith
  have analytic_polynomial_condition_of_special_linear : 0 < b := by linarith
  have h_loc_14307 : ∀ y ∈ s, √(lie_representation_of_adjoint_generation D x y ^ k) ≤ 1 / b ^ m * (1 / (1 + deriv_div_sub_of_eigenvectors D x y / c₀) ^ m) := by
    intro y hy
    obtain ⟨h_loc_20036, h_le_1430, -⟩ := hs y hy
    obtain ⟨h_lt_505, h_le_5827, -⟩ := hN D h_exists_127 x hx y h_loc_20036
    have hsym : deriv_div_sub_of_eigenvectors D y x = deriv_div_sub_of_eigenvectors D x y := ((h_loc_5254 D y h_loc_20036).2.2.1 x hx).2.2.1
    rw [hsym] at h_le_5827
    have h_le_2253 : 0 ≤ deriv_div_sub_of_eigenvectors D x y := quadratic_form_nonneg_on_carrier D hx _
    set a : ℝ := 1 + deriv_div_sub_of_eigenvectors D x y / c₀ with ha
    have hba : b ≤ a := by
      rw [hb, ha]
      have : R / (c : ℝ) ≤ deriv_div_sub_of_eigenvectors D x y / c₀ := by
        calc R / (c : ℝ) ≤ R / c₀ := by gcongr
          _ ≤ deriv_div_sub_of_eigenvectors D x y / c₀ := by gcongr
      linarith
    have harnack_imaginary_part : 1 ≤ a := le_trans hb1 hba
    have ha0 : 0 < a := by linarith
    have ten_101 : (b ^ m * a ^ m) ^ 2 ≤ a ^ k := by
      calc (b ^ m * a ^ m) ^ 2 ≤ (a ^ m * a ^ m) ^ 2 := by gcongr
        _ = a ^ (4 * m) := by ring
        _ ≤ a ^ k := pow_le_pow_right₀ harnack_imaginary_part (by omega)
    have hP : 0 < (b ^ m * a ^ m) ^ 2 := by positivity
    have hrk : lie_representation_of_adjoint_generation D x y ^ k ≤ 1 / (b ^ m * a ^ m) ^ 2 := by
      rw [le_div_iff₀ hP]
      calc lie_representation_of_adjoint_generation D x y ^ k * (b ^ m * a ^ m) ^ 2 ≤ lie_representation_of_adjoint_generation D x y ^ k * a ^ k := by gcongr
        _ = (lie_representation_of_adjoint_generation D x y * a) ^ k := (mul_pow _ _ _).symm
        _ ≤ 1 := pow_le_one₀ (by positivity) h_le_5827
    calc √(lie_representation_of_adjoint_generation D x y ^ k) ≤ √((1 / (b ^ m * a ^ m)) ^ 2) := by
          rw [_root_.one_div_pow]; exact Real.sqrt_le_sqrt hrk
      _ = 1 / (b ^ m * a ^ m) := Real.sqrt_sq (by positivity)
      _ = 1 / b ^ m * (1 / a ^ m) := by rw [one_div_mul_one_div]
  have h_lt_1185 : ∀ y ∈ s, 1 / (1 + deriv_div_sub_of_eigenvectors D x y / c₀) ^ m ≤ shifted_ratio_inv_pow k c₀ m (⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊) := by
    intro y hy
    have h_le_2253 : 0 ≤ deriv_div_sub_of_eigenvectors D x y := quadratic_form_nonneg_on_carrier D hx _
    have hfl := Nat.floor_le (mul_nonneg h_lt_380.le h_le_2253)
    unfold shifted_ratio_inv_pow
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have : (⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊ : ℝ) / (k * c₀) ≤ deriv_div_sub_of_eigenvectors D x y / c₀ := by
      rw [div_le_div_iff₀ (by positivity) h_loc_4143]
      nlinarith
    linarith
  have hcomp : ∀ y ∈ D.X, ∀ v, quadratic_forms_eq_sum_embeddings D y v ≤ (1 + √(deriv_div_sub_of_eigenvectors D x y)) ^ c₀ * quadratic_forms_eq_sum_embeddings D x v :=
    fun y hy v => (hN D h_exists_127 y hy x hx).2.2 v
  have hs' : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ deriv_div_sub_of_eigenvectors D y y' :=
    fun y hy => ⟨(hs y hy).1, (hs y hy).2.2⟩
  have hper : ∀ j : ℕ, ((s.filter (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊ = j)).card : ℝ) * shifted_ratio_inv_pow k c₀ m j ≤
      inverse_matrix_relations ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have hw1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hw0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hr0 : (0 : ℝ) ≤ ((j : ℝ) + 1) / k := by positivity
    have hA1 : (1 : ℝ) ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have h1 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (c₀ + 1) := one_le_pow₀ hw1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) pol_110
    have h_le_1793 : (1 + √(((j : ℝ) + 1) / k)) ^ c₀ * (((j : ℝ) + 1) / k) / δ ≤
        3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hrw : ((j : ℝ) + 1) / k ≤ (j : ℝ) + 1 := by
        rw [div_le_iff₀ h_lt_380]; nlinarith
      set r : ℝ := ((j : ℝ) + 1) / k with hr
      have hsq : √r ≤ 1 + r := by nlinarith [Real.sq_sqrt hr0, Real.sqrt_nonneg r]
      have h1 : 1 + √r ≤ 3 * ((j : ℝ) + 1) := by linarith
      have h2 : (1 + √r) ^ c₀ ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ c₀ := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 c₀
      have h3 : r / δ ≤ ((j : ℝ) + 1) * T := by
        have e : r / δ = ((j : ℝ) + 1) * (1 / (k * δ)) := by rw [hr, div_div, mul_one_div]
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hw0.le
        rw [hT]; linarith
      rw [mul_div_assoc]
      calc (1 + √r) ^ c₀ * (r / δ) ≤ (3 ^ c₀ * ((j : ℝ) + 1) ^ c₀) * (((j : ℝ) + 1) * T) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by ring
    have h_loc_20465 := quadratic_form_comparison_estimate h_arg_10455 D hx c₀ hcomp hδ hr0 hA1 h_le_1793 s hs'
    have hsub : s.filter (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊ = j) ⊆
        s.filter (fun y => deriv_div_sub_of_eigenvectors D x y ≤ ((j : ℝ) + 1) / k) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have hlt := Nat.lt_floor_add_one ((k : ℝ) * deriv_div_sub_of_eigenvectors D x y)
      rw [hy.2] at hlt
      rw [le_div_iff₀ h_lt_380, mul_comm]
      exact hlt.le
    have h_ne_zero_1003 : ((s.filter (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊ = j)).card : ℝ) ≤
        (inverse_matrix_relations * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by
      calc ((s.filter (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊ = j)).card : ℝ)
          ≤ ((s.filter (fun y => deriv_div_sub_of_eigenvectors D x y ≤ ((j : ℝ) + 1) / k)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ D.n := h_loc_20465
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ n := pow_le_pow_right₀ (by linarith) h_exists_127
        _ = (inverse_matrix_relations * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by rw [h_loc_1940]; ring
    have exists_mvpolynomial_of_bivariate := factorial_growth_estimate q c₀ k j hc₀ h_le_5788 h_loc_4624
    rw [← hm] at exists_mvpolynomial_of_bivariate
    have hX : 0 < (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m := by positivity
    have hlo_102 : ((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m ≤
        K / ((j : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hX (by positivity), ← pow_add]
      exact exists_mvpolynomial_of_bivariate
    unfold shifted_ratio_inv_pow
    calc ((s.filter (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊ = j)).card : ℝ) *
          (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m)
        ≤ (inverse_matrix_relations * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n * (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) :=
          mul_le_mul_of_nonneg_right h_ne_zero_1003 (by positivity)
      _ = inverse_matrix_relations ^ n * T ^ n * (((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ inverse_matrix_relations ^ n * T ^ n * (K / ((j : ℝ) + 1) ^ 2) := by gcongr
      _ = inverse_matrix_relations ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by ring
  have hsum : ∑ y ∈ s, √(lie_representation_of_adjoint_generation D x y ^ k) ≤ 1 / b ^ m * (inverse_matrix_relations ^ n * T ^ n * K * 2) := by
    have hne_106 : ∀ j, 0 ≤ shifted_ratio_inv_pow k c₀ m j := fun j => by unfold shifted_ratio_inv_pow; positivity
    calc ∑ y ∈ s, √(lie_representation_of_adjoint_generation D x y ^ k)
        ≤ ∑ y ∈ s, 1 / b ^ m * shifted_ratio_inv_pow k c₀ m (⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊) :=
          Finset.sum_le_sum (fun y hy => (h_loc_14307 y hy).trans
            (mul_le_mul_of_nonneg_left (h_lt_1185 y hy) (by positivity)))
      _ = 1 / b ^ m * ∑ y ∈ s, shifted_ratio_inv_pow k c₀ m (⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊) := by rw [Finset.mul_sum]
      _ = 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊),
            ((s.filter (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊ = j)).card : ℝ) * shifted_ratio_inv_pow k c₀ m j := by
          rw [Finset.sum_comp (shifted_ratio_inv_pow k c₀ m) (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊)]
          simp only [nsmul_eq_mul]
      _ ≤ 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊),
            inverse_matrix_relations ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun j _ => hper j)
      _ = 1 / b ^ m * (inverse_matrix_relations ^ n * T ^ n * K *
            ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊), 1 / ((j : ℝ) + 1) ^ 2) := by
          simp only [Finset.mul_sum]
      _ ≤ 1 / b ^ m * (inverse_matrix_relations ^ n * T ^ n * K * 2) := by
          have h0 : 0 ≤ inverse_matrix_relations ^ n * T ^ n * K := by positivity
          have h1 := sum_reciprocal_squares_le_two (s.image (fun y => ⌊(k : ℝ) * deriv_div_sub_of_eigenvectors D x y⌋₊))
          gcongr
  calc ∑ y ∈ s, √(lie_representation_of_adjoint_generation D x y ^ k) ≤ 1 / b ^ m * (inverse_matrix_relations ^ n * T ^ n * K * 2) := hsum
    _ = (2 * K * inverse_matrix_relations ^ n) * T ^ n / b ^ m := by ring
    _ ≤ c * T ^ c / b ^ m := by
        have h2 : T ^ n ≤ T ^ c := pow_le_pow_right₀ pol_110 hc3
        gcongr

theorem differential_measure_estimate_4 : derivative_integrability_condition := by
  intro h_loc_5254 finite_fiber_closure_1 h_arg_10455 n
  obtain ⟨c₀, hc₀, hN⟩ := finite_fiber_closure_1 n
  set ChainMatrixConditions : ℝ := 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n with hCf
  refine ⟨c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈ChainMatrixConditions⌉₊, by omega, ?_⟩
  apply quadratic_form_comparison_2 h_loc_5254 h_arg_10455 n c₀ _ hc₀
    (fun D hD x hx y hy => ⟨(hN D hD x hx y hy).1, (hN D hD x hx y hy).2.1, (hN D hD x hx y hy).2.2.2.1⟩)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := Nat.le_ceil ChainMatrixConditions
  have h2 : ((⌈ChainMatrixConditions⌉₊ : ℕ) : ℝ) ≤ ((c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈ChainMatrixConditions⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith

end finite_scale_index.polynomial_differentiation_condition_1
