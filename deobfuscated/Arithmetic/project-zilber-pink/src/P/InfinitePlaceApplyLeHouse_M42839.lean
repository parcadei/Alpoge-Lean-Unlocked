import P.ShiftedPolynomialRelations_M75211

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open scoped nonZeroDivisors

section MarkedSubalgebraFamily
variable {F : Type} [Field F] [NumberField F]

private theorem infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem log_place_le_height {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ lie_hom_of_commutator x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((infinite_place_apply_le_house_1 w _).trans (le_max_right _ _))

private theorem height_le_of_log_le {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : lie_hom_of_commutator x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold lie_hom_of_commutator
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L

private theorem abs_norm_eq_prod_infinite_places (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl

private theorem sum_log_places_eq_log_norm {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [abs_norm_eq_prod_infinite_places, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end MarkedSubalgebraFamily

theorem arithmetic_condition_of_log_bound (hB : integral_basis_linear_independence_condition) (hC : shifted_polynomial_field_degree_condition) (hL : shifted_number_field_polynomial_relation) : shifted_relation_arithmetic_condition := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, h_le_8774, -, -, -⟩ := hC F
  obtain ⟨h_ne_zero_861, h_loc_241, -, -, h_le_8662⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < degree_exponential_bound F := by linarith
  have hℓ : number_field_height_constant_1 F = Real.log 3 + Real.log (degree_exponential_bound F) := by
    unfold number_field_height_constant_1
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have h_loc_5018 : 0 ≤ Real.log (degree_exponential_bound F) := Real.log_nonneg (by linarith)
  have h_le_2791 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h_ne_zero_134 : 0 ≤ number_field_height_constant_1 F := by linarith
  set A := log_residue_norm y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have h_loc_21209 : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
    simp only [hg]
    field_simp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e : ∀ w : InfinitePlace F,
        (w.mult : ℝ) * g w = ((w.mult : ℝ) * Real.log (w (y : F)) - (w.mult : ℝ) * A) / r := by
      intro w
      simp only [hg]
      ring
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_log_places_eq_log_norm hy, h_le_8662, hm, sub_self, zero_div]
  have height_bound_prod : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [height_bound_prod, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, degree_exponential_bound F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * degree_exponential_bound F * Real.exp (g w) at hb
  have wei_121 : InfinitePlace F := Classical.arbitrary _
  have h_loc_21954 : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using h_loc_21954 wei_121
  have h_mem_1424 : ∀ w : InfinitePlace F, Real.log (degree_exponential_bound F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ number_field_height_constant_1 F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), number_field_height_constant_1, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (h_loc_21954 w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * degree_exponential_bound F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * degree_exponential_bound F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * degree_exponential_bound F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * degree_exponential_bound F) ^ w.mult), ← height_bound_prod,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * degree_exponential_bound F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have h_loc_2070 : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [h_loc_2070] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws wei_121
  have prime_measure_eq_1 : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast prime_measure_eq_1
  have h_loc_23497 : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * number_field_height_constant_1 F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : number_field_height_constant_1 F = Real.log (3 * degree_exponential_bound F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, height_le_of_log_le hs0 (by linarith) h_loc_23497, ?_, ?_⟩
  ·
    have h_ne_zero_1056 : β ≠ 0 := by exact_mod_cast hβ'
    have h_lt_325 : 0 ≤ number_field_height_constant_1 F + (lie_hom_of_commutator y - A) / r := add_nonneg h_ne_zero_134 (div_nonneg (by linarith) hr'.le)
    have h := height_le_of_log_le h_ne_zero_1056 h_lt_325 fun w => by
      have h1 : g w ≤ (lie_hom_of_commutator y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [log_place_le_height hy w]) hr'.le
      linarith [(h_mem_1424 w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have h_ne_zero_623 : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ prime_measure_eq_1)
    refine height_le_of_log_le h_ne_zero_623 (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have h_lt_290 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) = Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos h_lt_290 r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul h_lt_290.ne' (h_loc_21954 w).ne']
    have h_loc_1129 : Real.log (w (ζ : F)) ≤ 2 * number_field_height_constant_1 F - Real.log (degree_exponential_bound F) - g w := by
      linarith [h_loc_23497 w, (h_mem_1424 w).1]
    have h3 := mul_le_mul_of_nonneg_left h_loc_1129 hr'.le
    rw [mul_sub, mul_sub, h_loc_21209 w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le h_loc_5018]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
