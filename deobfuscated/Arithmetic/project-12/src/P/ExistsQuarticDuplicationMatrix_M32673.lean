import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace matrix_finset_of_valuation

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem rat_func_valuation_constant_eq_one {u : Valuation F Γ} (hu : Place_1 K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  have hl := hu.1 (algebraMap K F c)
  have ho := hu.2 c
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← hg] at hl ho ⊢
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have h2 : ofLex (Multiplicative.toAdd g) = 0 := Prod.ext hl (by simpa using ho)
  have h3 : Multiplicative.toAdd g = 0 := by simpa using congrArg toLex h2
  simpa using congrArg Multiplicative.ofAdd h3

theorem valuation_nat_cast_eq_one_of_place [CharZero K] {u : Valuation F Γ} (hu : Place_1 K u) {n : ℕ} (hn : n ≠ 0) :
    u (n : F) = 1 := by
  rw [← map_natCast (algebraMap K F)]
  exact rat_func_valuation_constant_eq_one hu (Nat.cast_ne_zero.2 hn)

variable (D : Derivation K F F)

theorem derivation_const_mul_1 (c : K) (x : F) : D (algebraMap K F c * x) = algebraMap K F c * D x := by
  rw [Derivation.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem derivation_pow_eight_1 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem derivation_pow_five (x : F) : D (x ^ 5) = 5 * x ^ 4 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem derivative_mul_antidiagonal (x y : F) : D (x * y) = x * D y + y * D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem proportional_of_wronskian_zero (hF : RegularDerivation D) {x y : F} (hx : x ≠ 0) (h : x * D y = y * D x) :
    ∃ r : K, y = algebraMap K F r * x := by
  have hD : D (y / x) = 0 := by
    have e : y = y / x * x := by field_simp
    have e2 := congrArg D e
    rw [derivative_mul_antidiagonal] at e2
    have : x * (y / x * D x + x * D (y / x) - D y) = 0 := by rw [← e2]; ring
    have spe_100 : x * (y / x) = y := by field_simp
    have h5 : x * x * D (y / x) = 0 := by linear_combination this + h - D x * spe_100
    simpa [hx] using h5
  obtain ⟨r, hr⟩ := hF.ker _ hD
  exact ⟨r, by rw [← hr]; field_simp⟩

theorem char_zero_of_field_extension_1 [CharZero K] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem le_one_of_mul_le_left_1 {a b : Γ} (hb : b ≠ 0) (h : b * a ≤ b) : a ≤ 1 :=
  calc a = b⁻¹ * (b * a) := by rw [inv_mul_cancel_left₀ hb]
    _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left h zero_le
    _ = 1 := inv_mul_cancel₀ hb

def exists_scaled_comparison_maps (g : K) (x y z : F) : F := (x * D y - y * D x) / (algebraMap K F g * z ^ 7)


theorem derivation_diagonal_octic_relation [CharZero K] {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F α * x ^ 7 * D x + algebraMap K F β * y ^ 7 * D y
      + algebraMap K F γ * z ^ 7 * D z = 0 := by
  have := char_zero_of_field_extension_1 (K := K) (F := F)
  have h1 := congrArg D h
  rw [map_zero, map_add, map_add, derivation_const_mul_1, derivation_const_mul_1, derivation_const_mul_1, derivation_pow_eight_1, derivation_pow_eight_1, derivation_pow_eight_1] at h1
  have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_loc_9582
  linear_combination h1

theorem cyclic_comparison_of_eighth_sum_zero [CharZero K] {α β γ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) {x y z : F} (hx : x ≠ 0)
    (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    exists_scaled_comparison_maps D γ x y z = exists_scaled_comparison_maps D α y z x := by
  have e1 := derivation_diagonal_octic_relation D h
  unfold exists_scaled_comparison_maps
  rw [div_eq_div_iff (mul_ne_zero ((map_ne_zero _).2 hγ) (pow_ne_zero _ hz))
    (mul_ne_zero ((map_ne_zero _).2 hα) (pow_ne_zero _ hx))]
  linear_combination (-y) * e1 + D y * h

theorem diagonal_octic_relation_rotate {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 + algebraMap K F α * x ^ 8 = 0 := by
  linear_combination h

theorem comparison_map_scale (g : K) {h : F} (hh : h ≠ 0) (x y z : F) :
    exists_scaled_comparison_maps D g (h * x) (h * y) (h * z) = exists_scaled_comparison_maps D g x y z / h ^ 5 := by
  unfold exists_scaled_comparison_maps
  rw [derivative_mul_antidiagonal, derivative_mul_antidiagonal]
  have e : h * x * (h * D y + y * D h) - h * y * (h * D x + x * D h)
      = h ^ 2 * (x * D y - y * D x) := by ring
  rw [e, mul_pow]
  field_simp

theorem scaled_comparison_le_one {u : Valuation F Γ} (hu : Place_1 K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {g : K} (hg : g ≠ 0) {x y : F} (hx : u x ≤ 1) (hy : u y ≤ 1) : u (exists_scaled_comparison_maps D g x y 1) ≤ 1 := by
  unfold exists_scaled_comparison_maps
  rw [one_pow, mul_one, map_div₀, rat_func_valuation_constant_eq_one hu hg, div_one]
  apply Valuation.map_sub_le
  · rw [map_mul]; exact mul_le_one' hx (hreg y hy)
  · rw [map_mul]; exact mul_le_one' hy (hreg x hx)

theorem scaled_fifth_power_bounds {u : Valuation F Γ} (hu : Place_1 K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {γ : K} (hγ : γ ≠ 0) {x y z : F} (hz : z ≠ 0) (hxz : u x ≤ u z) (hyz : u y ≤ u z) :
    u (exists_scaled_comparison_maps D γ x y z * x ^ 5) ≤ 1 ∧ u (exists_scaled_comparison_maps D γ x y z * y ^ 5) ≤ 1 ∧
      u (exists_scaled_comparison_maps D γ x y z * z ^ 5) ≤ 1 := by
  have h_loc_19454 : u z ≠ 0 := (Valuation.ne_zero_iff u).2 hz
  obtain ⟨x', rfl⟩ : ∃ x', x = z * x' := ⟨x / z, by field_simp⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = z * y' := ⟨y / z, by field_simp⟩
  have hx1 : u x' ≤ 1 := le_one_of_mul_le_left_1 h_loc_19454 (by rw [← map_mul]; exact hxz)
  have hy1 : u y' ≤ 1 := le_one_of_mul_le_left_1 h_loc_19454 (by rw [← map_mul]; exact hyz)
  have f670928 : exists_scaled_comparison_maps D γ (z * x') (z * y') z = exists_scaled_comparison_maps D γ x' y' 1 / z ^ 5 := by
    rw [← comparison_map_scale D γ hz, mul_one]
  have hp := scaled_comparison_le_one D hu hreg hγ hx1 hy1
  have integral_polynomial_hypothesis_of_aux_conditions : ∀ a c : F, a / z ^ 5 * (z * c) ^ 5 = a * c ^ 5 := by
    intro a c; rw [mul_pow]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [f670928, integral_polynomial_hypothesis_of_aux_conditions, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hx1 _)
  · rw [f670928, integral_polynomial_hypothesis_of_aux_conditions, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hy1 _)
  · rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
    exact hp

theorem eighth_power_relation_derivative [CharZero K] {u : Valuation F Γ} (hu : Place_1 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    u (exists_scaled_comparison_maps D γ x y z * x ^ 5) ≤ 1 ∧ u (exists_scaled_comparison_maps D γ x y z * y ^ 5) ≤ 1 ∧
      u (exists_scaled_comparison_maps D γ x y z * z ^ 5) ≤ 1 := by
  have c1 := cyclic_comparison_of_eighth_sum_zero D hα hγ hx hz h
  have c2 := cyclic_comparison_of_eighth_sum_zero D hβ hα hy hx (diagonal_octic_relation_rotate h)
  rcases le_total (u x) (u z) with hxz | hzx
  · rcases le_total (u y) (u z) with hyz | hzy
    · exact scaled_fifth_power_bounds D hu hreg hγ hz hxz hyz
    · have := scaled_fifth_power_bounds D hu hreg hβ hy hzy (hxz.trans hzy) (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩
  · rcases le_total (u y) (u x) with hyx | hxy
    · have := scaled_fifth_power_bounds D hu hreg hα hx hyx hzx (x := y) (y := z) (z := x)
      rw [c1]; exact ⟨this.2.2, this.1, this.2.1⟩
    · have := scaled_fifth_power_bounds D hu hreg hβ hy (hzx.trans hxy) hxy (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩

theorem prime_power_modulus_comparison [CharZero K] (hF : RegularDerivation D) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    x * D y = y * D x ∧ y * D z = z * D y := by
  have := char_zero_of_field_extension_1 (K := K) (F := F)
  have key : exists_scaled_comparison_maps D γ x y z = 0 := by
    by_contra eva_108
    obtain ⟨shifted_commutator_sandwich_eq_zero, val_151⟩ := hF.const (exists_scaled_comparison_maps D γ x y z * x ^ 5)
      (fun u hu => (eighth_power_relation_derivative D hu (hF.reg u hu) hα hβ hγ hx hy hz h).1)
    obtain ⟨mul_106, valuation_condition_of_analytic_hypotheses⟩ := hF.const (exists_scaled_comparison_maps D γ x y z * y ^ 5)
      (fun u hu => (eighth_power_relation_derivative D hu (hF.reg u hu) hα hβ hγ hx hy hz h).2.1)
    have e : algebraMap K F shifted_commutator_sandwich_eq_zero * y ^ 5 = algebraMap K F mul_106 * x ^ 5 := by
      rw [← val_151, ← valuation_condition_of_analytic_hypotheses]; ring
    have e' := congrArg D e
    rw [derivation_const_mul_1, derivation_const_mul_1, derivation_pow_five, derivation_pow_five] at e'
    have hk : algebraMap K F shifted_commutator_sandwich_eq_zero ≠ 0 := by
      rw [← val_151]; exact mul_ne_zero eva_108 (pow_ne_zero _ hx)
    have h0 : (5 : F) * algebraMap K F shifted_commutator_sandwich_eq_zero * y ^ 4 * (x * D y - y * D x) = 0 := by
      linear_combination x * e' - 5 * D x * e
    have h1 : x * D y - y * D x = 0 := by
      simpa [hk, hy] using h0
    exact eva_108 (by unfold exists_scaled_comparison_maps; rw [h1, zero_div])
  have hd : ∀ (g : K) (a b c : F), g ≠ 0 → c ≠ 0 → exists_scaled_comparison_maps D g a b c = 0 → a * D b = b * D a := by
    intro g a b c hg hc hp
    unfold exists_scaled_comparison_maps at hp
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero ((map_ne_zero _).2 hg) (pow_ne_zero _ hc))] at hp
    exact sub_eq_zero.1 hp
  exact ⟨hd γ x y z hγ hz key, hd α y z x hα hx (by rw [← cyclic_comparison_of_eighth_sum_zero D hα hγ hx hz h]; exact key)⟩

def U (c : Fin 4 → K) (a : Fin 4 → F) (i : Fin 4) : F := algebraMap K F (c i) * a i ^ 8

theorem exists_quartic_duplication_matrix [CharZero K] (hF : RegularDerivation D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hcov : ∀ p, p = i ∨ p = j ∨ p = k ∨ p = l)
    (hsum : U c a i + U c a j + U c a k + U c a l = 0) (mat_106 : exi_101 D a i j = 0) :
    ∀ p q, exi_101 D a p q = 0 := by
  unfold exi_101 at mat_106
  obtain ⟨r, hr⟩ := proportional_of_wronskian_zero D hF (hc i).2 (sub_eq_zero.1 mat_106)
  have eva_108 : c i + c j * r ^ 8 ≠ 0 := by
    intro h0
    apply hoff i j hij
    unfold U
    rw [hr, show c i = -(c j * r ^ 8) by linear_combination h0]
    simp only [map_neg, map_mul, map_pow]; ring
  have h3 : algebraMap K F (c i + c j * r ^ 8) * a i ^ 8 + algebraMap K F (c k) * a k ^ 8
      + algebraMap K F (c l) * a l ^ 8 = 0 := by
    unfold U at hsum
    rw [hr] at hsum
    simp only [map_add, map_mul, map_pow] at hsum ⊢
    linear_combination hsum
  have t1 := prime_power_modulus_comparison D hF eva_108 (hc k).1 (hc l).1 (hc i).2 (hc k).2 (hc l).2 h3
  have t2 := prime_power_modulus_comparison D hF (hc l).1 eva_108 (hc k).1 (hc l).2 (hc i).2 (hc k).2
    (by linear_combination h3)
  have szp_100 : ∀ p, a i * D (a p) = a p * D (a i) := by
    intro p
    rcases hcov p with rfl | rfl | rfl | rfl
    · rfl
    · rw [hr, derivation_const_mul_1]; ring
    · exact t1.1
    · exact t2.1.symm
  intro p q
  unfold exi_101
  have h5 : a i * (a p * D (a q) - a q * D (a p)) = 0 := by
    linear_combination a p * szp_100 q - a q * szp_100 p
  simpa [(hc i).2] using h5

theorem consequence_of_vanishing_minor [CharZero K] (hF : RegularDerivation D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    (hsum : ∑ i, U c a i = 0) {i j : Fin 4} (hij : i ≠ j) (mat_106 : exi_101 D a i j = 0) :
    ∀ p q, exi_101 D a p q = 0 := by
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at mat_106 hij ⊢ <;>
  first
    | exact absurd rfl hij
    | exact exists_quartic_duplication_matrix D hF c a hc hoff (k := 0) (l := 1) (by decide) (by decide)
        (by linear_combination hsum) mat_106
    | exact exists_quartic_duplication_matrix D hF c a hc hoff (k := 0) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) mat_106
    | exact exists_quartic_duplication_matrix D hF c a hc hoff (k := 0) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) mat_106
    | exact exists_quartic_duplication_matrix D hF c a hc hoff (k := 1) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) mat_106
    | exact exists_quartic_duplication_matrix D hF c a hc hoff (k := 1) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) mat_106
    | exact exists_quartic_duplication_matrix D hF c a hc hoff (k := 2) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) mat_106

def exists_auxiliary_polynomial_degree_bound (x y z : F) : F :=
  x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
    z * (D x * D (D y) - D y * D (D x))

def coordinate_reduction_hom (t : F) : F := t * D t

def coordinate_reduction_map (t : F) : F := 7 * D t ^ 2 + t * D (D t)

def quadratic_forms_eq_sum_embeddings (x y z : F) : F :=
  x ^ 2 * (coordinate_reduction_hom D y * coordinate_reduction_map D z - coordinate_reduction_hom D z * coordinate_reduction_map D y) - y ^ 2 * (coordinate_reduction_hom D x * coordinate_reduction_map D z - coordinate_reduction_hom D z * coordinate_reduction_map D x) +
    z ^ 2 * (coordinate_reduction_hom D x * coordinate_reduction_map D y - coordinate_reduction_hom D y * coordinate_reduction_map D x)

theorem derivation_seventh_power (x : F) : D (x ^ 7) = 7 * x ^ 6 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem deriv_const_mul_pow_eight (c : K) (x : F) :
    D (algebraMap K F c * x ^ 8) = algebraMap K F (8 * c) * (x ^ 7 * D x) := by
  rw [derivation_const_mul_1, derivation_pow_eight_1, map_mul, map_ofNat]; ring

theorem deriv_scaled_seventh_mul_deriv (c : K) (x : F) : D (algebraMap K F (8 * c) * (x ^ 7 * D x)) =
    algebraMap K F (8 * c) * (x ^ 7 * D (D x) + D x * (7 * x ^ 6 * D x)) := by
  rw [derivation_const_mul_1, derivative_mul_antidiagonal, derivation_seventh_power]

theorem octic_product_identity (complex_of_rooted_direction_system exists_residue_unit_generator prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : K) (x y z : F) :
    exists_auxiliary_polynomial_degree_bound D (algebraMap K F complex_of_rooted_direction_system * x ^ 8) (algebraMap K F exists_residue_unit_generator * y ^ 8) (algebraMap K F prime_dvd_of_deriv_eq_zero_of_residue_eq_zero * z ^ 8) =
      64 * algebraMap K F (complex_of_rooted_direction_system * exists_residue_unit_generator * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero) * (x * y * z) ^ 6 * quadratic_forms_eq_sum_embeddings D x y z := by
  unfold exists_auxiliary_polynomial_degree_bound quadratic_forms_eq_sum_embeddings coordinate_reduction_hom coordinate_reduction_map
  rw [deriv_const_mul_pow_eight, deriv_const_mul_pow_eight, deriv_const_mul_pow_eight, deriv_scaled_seventh_mul_deriv, deriv_scaled_seventh_mul_deriv, deriv_scaled_seventh_mul_deriv]
  simp only [map_mul, map_ofNat]
  ring

theorem auxiliary_determinant_swap (x0 x1 deformed_anticommutator cubic_parameter_bound : F) (h : x0 + x1 + deformed_anticommutator + cubic_parameter_bound = 0) :
    exists_auxiliary_polynomial_degree_bound D x0 x1 cubic_parameter_bound = -exists_auxiliary_polynomial_degree_bound D x0 x1 deformed_anticommutator ∧ exists_auxiliary_polynomial_degree_bound D x0 deformed_anticommutator cubic_parameter_bound = exists_auxiliary_polynomial_degree_bound D x0 x1 deformed_anticommutator ∧
      exists_auxiliary_polynomial_degree_bound D x1 deformed_anticommutator cubic_parameter_bound = -exists_auxiliary_polynomial_degree_bound D x0 x1 deformed_anticommutator := by
  rw [show cubic_parameter_bound = -(x0 + x1 + deformed_anticommutator) by linear_combination h]
  unfold exists_auxiliary_polynomial_degree_bound
  simp only [map_neg, map_add]
  refine ⟨by ring, by ring, by ring⟩

theorem quadratic_form_scale (h x y z : F) : quadratic_forms_eq_sum_embeddings D (h * x) (h * y) (h * z) = h ^ 6 * quadratic_forms_eq_sum_embeddings D x y z := by
  unfold quadratic_forms_eq_sum_embeddings coordinate_reduction_hom coordinate_reduction_map
  simp only [derivative_mul_antidiagonal, map_add]
  ring

theorem quadratic_determinant_expansion (x y z : F) : quadratic_forms_eq_sum_embeddings D x y z =
    x ^ 2 * (coordinate_reduction_hom D y * coordinate_reduction_map D z) + -(x ^ 2 * (coordinate_reduction_hom D z * coordinate_reduction_map D y)) + -(y ^ 2 * (coordinate_reduction_hom D x * coordinate_reduction_map D z)) +
      y ^ 2 * (coordinate_reduction_hom D z * coordinate_reduction_map D x) + z ^ 2 * (coordinate_reduction_hom D x * coordinate_reduction_map D y) + -(z ^ 2 * (coordinate_reduction_hom D y * coordinate_reduction_map D x)) := by
  unfold quadratic_forms_eq_sum_embeddings; ring

theorem valuation_signed_sum_le (u : Valuation F Γ) {M : Γ} (t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction : F) (h1 : u t1 ≤ M)
    (h2 : u t2 ≤ M) (h3 : u matrix_submodule_bound_combined ≤ M) (h4 : u integral_base_of_positive_level ≤ M) (h5 : u valuation_of_lie_reduction_1 ≤ M) (abv_100 : u polynomial_criterion_of_valuation_reduction ≤ M) :
    u (t1 + -t2 + -matrix_submodule_bound_combined + integral_base_of_positive_level + valuation_of_lie_reduction_1 + -polynomial_criterion_of_valuation_reduction) ≤ M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u matrix_submodule_bound_combined, ← Valuation.map_neg u polynomial_criterion_of_valuation_reduction] at *
  exact u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le h1 h2) h3) h4) h5) abv_100

theorem valuation_signed_sum_lt (u : Valuation F Γ) {M : Γ} (t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction : F) (h1 : u t1 < M)
    (h2 : u t2 < M) (h3 : u matrix_submodule_bound_combined < M) (h4 : u integral_base_of_positive_level < M) (h5 : u valuation_of_lie_reduction_1 < M) (abv_100 : u polynomial_criterion_of_valuation_reduction < M) :
    u (t1 + -t2 + -matrix_submodule_bound_combined + integral_base_of_positive_level + valuation_of_lie_reduction_1 + -polynomial_criterion_of_valuation_reduction) < M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u matrix_submodule_bound_combined, ← Valuation.map_neg u polynomial_criterion_of_valuation_reduction] at *
  exact u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt h1 h2) h3) h4) h5) abv_100

theorem integral_mul_shift_bound [CharZero K] {u : Valuation F Γ} (hu : Place_1 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {p q r : F} (hp : u p ≤ 1) (hr : u r ≤ 1) :
    u (p ^ 2 * (coordinate_reduction_hom D q * coordinate_reduction_map D r)) ≤ u p * (u q * u (D q)) := by
  have h2 : u (coordinate_reduction_map D r) ≤ 1 := by
    unfold coordinate_reduction_map
    apply u.map_add_le
    · have h7 : u (7 : F) = 1 := by
        have := valuation_nat_cast_eq_one_of_place hu (n := 7) (by norm_num); simpa using this
      rw [map_mul, h7, one_mul, map_pow]
      exact pow_le_one' (hreg r hr) _
    · rw [map_mul]; exact mul_le_one' hr (hreg _ (hreg r hr))
  rw [map_mul, map_mul, map_pow]
  unfold coordinate_reduction_hom
  rw [map_mul]
  calc u p ^ 2 * (u q * u (D q) * u (coordinate_reduction_map D r)) ≤ u p * (u q * u (D q) * 1) := by
        apply mul_le_mul' _ (mul_le_mul_of_nonneg_left h2 zero_le)
        rw [sq]; exact mul_le_of_le_one_right' hp
    _ = u p * (u q * u (D q)) := by rw [mul_one]

theorem valuation_derivative_expression_le [CharZero K] {u : Valuation F Γ} (hu : Place_1 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) ≤ M) (h2 : u x * (u z * u (D z)) ≤ M)
    (h3 : u y * (u x * u (D x)) ≤ M) (h4 : u y * (u z * u (D z)) ≤ M)
    (h5 : u z * (u x * u (D x)) ≤ M) (abv_100 : u z * (u y * u (D y)) ≤ M) : u (quadratic_forms_eq_sum_embeddings D x y z) ≤ M := by
  rw [quadratic_determinant_expansion]
  exact valuation_signed_sum_le u _ _ _ _ _ _ ((integral_mul_shift_bound D hu hreg hx hz).trans h1)
    ((integral_mul_shift_bound D hu hreg hx hy).trans h2) ((integral_mul_shift_bound D hu hreg hy hz).trans h3)
    ((integral_mul_shift_bound D hu hreg hy hx).trans h4) ((integral_mul_shift_bound D hu hreg hz hy).trans h5)
    ((integral_mul_shift_bound D hu hreg hz hx).trans abv_100)

theorem derivative_product_estimate [CharZero K] {u : Valuation F Γ} (hu : Place_1 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) < M) (h2 : u x * (u z * u (D z)) < M)
    (h3 : u y * (u x * u (D x)) < M) (h4 : u y * (u z * u (D z)) < M)
    (h5 : u z * (u x * u (D x)) < M) (abv_100 : u z * (u y * u (D y)) < M) : u (quadratic_forms_eq_sum_embeddings D x y z) < M := by
  rw [quadratic_determinant_expansion]
  exact valuation_signed_sum_lt u _ _ _ _ _ _ ((integral_mul_shift_bound D hu hreg hx hz).trans_lt h1)
    ((integral_mul_shift_bound D hu hreg hx hy).trans_lt h2) ((integral_mul_shift_bound D hu hreg hy hz).trans_lt h3)
    ((integral_mul_shift_bound D hu hreg hy hx).trans_lt h4) ((integral_mul_shift_bound D hu hreg hz hy).trans_lt h5)
    ((integral_mul_shift_bound D hu hreg hz hx).trans_lt abv_100)

theorem mul_lt_one_of_left {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hb (zero_le (a := a))) ha

theorem mul_lt_one_of_right {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact mul_lt_one_of_left hb ha

theorem determinant_scaling_formula (h x y z : F) : exists_auxiliary_polynomial_degree_bound D (h * x) (h * y) (h * z) = h ^ 3 * exists_auxiliary_polynomial_degree_bound D x y z := by
  unfold exists_auxiliary_polynomial_degree_bound
  simp only [derivative_mul_antidiagonal, map_add]
  ring

theorem exists_polynomial_relation_of_finrank_lt (hF : RegularDerivation D) {x y z : F} (hx : x ≠ 0) (hw : exists_auxiliary_polynomial_degree_bound D x y z = 0) :
    (∃ l : K, y = algebraMap K F l * x) ∨
      ∃ k m : K, z = algebraMap K F k * y + algebraMap K F m * x := by
  set v1 := y / x
  set v2 := z / x
  have specialize_coefficients : y = x * v1 := by simp only [v1]; field_simp
  have specialize_integer_variables : z = x * v2 := by simp only [v2]; field_simp
  have exists_norm_reduction : D v1 * D (D v2) - D v2 * D (D v1) = 0 := by
    have := determinant_scaling_formula D x 1 v1 v2
    rw [mul_one, ← specialize_coefficients, ← specialize_integer_variables, hw] at this
    unfold exists_auxiliary_polynomial_degree_bound at this
    rw [Derivation.map_one_eq_zero, map_zero] at this
    have h3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
    have : x ^ 3 * (D v1 * D (D v2) - D v2 * D (D v1)) = 0 := by linear_combination -this
    simpa [h3] using this
  by_cases h1 : D v1 = 0
  · obtain ⟨l, hl⟩ := hF.ker _ h1
    left; exact ⟨l, by rw [specialize_coefficients, ← hl]; ring⟩
  · right
    have hr : D (D v2 / D v1) = 0 := by
      have e : D v2 = D v2 / D v1 * D v1 := by field_simp
      have e2 := congrArg D e
      rw [derivative_mul_antidiagonal] at e2
      have spe_100 : D v1 * (D v2 / D v1) = D v2 := by field_simp
      have : D v1 * D v1 * D (D v2 / D v1) = 0 := by
        linear_combination (-(D v1)) * e2 + exists_norm_reduction - D (D v1) * spe_100
      simpa [h1] using this
    obtain ⟨k, hk⟩ := hF.ker _ hr
    have hs : D (v2 - algebraMap K F k * v1) = 0 := by
      rw [map_sub, derivation_const_mul_1, ← hk, div_mul_cancel₀ _ h1, sub_self]
    obtain ⟨m, hm⟩ := hF.ker _ hs
    exact ⟨k, m, by rw [specialize_integer_variables, specialize_coefficients, show v2 = algebraMap K F k * v1 + algebraMap K F m by
      rw [← hm]; ring]; ring⟩

def G (c : Fin 4 → K) (a : Fin 4 → F) : F :=
  exists_auxiliary_polynomial_degree_bound D (U c a 0) (U c a 1) (U c a 2) / (a 0 * a 1 * a 2 * a 3) ^ 6

theorem normalized_octic_determinant_identity (c : Fin 4 → K) (a : Fin 4 → F) {x y z m : Fin 4} (hm : a m ≠ 0)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    exists_auxiliary_polynomial_degree_bound D (U c a x) (U c a y) (U c a z) / (a x * a y * a z * a m) ^ 6 =
      64 * algebraMap K F (c x * c y * c z) * quadratic_forms_eq_sum_embeddings D (a x / a m) (a y / a m) (a z / a m) := by
  unfold U
  rw [octic_product_identity]
  have := quadratic_form_scale D (a m) (a x / a m) (a y / a m) (a z / a m)
  have e : ∀ t : F, a m * (t / a m) = t := fun t => by field_simp
  rw [e, e, e] at this
  rw [this]
  field_simp

theorem exists_distinct_complement_triple [CharZero K] {u : Valuation F Γ} (hu : Place_1 K u) (c : Fin 4 → K) (a : Fin 4 → F)
    (hca : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hsum : ∑ i, U c a i = 0) (m : Fin 4) :
    ∃ x y z : Fin 4, (x ≠ m ∧ y ≠ m ∧ z ≠ m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      u (G D c a) = u (quadratic_forms_eq_sum_embeddings D (a x / a m) (a y / a m) (a z / a m)) := by
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨tez_100, twm_100, analytic_tensor_entry⟩ := auxiliary_determinant_swap D _ _ _ _ hsum
  have com_102 : ∀ x y z : Fin 4, (exists_auxiliary_polynomial_degree_bound D (U c a x) (U c a y) (U c a z) =
      exists_auxiliary_polynomial_degree_bound D (U c a 0) (U c a 1) (U c a 2) ∨ exists_auxiliary_polynomial_degree_bound D (U c a x) (U c a y) (U c a z) =
      -exists_auxiliary_polynomial_degree_bound D (U c a 0) (U c a 1) (U c a 2)) → a 0 * a 1 * a 2 * a 3 = a x * a y * a z * a m →
      u (G D c a) = u (quadratic_forms_eq_sum_embeddings D (a x / a m) (a y / a m) (a z / a m)) := by
    intro x y z hw hp
    have h_le_83 : u (64 * algebraMap K F (c x * c y * c z)) = 1 := by
      have h1 : u (64 : F) = 1 := by
        have := valuation_nat_cast_eq_one_of_place hu (n := 64) (by norm_num); simpa using this
      rw [map_mul, h1, one_mul]
      exact rat_func_valuation_constant_eq_one hu (mul_ne_zero (mul_ne_zero (hca x).1 (hca y).1) (hca z).1)
    have ht := normalized_octic_determinant_identity D c a (hca m).2 (hca x).2 (hca y).2 (hca z).2
    unfold G
    rw [hp]
    rcases hw with h | h
    · rw [← h, ht, map_mul, h_le_83, one_mul]
    · rw [show exists_auxiliary_polynomial_degree_bound D (U c a 0) (U c a 1) (U c a 2) = -exists_auxiliary_polynomial_degree_bound D (U c a x) (U c a y) (U c a z) by
        rw [h, neg_neg], neg_div, Valuation.map_neg, ht, map_mul, h_le_83, one_mul]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · exact ⟨1, 2, 3, by decide, com_102 1 2 3 (Or.inr analytic_tensor_entry) (by ring)⟩
  · exact ⟨0, 2, 3, by decide, com_102 0 2 3 (Or.inl twm_100) (by ring)⟩
  · exact ⟨0, 1, 3, by decide, com_102 0 1 3 (Or.inr tez_100) (by ring)⟩
  · exact ⟨0, 1, 2, by decide, com_102 0 1 2 (Or.inl rfl) (by ring)⟩

theorem exists_simultaneous_valuation_witness : ∀ x y z m i j : Fin 4, x ≠ m → y ≠ m → z ≠ m → x ≠ y → x ≠ z → y ≠ z →
    i ≠ j → i ≠ m → j ≠ m → ((x = i ∨ x = j) ∧ (y = i ∨ y = j)) ∨
      ((x = i ∨ x = j) ∧ (z = i ∨ z = j)) ∨ ((y = i ∨ y = j) ∧ (z = i ∨ z = j)) := by
  decide

theorem minor_eq_zero_of_proportional [CharZero K] (c : Fin 4 → K) (a : Fin 4 → F) {i j : Fin 4} (hc : c j ≠ 0)
    (ha : a j ≠ 0) {l : K} (h : U c a j = algebraMap K F l * U c a i) : exi_101 D a i j = 0 := by
  have := char_zero_of_field_extension_1 (K := K) (F := F)
  have e1 := congrArg D h
  unfold U at h e1
  rw [deriv_const_mul_pow_eight, derivation_const_mul_1, deriv_const_mul_pow_eight] at e1
  simp only [map_mul, map_ofNat] at e1
  have e : 8 * algebraMap K F (c j) * a j ^ 7 * exi_101 D a i j = 0 := by
    unfold exi_101; linear_combination a i * e1 - 8 * D (a i) * h
  simpa [hc, ha] using e

theorem valuation_quotient_le_one {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s ≤ u t) : u (s / t) ≤ 1 :=
  le_one_of_mul_le_left_1 ((Valuation.ne_zero_iff u).2 ht) (by rw [← map_mul, mul_div_cancel₀ _ ht]; exact h)

theorem valuation_div_lt_one_of_lt_1 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s < u t) : u (s / t) < 1 := by
  by_contra h1
  push Not at h1
  have : u t * 1 ≤ u t * u (s / t) := mul_le_mul_of_nonneg_left h1 zero_le
  rw [mul_one, ← map_mul, mul_div_cancel₀ _ ht] at this
  exact absurd h (not_lt.2 this)

end matrix_finset_of_valuation

theorem matrix_finset_of_valuation : wronskian_product_span_inclusion := by
  intro K F _ _ _ _ D c a hF hca hsum hoff h_loc_6271
  have h_loc_1684 : ∑ i, matrix_finset_of_valuation.U c a i = 0 := hsum
  have h_ne_zero_716 : ∀ i j, i ≠ j → matrix_finset_of_valuation.U c a i + matrix_finset_of_valuation.U c a j ≠ 0 := hoff
  have mat_106 : ∀ i j, i ≠ j → exi_101 D a i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨p, q, hpq⟩ := h_loc_6271
    exact hpq (matrix_finset_of_valuation.consequence_of_vanishing_minor D hF c a hca h_ne_zero_716 h_loc_1684 hij h0 p q)
  have hmax : ∀ u : Valuation F Γ, ∃ m, ∀ i, u (a i) ≤ u (a m) := by
    intro u
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => u (a i))
      Finset.univ_nonempty
    exact ⟨m, fun i => hm i (Finset.mem_univ i)⟩
  have h_le_7224 : ∀ u, Place_1 K u → u (matrix_finset_of_valuation.G D c a) ≤ 1 := by
    intro u hu
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, wed_100⟩ := matrix_finset_of_valuation.exists_distinct_complement_triple D hu c a hca h_loc_1684 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => matrix_finset_of_valuation.valuation_quotient_le_one (hca m).2 (hm i)
    have hr := hF.reg u hu
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) ≤ 1 :=
      fun p q => mul_le_one' (hb p) (mul_le_one' (hb q) (hr _ (hb q)))
    rw [wed_100]
    exact matrix_finset_of_valuation.valuation_derivative_expression_le D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x) (hp y z)
      (hp z x) (hp z y)
  obtain ⟨κ, hκ⟩ := hF.const _ h_le_7224
  have hne_106 : matrix_finset_of_valuation.G D c a ≠ 0 := by
    intro h0
    have hw : matrix_finset_of_valuation.exists_auxiliary_polynomial_degree_bound D (matrix_finset_of_valuation.U c a 0) (matrix_finset_of_valuation.U c a 1)
        (matrix_finset_of_valuation.U c a 2) = 0 := by
      unfold matrix_finset_of_valuation.G at h0
      rw [div_eq_zero_iff] at h0
      refine h0.resolve_right (pow_ne_zero _ ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hca 0).2 (hca 1).2) (hca 2).2) (hca 3).2
    have h_loc_10578 : matrix_finset_of_valuation.U c a 0 ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (hca 0).1) (pow_ne_zero _ (hca 0).2)
    rcases matrix_finset_of_valuation.exists_polynomial_relation_of_finrank_lt D hF h_loc_10578 hw with ⟨l, hl⟩ | ⟨k, m, global_bound_of_local_estimates_1⟩
    · exact mat_106 0 1 (by decide) (matrix_finset_of_valuation.minor_eq_zero_of_proportional D c a (hca 1).1 (hca 1).2 hl)
    · by_cases hm : m = 0
      · rw [hm, map_zero, zero_mul, add_zero] at global_bound_of_local_estimates_1
        exact mat_106 1 2 (by decide) (matrix_finset_of_valuation.minor_eq_zero_of_proportional D c a (hca 2).1 (hca 2).2 global_bound_of_local_estimates_1)
      by_cases hk : k = 0
      · rw [hk, map_zero, zero_mul, zero_add] at global_bound_of_local_estimates_1
        exact mat_106 0 2 (by decide) (matrix_finset_of_valuation.minor_eq_zero_of_proportional D c a (hca 2).1 (hca 2).2 global_bound_of_local_estimates_1)
      obtain ⟨t, -⟩ := matrix_finset_of_valuation.prime_power_modulus_comparison D hF (mul_ne_zero hm (hca 0).1)
        (mul_ne_zero hk (hca 1).1) (neg_ne_zero.2 (hca 2).1) (hca 0).2 (hca 1).2 (hca 2).2
        (by unfold matrix_finset_of_valuation.U at global_bound_of_local_estimates_1; simp only [map_mul, map_neg]; linear_combination -global_bound_of_local_estimates_1)
      exact mat_106 0 1 (by decide) (by unfold exi_101; rw [t, sub_self])
  have h_loc_8506 : κ ≠ 0 := by rintro rfl; rw [map_zero] at hκ; exact hne_106 hκ
  have hu1 : ∀ u, Place_1 K u → u (matrix_finset_of_valuation.G D c a) = 1 := fun u hu => by
    rw [hκ]; exact matrix_finset_of_valuation.rat_func_valuation_constant_eq_one hu h_loc_8506
  refine ⟨mat_106, ?_, ?_⟩
  · intro u hu i j hij
    obtain ⟨m, hm⟩ := hmax u
    have hnA : n746359 u a = u (a m) :=
      le_antisymm (Finset.sup_le fun i _ => hm i) (Finset.le_sup (f := fun i => u (a i))
        (Finset.mem_univ m))
    rw [hnA]
    apply le_antisymm (max_le (hm i) (hm j))
    by_contra hlt
    push Not at hlt
    have hi := max_lt_iff.1 hlt
    have has_fderiv_at_im_of_has_deriv_at : i ≠ m := by rintro rfl; exact lt_irrefl _ hi.1
    have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hi.2
    obtain ⟨x, y, z, ⟨h1, h2, h3, h4, h5, abv_100⟩, wed_100⟩ := matrix_finset_of_valuation.exists_distinct_complement_triple D hu c a hca h_loc_1684 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => matrix_finset_of_valuation.valuation_quotient_le_one (hca m).2 (hm i)
    have hs : ∀ p, (p = i ∨ p = j) → u (a p / a m) < 1 := by
      rintro p (rfl | rfl)
      · exact matrix_finset_of_valuation.valuation_div_lt_one_of_lt_1 (hca m).2 hi.1
      · exact matrix_finset_of_valuation.valuation_div_lt_one_of_lt_1 (hca m).2 hi.2
    have hr := hF.reg u hu
    have hp : ∀ p q, ((p = i ∨ p = j) ∨ (q = i ∨ q = j)) →
        u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := by
      rintro p q (hq | hq)
      · exact matrix_finset_of_valuation.mul_lt_one_of_left (hs p hq) (mul_le_one' (hb q) (hr _ (hb q)))
      · exact matrix_finset_of_valuation.mul_lt_one_of_right (hb p)
          (matrix_finset_of_valuation.mul_lt_one_of_left (hs q hq) (hr _ (hb q)))
    have h_lt_299 : u (matrix_finset_of_valuation.quadratic_forms_eq_sum_embeddings D (a x / a m) (a y / a m) (a z / a m)) < 1 := by
      rcases matrix_finset_of_valuation.exists_simultaneous_valuation_witness x y z m i j h1 h2 h3 h4 h5 abv_100 hij has_fderiv_at_im_of_has_deriv_at hjm with
        ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · exact matrix_finset_of_valuation.derivative_product_estimate D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inr hx))
          (hp _ _ (Or.inr hy))
      · exact matrix_finset_of_valuation.derivative_product_estimate D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inr hx)) (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
      · exact matrix_finset_of_valuation.derivative_product_estimate D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inr hy))
          (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
    rw [← wed_100, hu1 u hu] at h_lt_299
    exact lt_irrefl _ h_lt_299
  · intro u hu
    by_contra hno
    push Not at hno
    have hr := hF.reg u hu
    have hD : ∀ g, u g ≤ 1 → u (D g) < 1 := fun g hg => lt_of_le_of_ne (hr g hg) (hno g hg)
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, wed_100⟩ := matrix_finset_of_valuation.exists_distinct_complement_triple D hu c a hca h_loc_1684 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => matrix_finset_of_valuation.valuation_quotient_le_one (hca m).2 (hm i)
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := fun p q =>
      matrix_finset_of_valuation.mul_lt_one_of_right (hb p) (matrix_finset_of_valuation.mul_lt_one_of_right (hb q) (hD _ (hb q)))
    have h_lt_299 := matrix_finset_of_valuation.derivative_product_estimate D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x)
      (hp y z) (hp z x) (hp z y)
    rw [← wed_100, hu1 u hu] at h_lt_299
    exact lt_irrefl _ h_lt_299

end w_arith.ExtValProp
