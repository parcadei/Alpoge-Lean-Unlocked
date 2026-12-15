module
public import P.NumberFieldLocalEstimate_M69495

@[expose] public section

namespace Corollaries_1.PrimePolynomial_2

open Corollaries_1 AbcStatement_1 Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

section Reduce

variable {K : Type} [Field K] (χ : prime_complex_subring p →+* K)

noncomputable def prime_local_projector (z : ℂ) : K :=
  if h : z ∈ prime_complex_subring p then χ ⟨z, h⟩ else 0

theorem local_projector_apply {z : ℂ} (h : z ∈ prime_complex_subring p) : prime_local_projector χ z = χ ⟨z, h⟩ := by
  simp [prime_local_projector, h]

theorem projector_add {z w : ℂ} (hz : z ∈ prime_complex_subring p) (hw : w ∈ prime_complex_subring p) :
    prime_local_projector χ (z + w) = prime_local_projector χ z + prime_local_projector χ w := by
  rw [local_projector_apply χ (add_mem hz hw), local_projector_apply χ hz, local_projector_apply χ hw, ← map_add]
  rfl

theorem local_projector_mul {z w : ℂ} (hz : z ∈ prime_complex_subring p) (hw : w ∈ prime_complex_subring p) :
    prime_local_projector χ (z * w) = prime_local_projector χ z * prime_local_projector χ w := by
  rw [local_projector_apply χ (mul_mem hz hw), local_projector_apply χ hz, local_projector_apply χ hw, ← map_mul]
  rfl

theorem prime_local_projector_nat_cast (m : ℕ) : prime_local_projector χ (m : ℂ) = m := by
  rw [local_projector_apply χ (natCast_mem _ m), ← map_natCast χ m]
  rfl

theorem local_projector_int_cast (m : ℤ) : prime_local_projector χ (m : ℂ) = m := by
  rw [local_projector_apply χ (intCast_mem _ m), ← map_intCast χ m]
  rfl

theorem prime_local_projector_zero : prime_local_projector χ 0 = 0 := by exact_mod_cast prime_local_projector_nat_cast χ 0

theorem prime_local_projector_one_1 : prime_local_projector χ 1 = 1 := by exact_mod_cast prime_local_projector_nat_cast χ 1

theorem prime_local_projector_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ t, f i ∈ prime_complex_subring p) :
    prime_local_projector χ (∑ i ∈ t, f i) = ∑ i ∈ t, prime_local_projector χ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [prime_local_projector_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      projector_add χ (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Reduce

theorem std_add_char_one_mem : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ prime_complex_subring p := by
  unfold prime_complex_subring
  exact Subring.subset_closure (Set.mem_singleton _)

theorem residue_character_add (s t : ZMod p) : residue_character_1 (s + t) = residue_character_1 s * residue_character_1 t := by
  simp only [residue_character_1, mul_add, AddChar.map_add_eq_mul]

theorem residue_character_zero : residue_character_1 (0 : ZMod p) = 1 := by
  simp [residue_character_1]

theorem residue_character_mem (t : ZMod p) : residue_character_1 t ∈ prime_complex_subring p := by
  have h : residue_character_1 t = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ ((48 : ZMod p)⁻¹ * t).val := by
    rw [residue_character_1, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h]
  exact pow_mem std_add_char_one_mem _

theorem character_mul_neg_1 (t : ZMod p) : residue_character_1 t * residue_character_1 (-t) = 1 := by
  rw [← residue_character_add, add_neg_cancel, residue_character_zero]

theorem sum_residue_character_zero (h_loc_7837 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, residue_character_1 t = 0 := by
  have eva_108 : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero h_loc_7837)
  simpa [AddChar.mulShift_apply, residue_character_1] using AddChar.sum_eq_zero_of_ne_one eva_108

theorem ideal_galois_pair_property {z : ℂ} (hz : z ∈ prime_complex_subring p) :
    starRingEnd ℂ z ∈ prime_complex_subring p := by
  have hgen : starRingEnd ℂ (ZMod.stdAddChar (1 : ZMod p)) ∈ prime_complex_subring p := by
    rw [← AddChar.map_neg_eq_conj]
    have h : (ZMod.stdAddChar (-1 : ZMod p) : ℂ) =
        (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (-1 : ZMod p).val := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [h]
    exact pow_mem std_add_char_one_mem _
  have is_unit_of_matrix_base_change : (prime_complex_subring p).map (starRingEnd ℂ) ≤ prime_complex_subring p := by
    unfold prime_complex_subring
    rw [RingHom.map_closure, Subring.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
    exact hgen
  exact is_unit_of_matrix_base_change ⟨z, hz, rfl⟩

theorem tensor_action_mul (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (f : (Fin 3 → ZMod p) → ℂ) : tensor_action_1 ρ (g * h) f = tensor_action_1 ρ g (tensor_action_1 ρ h f) := by
  funext x
  simp only [tensor_action_1, map_mul, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun y _ => by rw [Finset.prod_univ_sum]]
  simp only [Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

def bounded_residue_lifts (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem bounded_residue_lifts_card_bounds {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (bounded_residue_lifts n).card ≤ 36 ∧ 0 < (bounded_residue_lifts n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem dvd_sum_three_weights {n : ℕ} {w : Fin 3 → ℤ} : w ∈ bounded_residue_lifts n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [bounded_residue_lifts, Fintype.mem_piFinset]

theorem mem_bounded_residue_lifts {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (abv_100 : (6 : ℤ) ∣ ∑ i, w i) : w ∈ bounded_residue_lifts n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw abv_100
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine dvd_sum_three_weights.2 ⟨fun i => ?_, hw, abv_100⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem bounded_residue_lifts_injective (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ bounded_residue_lifts n)
    (hw' : w' ∈ bounded_residue_lifts n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (dvd_sum_three_weights.1 hw).1 i
  have b' := (dvd_sum_three_weights.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem sign_of_bounded_residue_lift {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ)
    {w : Fin 3 → ℤ} (hw : w ∈ bounded_residue_lifts n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, abv_100⟩ := dvd_sum_three_weights.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using abv_100, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem residue_weight_eq_sum_lifts {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : modular_weight_condition_1 n κ) (x : Fin 3 → ZMod p) :
    residue_triple_sum n κ x = ∑ w ∈ bounded_residue_lifts n, if (fun i => (w i : ZMod p)) = x then κ w else 0 := by
  classical
  unfold residue_triple_sum
  have combine_arithmetic_bounds : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), κ w) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then κ w else 0 := fun w => finsum_eq_if
  simp_rw [combine_arithmetic_bounds]
  rw [finsum_eq_sum_of_support_subset (s := bounded_residue_lifts n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (dvd_sum_three_weights.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, h_loc_22227⟩ := hw
    refine mem_bounded_residue_lifts hn hsq ?_
    have h := hκ.1 w
    have eva_108 : κ w ^ 2 ≠ 0 := pow_ne_zero 2 h_loc_22227
    rw [h] at eva_108
    by_contra abv_100
    exact eva_108 (ite_eq_right_iff.2 fun hc => absurd hc.1 abv_100)

section Cube

variable {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem tensor_action_on_sphere (hρ : representation_condition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    tensor_action_1 ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * φ y) *
      residue_character_1 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have analytic_geometry : ρ g 0 0 = C := by rw [hC]; simp [residue_character_zero]
  unfold tensor_action_1
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [analytic_geometry]
  simp only [hC, Fin.prod_univ_three]
  have key : residue_character_1 ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      residue_character_1 ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      residue_character_1 ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      residue_character_1 (g 1 1 * ν / g 1 0) * residue_character_1 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← residue_character_add, ← residue_character_add, ← residue_character_add]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem tensor_action_eq_zero (hρ : representation_condition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    tensor_action_1 ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold tensor_action_1
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi), zero_mul]

theorem prime_mul_entry_norm_sq_eq_one (hρ : representation_condition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) :
    (p : ℂ) * (ρ g 0 0 * starRingEnd ℂ (ρ g 0 0)) = 1 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have analytic_geometry : ρ g 0 0 = C := by rw [hC]; simp [residue_character_zero]
  have h1 := congrFun (congrFun (hρ.1 g) 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h_loc_5629 : ∀ y, ρ g 0 y * (ρ g)ᴴ y 0 = C * starRingEnd ℂ C := fun y => by
    rw [Matrix.conjTranspose_apply, hC]
    simp only [star_mul', RCLike.star_def]
    have hw : ∀ t : ZMod p, residue_character_1 t * starRingEnd ℂ (residue_character_1 t) = 1 := fun t => by
      rw [residue_character_1, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    linear_combination (C * starRingEnd ℂ C) *
      hw ((g 0 0 * 0 ^ 2 - 2 * 0 * y + g 1 1 * y ^ 2) / g 1 0)
  simp only [h_loc_5629, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
  rw [analytic_geometry]
  exact h1

end Cube

theorem zmod_cast_ne_zero_of_pos_lt {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem exists_fiber_lower_left_ne_zero (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (trace_bound_of_entry_bounds : J.trace = 0) (hlo_156 : J 1 0 ≠ 0) : ∃ g ∈ special_linear_fiber J, g 1 0 ≠ 0 := by
  classical
  have h_loc_5274 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at trace_bound_of_entry_bounds
    linear_combination trace_bound_of_entry_bounds
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_cast_ne_zero_of_pos_lt (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_cast_ne_zero_of_pos_lt (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    change M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, h_loc_5274] <;> ring
  · change N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) hlo_156)

theorem trace_det_of_opposite_eigenvalues {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hp : p ≠ 2) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_loc_21236 : b ᵥ* J = -c • b) : J.trace = 0 ∧ J.det = -c ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have e1 := congrFun haJ 0
  have e2 := congrFun haJ 1
  have spe_100 := congrFun h_loc_21236 0
  have finite_prime_condition_of_max_valuation_diff := congrFun h_loc_21236 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
  have h_loc_19828 : (a 0 * b 1 - a 1 * b 0) * J 0 0 = c * (a 0 * b 1 + a 1 * b 0) := by
    linear_combination b 1 * e1 - a 1 * spe_100
  have h_loc_5274 : (a 0 * b 1 - a 1 * b 0) * J 1 1 = -c * (a 1 * b 0 + a 0 * b 1) := by
    linear_combination -b 0 * e2 + a 0 * finite_prime_condition_of_max_valuation_diff
  have hei_103 : (a 0 * b 1 - a 1 * b 0) * J 0 1 = 2 * c * a 1 * b 1 := by
    linear_combination b 1 * e2 - a 1 * finite_prime_condition_of_max_valuation_diff
  have hlo_156 : (a 0 * b 1 - a 1 * b 0) * J 1 0 = -2 * c * a 0 * b 0 := by
    linear_combination -b 0 * e1 + a 0 * spe_100
  have hd : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_loc_19828 hei_103 hlo_156
    have s1 : a 0 * b 1 + a 1 * b 0 = 0 := (mul_eq_zero.mp h_loc_19828.symm).resolve_left hc
    have h_loc_15894 : a 0 * b 1 = 0 := by
      have h' : 2 * (a 0 * b 1) = 0 := by linear_combination s1 + h0
      exact (mul_eq_zero.mp h').resolve_left h2
    have h_le_6935 : a 1 * b 0 = 0 := by linear_combination s1 - h_loc_15894
    have h_loc_2668 : a 1 * b 1 = 0 := by
      have h' : (2 * c) * (a 1 * b 1) = 0 := by linear_combination -hei_103
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    have h_loc_8333 : a 0 * b 0 = 0 := by
      have h' : (2 * c) * (a 0 * b 0) = 0 := by linear_combination hlo_156
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    apply hb
    by_cases ha0 : a 0 = 0
    · have harnack_imaginary_part : a 1 ≠ 0 := by
        intro harnack_imaginary_part
        apply ha
        ext i
        fin_cases i <;> simp [ha0, harnack_imaginary_part]
      ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp h_le_6935).resolve_left harnack_imaginary_part
      · simpa using (mul_eq_zero.mp h_loc_2668).resolve_left harnack_imaginary_part
    · ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp h_loc_8333).resolve_left ha0
      · simpa using (mul_eq_zero.mp h_loc_15894).resolve_left ha0
  constructor
  · rw [trace_fin_two]
    refine mul_left_cancel₀ hd ?_
    linear_combination h_loc_19828 + h_loc_5274
  · rw [det_fin_two]
    refine mul_left_cancel₀ (pow_ne_zero 2 hd) ?_
    linear_combination ((a 0 * b 1 - a 1 * b 0) * J 1 1) * h_loc_19828 +
      (c * (a 0 * b 1 + a 1 * b 0)) * h_loc_5274 - ((a 0 * b 1 - a 1 * b 0) * J 1 0) * hei_103 -
      (2 * c * a 1 * b 1) * hlo_156

theorem triangular_fiber_card_bound {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hlo_156 : J 1 0 ≠ 0)
    {R : Finset SL(2, ZMod p)} (hR : R ⊆ special_linear_fiber J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  have key : ∀ g ∈ R.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), g 1 0 = 0 ∧
      g 0 0 ^ 4 = 1 ∧ g 0 0 * g 1 1 = 1 ∧
      g 0 1 * J 1 0 = (g 0 0 ^ 2 - 1) * g 0 0 * J 0 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨h_loc_23712, hg10⟩ := hg
    have hN := hR h_loc_23712
    simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hN
    have dif_105 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h' := g.2
      rwa [det_fin_two] at h'
    rw [hg10, mul_zero, sub_zero] at dif_105
    rcases hN with h | h
    · have h_le_1706 := congrFun (congrFun h 0) 0
      have rational_representation_exists := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two] at h_le_1706 rational_representation_exists
      have h_loc_8636 : g 1 1 = g 0 0 :=
        mul_right_cancel₀ hlo_156 (by linear_combination rational_representation_exists - J 0 0 * hg10 + J 1 1 * hg10)
      have h_loc_17818 : g 0 1 * J 1 0 = 0 := by linear_combination h_le_1706 + J 0 1 * hg10
      have sq : g 0 0 ^ 2 = 1 := by linear_combination dif_105 - g 0 0 * h_loc_8636
      refine ⟨hg10, ?_, dif_105, ?_⟩
      · linear_combination (g 0 0 ^ 2 + 1) * sq
      · rw [h_loc_17818, sq]; ring
    · have h_le_1706 := congrFun (congrFun h 0) 0
      have rational_representation_exists := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at h_le_1706 rational_representation_exists
      have h_loc_8636 : g 1 1 = -g 0 0 :=
        mul_right_cancel₀ hlo_156 (by linear_combination rational_representation_exists - J 0 0 * hg10 - J 1 1 * hg10)
      have sq : g 0 0 ^ 2 = -1 := by
        linear_combination -dif_105 + g 0 0 * h_loc_8636
      refine ⟨hg10, ?_, dif_105, ?_⟩
      · linear_combination (g 0 0 ^ 2 - 1) * sq
      · linear_combination h_le_1706 - J 0 1 * hg10 - (g 0 0 * J 0 0) * sq
  calc (R.filter fun g => g 1 0 = 0).card
      ≤ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun g => g 0 0) ?_ ?_
        · intro g hg
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          rw [Polynomial.mem_nthRoots (by norm_num)]
          exact (key g hg).2.1
        · intro g hg h hh e
          obtain ⟨le_add_left_1, -, g_of_lefschetz_and_symmetric_operators, ad_mul_vec_mem⟩ := key g hg
          obtain ⟨h_le_6662, -, hd, hei_103⟩ := key h hh
          simp only at e
          have hg0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one g_of_lefschetz_and_symmetric_operators
          have h_loc_7921 : g 0 1 = h 0 1 := mul_right_cancel₀ hlo_156 (by rw [ad_mul_vec_mem, hei_103, e])
          have triple_pow_le_dyadic : g 1 1 = h 1 1 := mul_left_cancel₀ hg0 (by rw [g_of_lefschetz_and_symmetric_operators, e, hd])
          apply Subtype.ext
          rw [eta_fin_two g.1, eta_fin_two h.1]
          rw [e, h_loc_7921, triple_pow_le_dyadic, le_add_left_1, h_le_6662]
    _ ≤ 4 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 1)

theorem conjugate_mem_matrix_fiber (δ : SL(2, ZMod p)) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ special_linear_fiber J) :
    δ⁻¹ * g * δ ∈ special_linear_fiber ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) := by
  have hδ : δ.1 * (δ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  unfold special_linear_fiber at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  have e1 : (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (g.1 * J) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * J * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e2 : (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (J * g.1) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * J * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * g.1 * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  rcases hg with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Matrix.mul_neg, Matrix.neg_mul])

theorem tensor_action_finset_sum (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (h : SL(2, ZMod p)) {ι : Type*} (t : Finset ι) (f : ι → (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) :
    tensor_action_1 ρ h (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, tensor_action_1 ρ h (f i) x := by
  unfold tensor_action_1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end Corollaries_1.PrimePolynomial_2
