module
public import P.PadicClosureEmbedding_M65051
import P.PrimeResidueMatrixProperty_M42778
import P.PrimeCharacterConditionHolds_M52601
import P.LogHeightNatCastLeFinrankMulLog_M29282

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix
open scoped MatrixGroups

namespace number_field_integer_ideal_condition

section GradedCoefficientSystem

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (wed_100 : IsNonarchimedean v)

def finite_place_subring : Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    have ha' : v a ≤ 1 := ha
    have hb' : v b ≤ 1 := hb
    show v (a * b) ≤ 1
    rw [map_mul]
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (wed_100 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def finite_place_ideal : Ideal (finite_place_subring v wed_100) where
  carrier := {a | v a < 1}
  add_mem' {a b} ha hb := (wed_100 a b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    have ha' : v (a : L) < 1 := ha
    show v ((c : L) * a) < 1
    rw [map_mul]
    calc v c * v a ≤ 1 * v a := mul_le_mul_of_nonneg_right c.2 (v.nonneg _)
      _ < 1 := by rwa [one_mul]

theorem reduction_ideal_is_maximal : (finite_place_ideal v wed_100).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun I x hle hx hxI => ?_⟩
  · have h1 : v ((1 : finite_place_subring v wed_100) : L) < 1 := h
    simp at h1
  · have hx1 : v (x : L) = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : (x : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at hx1
      exact zero_ne_one hx1
    have hinv : (x : L)⁻¹ ∈ finite_place_subring v wed_100 := by
      show v (x : L)⁻¹ ≤ 1
      rw [map_inv₀, hx1, inv_one]
    have h1 : (1 : finite_place_subring v wed_100) = ⟨(x : L)⁻¹, hinv⟩ * x :=
      Subtype.ext (by simp [hx0])
    rw [h1]
    exact I.mul_mem_left _ hxI

instance : (finite_place_ideal v wed_100).IsMaximal := reduction_ideal_is_maximal v wed_100

abbrev exists_surjective_residue_map_1 : Type := finite_place_subring v wed_100 ⧸ finite_place_ideal v wed_100

noncomputable instance : Field (exists_surjective_residue_map_1 v wed_100) := Ideal.Quotient.field _

noncomputable def rational_functions_take_values_comp_spec : Subring ℂ := (finite_place_subring v wed_100).map L.subtype

theorem exists_preimage_of_relation_mem {z : ℂ} : z ∈ rational_functions_take_values_comp_spec v wed_100 ↔ ∃ a : L, v a ≤ 1 ∧ (a : ℂ) = z := by
  simp only [rational_functions_take_values_comp_spec, Subring.mem_map]
  rfl

noncomputable def residue_hom : rational_functions_take_values_comp_spec v wed_100 →+* exists_surjective_residue_map_1 v wed_100 :=
  (Ideal.Quotient.mk (finite_place_ideal v wed_100)).comp
    ((finite_place_subring v wed_100).equivMapOfInjective L.subtype Subtype.val_injective).symm.toRingHom

noncomputable def reduce (z : ℂ) : exists_surjective_residue_map_1 v wed_100 := by
  classical
  exact if h : z ∈ rational_functions_take_values_comp_spec v wed_100 then residue_hom v wed_100 ⟨z, h⟩ else 0

theorem reduce_eq_of_mem {z : ℂ} (h : z ∈ rational_functions_take_values_comp_spec v wed_100) : reduce v wed_100 z = residue_hom v wed_100 ⟨z, h⟩ := by
  simp [reduce, h]

theorem extension_power_compatibility {z w : ℂ} (hz : z ∈ rational_functions_take_values_comp_spec v wed_100) (hw : w ∈ rational_functions_take_values_comp_spec v wed_100) :
    reduce v wed_100 (z + w) = reduce v wed_100 z + reduce v wed_100 w := by
  rw [reduce_eq_of_mem v wed_100 (add_mem hz hw), reduce_eq_of_mem v wed_100 hz, reduce_eq_of_mem v wed_100 hw, ← map_add]
  rfl

theorem integer_coordinate_valuation_bound {z w : ℂ} (hz : z ∈ rational_functions_take_values_comp_spec v wed_100) (hw : w ∈ rational_functions_take_values_comp_spec v wed_100) :
    reduce v wed_100 (z * w) = reduce v wed_100 z * reduce v wed_100 w := by
  rw [reduce_eq_of_mem v wed_100 (mul_mem hz hw), reduce_eq_of_mem v wed_100 hz, reduce_eq_of_mem v wed_100 hw, ← map_mul]
  rfl

theorem reduce_one : reduce v wed_100 1 = 1 := by
  rw [reduce_eq_of_mem v wed_100 (one_mem _), ← map_one (residue_hom v wed_100)]
  rfl

theorem reduce_zero : reduce v wed_100 0 = 0 := by
  rw [reduce_eq_of_mem v wed_100 (zero_mem _), ← map_zero (residue_hom v wed_100)]
  rfl

theorem reduce_nat_cast (m : ℕ) : reduce v wed_100 (m : ℂ) = m := by
  rw [reduce_eq_of_mem v wed_100 (natCast_mem _ m), ← map_natCast (residue_hom v wed_100) m]
  rfl

theorem reduce_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ t, f i ∈ rational_functions_take_values_comp_spec v wed_100) :
    reduce v wed_100 (∑ i ∈ t, f i) = ∑ i ∈ t, reduce v wed_100 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [reduce_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      extension_power_compatibility v wed_100 (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem reduce_constant_eq_residue {a : L} (ha : v a ≤ 1) :
    reduce v wed_100 (a : ℂ) = Ideal.Quotient.mk (finite_place_ideal v wed_100) ⟨a, ha⟩ := by
  have hm : (a : ℂ) ∈ rational_functions_take_values_comp_spec v wed_100 := (exists_preimage_of_relation_mem v wed_100).2 ⟨a, ha, rfl⟩
  rw [reduce_eq_of_mem v wed_100 hm]
  have he : ((finite_place_subring v wed_100).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩ =
      ⟨a, ha⟩ := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.mk _
    (((finite_place_subring v wed_100).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩) = _
  rw [he]

theorem reduce_ne_zero_of_repr_one {a : L} (ha : v a = 1) : reduce v wed_100 (a : ℂ) ≠ 0 := by
  rw [reduce_constant_eq_residue v wed_100 ha.le, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have h1 : v a < 1 := h
  rw [ha] at h1
  exact lt_irrefl _ h1

theorem exists_unit_lift_of_nonzero_reduction {z : ℂ} (hz : z ∈ rational_functions_take_values_comp_spec v wed_100) (h : reduce v wed_100 z ≠ 0) :
    ∃ a : L, (a : ℂ) = z ∧ v a = 1 := by
  obtain ⟨a, ha, rfl⟩ := (exists_preimage_of_relation_mem v wed_100).1 hz
  refine ⟨a, rfl, le_antisymm ha (not_lt.mp fun hlt => h ?_)⟩
  rw [reduce_constant_eq_residue v wed_100 ha, Ideal.Quotient.eq_zero_iff_mem]
  exact hlt

end GradedCoefficientSystem

section h_arg_1785

variable {p : ℕ} [Fact p.Prime]

theorem residue_character_add (s t : ZMod p) : residue_character_1 (s + t) = residue_character_1 s * residue_character_1 t := by
  simp only [residue_character_1, mul_add, AddChar.map_add_eq_mul]

theorem residue_character_zero : residue_character_1 (0 : ZMod p) = 1 := by
  simp [residue_character_1]

theorem exists_residue_character_unit {L : Subfield ℂ} (v : AbsoluteValue L ℝ)
    (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    ∃ a : L, (a : ℂ) = residue_character_1 t ∧ v a = 1 := by
  set ζ : L := ⟨_, hζ⟩ with h_arg_9354
  have ten_101 : ζ ^ p = 1 := by
    apply Subtype.ext
    simp only [h_arg_9354, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hv1 : v ζ = 1 := by
    have h : v ζ ^ p = 1 := by rw [← map_pow, ten_101, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 h
  refine ⟨ζ ^ ((48 : ZMod p)⁻¹ * t).val, ?_, by rw [map_pow, hv1, one_pow]⟩
  simp only [h_arg_9354, SubmonoidClass.coe_pow, residue_character_1]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem sum_residue_character_zero (h_loc_7837 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, residue_character_1 t = 0 := by
  have eva_108 : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero h_loc_7837)
  simpa [AddChar.mulShift_apply, residue_character_1] using AddChar.sum_eq_zero_of_ne_one eva_108

end h_arg_1785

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

theorem bounded_residue_lifts_injective {p : ℕ} (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ bounded_residue_lifts n)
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

theorem sign_of_bounded_residue_lift {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) {w : Fin 3 → ℤ}
    (hw : w ∈ bounded_residue_lifts n) : κ w = 1 ∨ κ w = -1 := by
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

theorem residue_sum_by_lifts {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : modular_weight_condition_1 n κ) (x : Fin 3 → ZMod p) :
    residue_triple_sum n κ x = ∑ w ∈ bounded_residue_lifts n, if (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := by
  classical
  unfold residue_triple_sum
  have combine_arithmetic_bounds : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), (κ w : ℂ)) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := fun w => finsum_eq_if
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
    have eva_108 : κ w ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast h_loc_22227)
    rw [h] at eva_108
    by_contra abv_100
    exact eva_108 (ite_eq_right_iff.2 fun hc => absurd hc.1 abv_100)

section Cube

variable {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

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
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi),
      zero_mul]

theorem tensor_action_one (φ : (Fin 3 → ZMod p) → ℂ) : tensor_action_1 ρ 1 φ = φ := by
  classical
  funext x
  unfold tensor_action_1
  rw [map_one, Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)]
  · simp [Matrix.one_apply_eq]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show (1 : Matrix (ZMod p) (ZMod p) ℂ) (x i) (y i) = 0 from Matrix.one_apply_ne hi), zero_mul]

theorem representation_entry_ne_zero (hρ : representation_condition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) : ρ g 0 0 ≠ 0 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  intro h0
  have analytic_geometry : C = 0 := by rw [← h0, hC]; simp [residue_character_zero]
  have hz : ρ g = 0 := by
    ext x y
    rw [hC, analytic_geometry, zero_mul, Matrix.zero_apply]
  have h1 := hρ.1 g
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

end Cube

section PolynomialPrimes

variable {p : ℕ} [Fact p.Prime]

theorem residue_nat_cast_ne_zero {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem exists_fiber_lower_left_ne_zero (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (trace_bound_of_entry_bounds : J.trace = 0)
    (hlo_156 : J 1 0 ≠ 0) : ∃ g ∈ special_linear_fiber J, g 1 0 ≠ 0 := by
  classical
  have h_loc_5274 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at trace_bound_of_entry_bounds
    linear_combination trace_bound_of_entry_bounds
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast residue_nat_cast_ne_zero (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast residue_nat_cast_ne_zero (p := p) (m := 3) (by omega) (by omega)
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
    show M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, h_loc_5274] <;> ring
  · show N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) hlo_156)

theorem car_100 (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (trace_bound_of_entry_bounds : J.trace = 0)
    (dif_105 : J.det ≠ 0) (hlo_156 : J 1 0 ≠ 0) {R : Finset SL(2, ZMod p)} (hR : R ⊆ special_linear_fiber J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  classical
  refine le_trans (Finset.card_le_card ?_)
    (prime_character_condition_holds p hp J trace_bound_of_entry_bounds dif_105 hlo_156 0 0 1 (by simp))
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hR hg.1, by simp [hg.2]⟩

end PolynomialPrimes

section Character

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (wed_100 : IsNonarchimedean v) {p : ℕ} [Fact p.Prime]

theorem residue_character_mem (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    residue_character_1 t ∈ rational_functions_take_values_comp_spec v wed_100 := by
  obtain ⟨a, ha, h1⟩ := exists_residue_character_unit v hζ t
  exact (exists_preimage_of_relation_mem v wed_100).2 ⟨a, h1.le, ha⟩

noncomputable def residue_add_char (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    AddChar (ZMod p) (exists_surjective_residue_map_1 v wed_100) where
  toFun t := reduce v wed_100 (residue_character_1 t)
  map_zero_eq_one' := by rw [residue_character_zero, reduce_one]
  map_add_eq_mul' a b := by
    rw [residue_character_add, integer_coordinate_valuation_bound v wed_100 (residue_character_mem v wed_100 hζ a) (residue_character_mem v wed_100 hζ b)]

theorem reduced_character_eq_residue_character (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    residue_add_char v wed_100 hζ t = reduce v wed_100 (residue_character_1 t) := rfl

end Character

end number_field_integer_ideal_condition

open number_field_integer_ideal_condition in
theorem number_field_integer_ideal_property : number_field_integer_ideal_condition := by
  intro h_arg_8988 h_arg_11463 p n s k _ κ ρ J R h L v h_arg_11832 hθ hκ hρ trace_bound_of_entry_bounds dif_105 hlo_156 hR wed_100 hζ h_loc_17970
  classical
  have hp : 100 ≤ p := by
    have h1 := Corollaries_1.modular_form_estimates.large_prime_power_lower_bound h_arg_11832
    have h2 : (100 : ℝ) ≤ 2 ^ 200 := by norm_num
    exact_mod_cast h2.trans h1
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hθ.1
  have h_le_1404 : n ≤ 19 := by omega
  have h_loc_7837 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast residue_nat_cast_ne_zero (p := p) (m := 48) (by omega) (by omega)
  have hE : ∀ g x y, ρ g x y ∈ rational_functions_take_values_comp_spec v wed_100 := fun g x y => by
    obtain ⟨a, ha, hle, -⟩ := h_arg_11463 p ρ L v (by omega) hρ wed_100 hζ h_loc_17970 g x y
    exact (exists_preimage_of_relation_mem v wed_100).2 ⟨a, hle, ha⟩
  have h_le_4505 : ∀ t : ZMod p, residue_character_1 t ∈ rational_functions_take_values_comp_spec v wed_100 := residue_character_mem v wed_100 hζ
  have h_loc_14487 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ rational_functions_take_values_comp_spec v wed_100) →
      ∀ x, tensor_action_1 ρ g φ x ∈ rational_functions_take_values_comp_spec v wed_100 :=
    fun g φ hφ x => sum_mem fun y _ => mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set e : (Fin 3 → ZMod p) → ℂ := residue_triple_sum (p := p) n κ with he
  set V : Finset (Fin 3 → ZMod p) := (bounded_residue_lifts n).image fun w i => (w i : ZMod p)
  have h_mem_1277 : ∀ x, e x ∈ rational_functions_take_values_comp_spec v wed_100 := fun x => by
    rw [he, residue_sum_by_lifts h_le_1404 hκ x]
    exact sum_mem fun w _ => by split_ifs; exacts [intCast_mem _ _, zero_mem _]
  have h_loc_5366 : ∀ x ∉ V, e x = 0 := fun x hx => by
    rw [he, residue_sum_by_lifts h_le_1404 hκ x]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have h_exists_150 : ∀ x ∈ V, ∃ a : L, (a : ℂ) = e x ∧ v a = 1 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [he, residue_sum_by_lifts h_le_1404 hκ, Finset.sum_eq_single w]
    · refine ⟨(κ w : L), by simp, ?_⟩
      rcases sign_of_bounded_residue_lift hκ hw with h1 | h1 <;> simp [h1]
    · intro w' hw' eva_108
      exact ite_eq_right_iff.2 fun hc => absurd (bounded_residue_lifts_injective (by omega) hw' hw hc) eva_108
    · intro hw'
      exact absurd hw hw'
  have h_loc_15206 : V.card ≤ 36 := Finset.card_image_le.trans (bounded_residue_lifts_card_bounds hn).1
  have h_ne_zero_681 : V.Nonempty := (Finset.card_pos.1 (bounded_residue_lifts_card_bounds hn).2).image _
  set ν : ZMod p := 2 * n
  have h_mem_813 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (dvd_sum_three_weights.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := residue_nat_cast_ne_zero (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  set ψ := residue_add_char v wed_100 hζ with h_loc_18013
  have hψ : ψ ≠ 1 := by
    intro h1
    have szp_100 : ∀ t, reduce v wed_100 (residue_character_1 t) = 1 := fun t => by
      rw [← reduced_character_eq_residue_character v wed_100 hζ, ← h_loc_18013, h1, AddChar.one_apply]
    have hsum := congrArg (reduce v wed_100) (sum_residue_character_zero h_loc_7837)
    rw [reduce_sum v wed_100 _ _ fun t _ => h_le_4505 t, reduce_zero] at hsum
    simp only [szp_100, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    have hp0 := reduce_ne_zero_of_repr_one v wed_100 (h_loc_17970 (p : L) (by simp))
    rw [show (((p : L)) : ℂ) = (p : ℂ) by simp, reduce_nat_cast] at hp0
    exact hp0 hsum
  set s' := R.filter fun g => g 1 0 ≠ 0 with h_arg_579
  set Z := ((R.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2
  have int_109 : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := car_100 (by omega) trace_bound_of_entry_bounds dif_105 hlo_156 hR.1
    nlinarith
  have h_loc_21433 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := exists_fiber_lower_left_ne_zero (by omega) trace_bound_of_entry_bounds hlo_156
    rcases hR.2.1 g hg with h_loc_23712 | h_loc_23712
    · exact ⟨g, Finset.mem_filter.2 ⟨h_loc_23712, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨h_loc_23712, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have h_ne_zero_1107 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => hR.2.2 g hg.1 (Finset.mem_filter.1 hng).1⟩
  set c : SL(2, ZMod p) → (Fin 3 → ZMod p) → exists_surjective_residue_map_1 v wed_100 :=
    fun g y => reduce v wed_100 (ρ g 0 0 ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y)
  have hc : ∀ g ∈ s', ∀ y ∈ V, c g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    obtain ⟨a₁, ha₁, hv₁⟩ : ∃ a : L, (a : ℂ) = ρ g 0 0 ∧ v a = 1 := by
      obtain ⟨a, ha, -, h1⟩ := h_arg_11463 p ρ L v (by omega) hρ wed_100 hζ h_loc_17970 g 0 0
      exact ⟨a, ha, h1 (representation_entry_ne_zero hρ hg10)⟩
    obtain ⟨a₂, ha₂, hv₂⟩ := exists_residue_character_unit v hζ (g 1 1 * ν / g 1 0)
    obtain ⟨a₃, ha₃, valuation_third_le_one⟩ := h_exists_150 y hy
    have hmul : ((a₁ ^ 3 * a₂ * a₃ : L) : ℂ) = ρ g 0 0 ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y := by
      simp [ha₁, ha₂, ha₃]
    have hvm : v (a₁ ^ 3 * a₂ * a₃) = 1 := by
      rw [map_mul, map_mul, map_pow, hv₁, hv₂, valuation_third_le_one]
      norm_num
    have := reduce_ne_zero_of_repr_one v wed_100 hvm
    rwa [hmul] at this
  obtain ⟨x, h_loc_21712, hx⟩ := h_arg_8988 p (exists_surjective_residue_map_1 v wed_100) ψ J s' V Z ν c hψ h_arg_11832 trace_bound_of_entry_bounds dif_105 hlo_156
    ((Finset.filter_subset _ _).trans hR.1) h_loc_21433 h_ne_zero_1107 h_ne_zero_681 h_loc_15206 hν h_mem_813 int_109 hc
  set u := finite_fourier_transform ρ R e with h_arg_9824
  have h_mem_1282 : ∀ y, u y ∈ rational_functions_take_values_comp_spec v wed_100 := fun y => by
    rw [h_arg_9824, finite_fourier_transform, Finset.sum_apply]
    exact sum_mem fun g _ => h_loc_14487 g e h_mem_1277 y
  have h_loc_24253 : reduce v wed_100 (u x) ≠ 0 := by
    have hsplit : u x = ∑ g ∈ s', tensor_action_1 ρ g e x := by
      rw [h_arg_9824, finite_fourier_transform, Finset.sum_apply, h_arg_579, Finset.sum_filter_of_ne]
      intro g hg eva_108 hg10
      apply eva_108
      refine tensor_action_eq_zero hρ hg10 e x (h_loc_5366 _ fun hmem => h_loc_21712 ?_)
      have h_loc_19718 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h_loc_19828 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at h_loc_19718
        simp at h_loc_19718
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h_loc_19828]
    have hA : ∀ g y, ρ g 0 0 ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y ∈ rational_functions_take_values_comp_spec v wed_100 :=
      fun g y => mul_mem (mul_mem (pow_mem (hE g 0 0) 3) (h_le_4505 _)) (h_mem_1277 y)
    rw [hsplit, Finset.sum_congr rfl fun g hg =>
      tensor_action_on_sphere hρ (Finset.mem_filter.1 hg).2 V ν e h_loc_5366 h_mem_813 x,
      reduce_sum v wed_100 _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (h_le_4505 _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [reduce_sum v wed_100 _ _ fun y _ => mul_mem (hA g y) (h_le_4505 _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integer_coordinate_valuation_bound v wed_100 (hA g y) (h_le_4505 _)]
    rfl
  have h_mem_838 : ∀ y, tensor_action_1 ρ h u y ∈ rational_functions_take_values_comp_spec v wed_100 := h_loc_14487 h u h_mem_1282
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, ha, h1⟩ := (exists_preimage_of_relation_mem v wed_100).1 (h_mem_838 y)
    exact ⟨a, h1, ha⟩
  · by_contra hno
    push Not at hno
    have house_zero_2 : ∀ y, reduce v wed_100 (tensor_action_1 ρ h u y) = 0 := fun y => by
      by_contra hy
      obtain ⟨a, ha, h1⟩ := exists_unit_lift_of_nonzero_reduction v wed_100 (h_mem_838 y) hy
      exact hno y a ha h1
    have hlo_120 : u x = tensor_action_1 ρ h⁻¹ (tensor_action_1 ρ h u) x := by
      rw [← prime_residue_matrix_property_1, inv_mul_cancel, tensor_action_one]
    apply h_loc_24253
    rw [hlo_120]
    show reduce v wed_100 (∑ y, (∏ i, ρ h⁻¹ (x i) (y i)) * tensor_action_1 ρ h u y) = 0
    rw [reduce_sum v wed_100 _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (h_mem_838 y)]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [integer_coordinate_valuation_bound v wed_100 (prod_mem fun i _ => hE _ _ _) (h_mem_838 y), house_zero_2 y, mul_zero]

end w_arith.Variants_1.is_surjective_mod_prime
