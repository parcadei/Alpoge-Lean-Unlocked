module
public import P.LocalValuationConditionHolds_M48607
public import P.ValuationEqOneOfQuadruple_M89239

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace WittLiftSubtractionCompatibility
variable {S : SmoothHomogeneousPresentation} {O : ValuationSubring S.E}

theorem compatible_projective_coordinates {p : S.G.FieldValuedPoint S.E} {x y : Fin (S.r + 1) → S.E} {o : Fin (S.r + 1)} (hx : p.BaseChangeCompatibility x)
    (hy : p.BaseChangeCompatibility y) (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.exists_nonzero_smul_of_common_image hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

theorem mem_valuation_ring_of_close {e z : Fin (S.r + 1) → S.E} {γ : O.ValueGroup} (he : ∀ l, e l ∈ O) (hγ : γ < 1)
    (hz : ∀ l, O.valuation (z l - e l) ≤ γ) (l : Fin (S.r + 1)) : z l ∈ O := by
  rw [← O.valuation_le_one_iff, show z l = (z l - e l) + e l by ring]
  exact Valuation.map_add_le _ ((hz l).trans hγ.le) ((O.valuation_le_one_iff _).2 (he l))

def modified_coordinate_vector (j : Fin S.G.n) (o : Fin (S.r + 1)) (a w : Fin (S.r + 1) → S.E) : Fin (S.r + 1) → S.E :=
  fun l => aeval (Sum.elim a w) (S.G.law j l) / aeval (Sum.elim a w) (S.G.law j o)

theorem difference_base_change_compatible {p q : S.G.FieldValuedPoint S.E} {a w : Fin (S.r + 1) → S.E} (hp : p.BaseChangeCompatibility a) (hq : q.BaseChangeCompatibility w)
    {j : Fin S.G.n} {o : Fin (S.r + 1)} (h : aeval (Sum.elim a w) (S.G.law j o) ≠ 0) :
    (p - q).BaseChangeCompatibility (modified_coordinate_vector j o a w) ∧ modified_coordinate_vector j o a w o = 1 := by
  refine ⟨?_, by simp [modified_coordinate_vector, h]⟩
  have hs := (S.G.sound _ p q a w hp hq j o h).smul (inv_ne_zero h)
  have he : modified_coordinate_vector j o a w = (aeval (Sum.elim a w) (S.G.law j o))⁻¹ • fun l => aeval (Sum.elim a w) (S.G.law j l) := by
    funext l
    simp [modified_coordinate_vector, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hs

theorem coordinate_valuation_difference_bound (hO : S.iterated_derivative_bound O) {j : Fin S.G.n} {o : Fin (S.r + 1)} {γ γ' : O.ValueGroup} (hγ : γ < 1)
    (hγ' : γ' < 1) {x x₀ y y₀ : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) (hx₀ : ∀ l, x₀ l ∈ O)
    (hy : ∀ l, y l ∈ O) (hy₀ : ∀ l, y₀ l ∈ O) (hxx : ∀ l, O.valuation (x l - x₀ l) ≤ γ)
    (h_loc_7969 : ∀ l, O.valuation (y l - y₀ l) ≤ γ')
    (hc : O.valuation (aeval (Sum.elim x₀ y₀) (S.G.law j o)) = 1) :
    (∀ l, (modified_coordinate_vector j o x y l, modified_coordinate_vector j o x y₀ l, modified_coordinate_vector j o x₀ y l, modified_coordinate_vector j o x₀ y₀ l) ∈
      valuation_quadruple_subring O γ γ') ∧ O.valuation (aeval (Sum.elim x y) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x y₀) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x₀ y) (S.G.law j o)) = 1 := by
  have hB := polynomial_valuation_difference_bound (S.G.law j o) (hO.1 j o) hx hx₀ hy hy₀ hxx h_loc_7969
  refine ⟨fun l => ?_, valuation_eq_one_of_quadruple hγ hγ' hB hc⟩
  have hA := polynomial_valuation_difference_bound (S.G.law j l) (hO.1 j l) hx hx₀ hy hy₀ hxx h_loc_7969
  convert Subring.mul_mem _ hA (inv_mem_of_unit_valuation hγ hγ' hB hc) using 1
  simp [modified_coordinate_vector, div_eq_mul_inv]

theorem point_valuation_comparison (hO : S.iterated_derivative_bound O) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : S.ω.projective_chart_condition_1 o e)
    (h0 : (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e) (h_mem_1483 : ∀ l, e l ∈ O) {p q : S.G.FieldValuedPoint S.E} {x y : Fin (S.r + 1) → S.E}
    {γ γ' : O.ValueGroup} (hp : p.BaseChangeCompatibility x) (hq : q.BaseChangeCompatibility y) (hxo : x o = 1) (hyo : y o = 1) (hγ : γ < 1)
    (hγ' : γ' < 1) (hxe : ∀ l, O.valuation (x l - e l) ≤ γ) (h_loc_11337 : ∀ l, O.valuation (y l - e l) ≤ γ') :
    ∃ z, (p + q).BaseChangeCompatibility z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ' := by
  have hprim : S.valuation_ring_coordinates O e := ⟨h_mem_1483, o, he.1, by rw [he.2.1, map_one]⟩
  obtain ⟨j, hj⟩ := hO.2.2 0 0 e e h0 h0 hprim hprim
  have hc : O.valuation (aeval (Sum.elim e e) (S.G.law j o)) = 1 := by
    have h_loc_19828 := witt_subtraction_valuation_condition.base_change_compatibility_sub h0 h0 hj
    rw [sub_zero] at h_loc_19828
    obtain ⟨u, -, h_loc_5603⟩ := h0.exists_nonzero_smul_of_common_image h_loc_19828
    have co_mul_vec_eq_map_of_real_mul_vec : aeval (Sum.elim e e) (S.G.law j o) = u := by
      simpa [he.2.1] using congrFun h_loc_5603 o
    obtain ⟨h_mem_1935, o₁, -, ho₁⟩ := hj
    have h_loc_14646 : O.valuation (aeval (Sum.elim e e) (S.G.law j o₁)) = 1 := ho₁
    have h1 : aeval (Sum.elim e e) (S.G.law j o₁) = u * e o₁ := by
      simpa using congrFun h_loc_5603 o₁
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_mem_1935 o)) ?_
    rw [co_mul_vec_eq_map_of_real_mul_vec]
    calc (1 : O.ValueGroup) = O.valuation u * O.valuation (e o₁) := by rw [← map_mul, ← h1, h_loc_14646]
      _ ≤ O.valuation u := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (h_mem_1483 o₁))
  have h_loc_13692 := mem_valuation_ring_of_close h_mem_1483 hγ hxe
  have h_mem_1530 := mem_valuation_ring_of_close h_mem_1483 hγ' h_loc_11337
  have hee : ∀ l, O.valuation (e l - e l) ≤ γ := fun l => by simp
  have h_loc_20175 : modified_coordinate_vector j o e e = e := by
    obtain ⟨h, h1⟩ := difference_base_change_compatible h0 h0 (o := o) (j := j) (fun h => by simp [h] at hc)
    rw [sub_zero] at h
    exact compatible_projective_coordinates h h0 h1 he.2.1
  obtain ⟨hQ₁, -, -, hd₁⟩ := coordinate_valuation_difference_bound hO hγ hγ' h_mem_1483 h_mem_1483 h_mem_1530 h_mem_1483 hee h_loc_11337 hc
  obtain ⟨hn, hno⟩ := difference_base_change_compatible (j := j) (o := o) h0 hq (fun h => by simp [h] at hd₁)
  set y' := modified_coordinate_vector j o e y
  have h_le_913 : ∀ l, O.valuation (y' l - e l) ≤ γ' := fun l => by
    have h := (hQ₁ l).2.2.2.2.2.2.1
    rwa [h_loc_20175] at h
  have h_mem_1167 := mem_valuation_ring_of_close h_mem_1483 hγ' h_le_913
  obtain ⟨hQ, hd, hd', h_loc_21113⟩ := coordinate_valuation_difference_bound hO hγ hγ' h_loc_13692 h_mem_1483 h_mem_1167 h_mem_1483 hxe h_le_913 hc
  obtain ⟨hz, h_ne_208⟩ := difference_base_change_compatible (j := j) (o := o) hp hn (fun h => by simp [h] at hd)
  obtain ⟨hx', h_loc_19810⟩ := difference_base_change_compatible (j := j) (o := o) hp h0 (fun h => by simp [h] at hd')
  obtain ⟨h_loc_10606, h_arg_11345⟩ := difference_base_change_compatible (j := j) (o := o) h0 hn (fun h => by simp [h] at h_loc_21113)
  rw [sub_zero] at hx'
  rw [zero_sub, sub_neg_eq_add] at hz
  rw [zero_sub, zero_sub, neg_neg] at h_loc_10606
  have h_loc_23069 : modified_coordinate_vector j o x e = x := compatible_projective_coordinates hx' hp h_loc_19810 hxo
  have h_loc_20980 : modified_coordinate_vector j o e y' = y := compatible_projective_coordinates h_loc_10606 hq h_arg_11345 hyo
  refine ⟨_, hz, h_ne_208, fun l => ?_⟩
  have h := (hQ l).2.2.2.2.2.2.2.2
  rwa [h_loc_23069, h_loc_20980, h_loc_20175] at h

theorem torsion_eq_zero_of_trivial_reduction (hO : S.iterated_derivative_bound O) {u : S.G.FieldValuedPoint S.E} {m : ℕ} (hu : S.congruent_mod_valuation O u 0)
    (hm : O.valuation (m : S.E) = 1) (h_loc_24055 : m • u = 0) : u = 0 := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := hu
  obtain ⟨h_mem_1530, o, ho, hyo⟩ := witt_subtraction_valuation_condition.valuation_coordinates_of_congruent hxp hxy
  have hxo : O.valuation (x o) = 1 := by
    rw [show x o = y o + (x o - y o) by ring, Valuation.map_add_eq_of_lt_left _ (by rw [hyo]; exact hxy o), hyo]
  have h_ne_zero_929 : x o ≠ 0 := fun h => by simp [h] at hxo
  have h_ne_zero_157 : y o ≠ 0 := fun h => by simp [h] at hyo
  set e : Fin (S.r + 1) → S.E := (y o)⁻¹ • y with h_arg_13085
  set x' : Fin (S.r + 1) → S.E := (x o)⁻¹ • x with h_arg_1459
  have h0 : (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e := hy.smul (inv_ne_zero h_ne_zero_157)
  have hu : u.BaseChangeCompatibility x' := hx.smul (inv_ne_zero h_ne_zero_929)
  have h_loc_15568 : e o = 1 := by simp [h_arg_13085, h_ne_zero_157]
  have h_loc_19810 : x' o = 1 := by simp [h_arg_1459, h_ne_zero_929]
  have he : S.ω.projective_chart_condition_1 o e := ⟨ho, h_loc_15568, HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate S.homogeneous h0⟩
  have h_mem_1483 : ∀ l, e l ∈ O := fun l => by
    have hinv : (y o)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hyo, inv_one]
    simp only [h_arg_13085, Pi.smul_apply, smul_eq_mul]
    exact mul_mem hinv (h_mem_1530 l)
  have h_loc_8553 : ∀ l, O.valuation (x' l - e l) < 1 := fun l => by
    have key : x' l - e l = ((x l - y l) * y o + y l * (y o - x o)) * ((x o)⁻¹ * (y o)⁻¹) := by
      simp only [h_arg_1459, h_arg_13085, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [key, map_mul, map_mul, map_inv₀, map_inv₀, hxo, hyo, inv_one, mul_one, mul_one]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hyo, mul_one]
      exact hxy l
    · rw [map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h_mem_1530 l))).trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hxy o
  set γ := Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (x' l - e l) with h_arg_2565
  have hγ : γ < 1 := (Finset.sup'_lt_iff _).2 fun l _ => h_loc_8553 l
  have hle : ∀ l, O.valuation (x' l - e l) ≤ γ := fun l =>
    Finset.le_sup' (fun l => O.valuation (x' l - e l)) (Finset.mem_univ l)
  have h_le_741 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ.le
  have step : ∀ k : ℕ, ∃ z, (k • u).BaseChangeCompatibility z ∧ z o = 1 ∧ (∀ l, O.valuation (z l - e l) ≤ γ) ∧
      ∀ l, O.valuation (z l - e l - k * (x' l - e l)) ≤ γ * γ := by
    intro k
    induction k with
    | zero => exact ⟨e, by rw [zero_smul]; exact h0, h_loc_15568, fun l => by simp, fun l => by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, h_ne_208, h_le_5623, integral_linear_independence⟩ := ih
      obtain ⟨z', hz', h_loc_675, h_loc_23941⟩ := point_valuation_comparison hO he h0 h_mem_1483 hz hu h_ne_208 h_loc_19810 hγ hγ h_le_5623 hle
      have hk : ∀ l, O.valuation (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) ≤ γ * γ := fun l => by
        rw [show z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l) =
          (z' l - z l - x' l + e l) + (z l - e l - k * (x' l - e l)) by push_cast; ring]
        exact Valuation.map_add_le _ (h_loc_23941 l) (integral_linear_independence l)
      refine ⟨z', by rw [succ_nsmul]; exact hz', h_loc_675, fun l => ?_, hk⟩
      rw [show z' l - e l = (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) +
        ((k + 1 : ℕ) : S.E) * (x' l - e l) by ring]
      refine Valuation.map_add_le _ ((hk l).trans h_le_741) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans (hle l)
  obtain ⟨z, hz, h_ne_208, -, h_le_1494⟩ := step m
  rw [h_loc_24055] at hz
  have h_le_5623 : z = e := compatible_projective_coordinates hz h0 h_ne_208 h_loc_15568
  have h_loc_18716 : ∀ l, O.valuation (x' l - e l) ≤ γ * γ := fun l => by
    have h := h_le_1494 l
    rwa [h_le_5623, sub_self, zero_sub, Valuation.map_neg, map_mul, hm, one_mul] at h
  have h_ne_zero_669 : γ = 0 := by
    by_contra eva_108
    have h1 : γ ≤ γ * γ := Finset.sup'_le _ _ fun l _ => h_loc_18716 l
    have h2 := mul_le_mul_left h1 γ⁻¹
    rw [mul_inv_cancel₀ eva_108, mul_assoc, mul_inv_cancel₀ eva_108, mul_one] at h2
    exact absurd hγ (not_lt.2 h2)
  have h_loc_13309 : x' = e := funext fun l => by
    have h := hle l
    rw [h_ne_zero_669] at h
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h zero_le'))
  rw [h_loc_13309] at hu
  exact hu.ext h0

end WittLiftSubtractionCompatibility

open WittLiftSubtractionCompatibility in
theorem witt_lift_subtraction : WittLiftSubtractionCompatibility := fun _ _ hO =>
  ⟨fun _ _ he h0 h_mem_1483 _ _ _ _ _ _ hp hq hxo hyo hγ hγ' hxe h_loc_11337 => point_valuation_comparison hO he h0 h_mem_1483 hp hq hxo hyo hγ hγ' hxe h_loc_11337,
    fun _ _ hu hm h_loc_24055 => torsion_eq_zero_of_trivial_reduction hO hu hm h_loc_24055⟩

end Corollaries_1.LogCotangent_1
