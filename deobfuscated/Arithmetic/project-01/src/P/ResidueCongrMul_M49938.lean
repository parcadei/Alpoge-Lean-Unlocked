module
public import P.PolynomialSizeBoundsMono_M20204

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open w_arith.V.number_field_polynomial_2.PolynomialSubstitution_25
open Fintype (card)

namespace prime_abs_value_condition_2

section Norm
variable {σ : Type}

theorem coefficient_height_add_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P + Q) ≤ coefficient_height P + coefficient_height Q := by
  classical
  unfold coefficient_height
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) :=
        Finset.sum_le_sum fun m _ => by
          rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]; exact Int.natAbs_add_le _ _
    _ = ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset (s₁ := P.support) Finset.subset_union_left
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm
        · exact (Finset.sum_subset (s₁ := Q.support) Finset.subset_union_right
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm

theorem coefficient_height_neg (P : MvPolynomial σ ℤ) : coefficient_height (-P) = coefficient_height P := by
  simp [coefficient_height, support_neg]

theorem coefficient_height_X (i : σ) : coefficient_height (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [coefficient_height, support_X, coeff_X]

theorem coefficient_height_mul_variables_le_one (i j : σ) : coefficient_height (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, mul_one]
  simp [coefficient_height, support_monomial, coeff_monomial]

theorem height_sum_variables_le_card {κ : Type} [Fintype κ] :
    coefficient_height (∑ i : κ, X i : MvPolynomial κ ℤ) ≤ card κ := by
  classical
  rw [Finset.card_univ.symm]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [coefficient_height]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (coefficient_height_add_le _ _).trans (by rw [coefficient_height_X]; omega)

theorem matrix_coordinate_transfer {X M a : ℕ} (hX : 2 ≤ X) (haM : a ≤ M) (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ 2)
    (hn : coefficient_height P ≤ a + 2) : projective_point_field_condition X (size M) P := by
  refine ⟨hd.trans (two_le_twice_floor_exp_add_one M), hn.trans ?_⟩
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M < 2 ^ 2 ^ M := Nat.lt_two_pow_self
  have h3 : size M < X ^ size M := Nat.lt_pow_self (by omega)
  unfold size at h3 ⊢
  omega
end Norm

section EquivariantDomainMap
variable {𝒢 : Germ ℚ} {a X M : ℕ}

theorem arithmetic_scale_of_bound_le {M' k k' : ℕ} (h : 𝒢.ArithmeticScaleConditions a X M k) (ha : a ≤ M')
    (hle : M' + submodule_dimension_bound_of_span a k' ≤ M + submodule_dimension_bound_of_span a k) :
    𝒢.ArithmeticScaleConditions a X M' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, ha, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (polynomial_size_bounds_mono_2 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (polynomial_size_bounds_mono_2 hle))⟩⟩

variable (hR : absolute_value_integral_condition)
include hR

theorem domain_mul (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.EquivariantDomainMap X M f) (hg : 𝒢.EquivariantDomainMap X M g) : 𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 1) (f * g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (matrix_coordinate_transfer hX haM _ ((totalDegree_mul _ _).trans (by simp))
      (by rw [coefficient_height_mul_variables_le_one]; omega))
  simpa using h

theorem equivariant_domain_sub (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.EquivariantDomainMap X M f) (hg : 𝒢.EquivariantDomainMap X M g) : 𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 1) (f - g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 - MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (matrix_coordinate_transfer hX haM _ ((totalDegree_sub _ _).trans (by simp))
      (by rw [sub_eq_add_neg]
          refine (coefficient_height_add_le _ _).trans ?_
          rw [coefficient_height_neg, coefficient_height_X, coefficient_height_X]
          omega))
  simpa using h

theorem projective_point_of_domain_maps (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) {κ : Type} [Fintype κ] (hκ : card κ ≤ a)
    {t : κ → 𝒢.K} (ht : ∀ i, 𝒢.EquivariantDomainMap X M (t i)) : 𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 1) (∑ i, t i) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 κ t (∑ i, MvPolynomial.X i) hs haM hX
    (hκ.trans Nat.lt_two_pow_self.le) ht
    (matrix_coordinate_transfer hX haM _ ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by simp))
      (height_sum_variables_le_card.trans (by omega)))
  simpa using h

theorem equivariant_domain_map_derivative {f : 𝒢.K} {d : Derivation ℚ 𝒢.K 𝒢.K} (hr : 𝒢.ArithmeticScaleConditions a X M 2) (hf : 𝒢.EquivariantDomainMap X M f)
    (hd : ∀ i, 𝒢.EquivariantDomainMap X M (d (𝒢.T i))) : 𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 2) (d f) :=
  (hR ℚ 𝒢 a X M).2.2.2.2.2.1 f d hr hf hd

theorem equivariant_domain_inv {f : 𝒢.K} (hr : 𝒢.ArithmeticScaleConditions a X M 0) (hf : 𝒢.EquivariantDomainMap X M f) : 𝒢.EquivariantDomainMap X (M + 1) f⁻¹ :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).2

theorem specialization_bound_of_alg_size {f : 𝒢.K} (hr : 𝒢.ArithmeticScaleConditions a X M 0) (hf : 𝒢.EquivariantDomainMap X M f) (h : f ≠ 0) :
    𝒢.z.val f ≠ 0 :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).1 h

end EquivariantDomainMap


section Values
variable {𝒢 : Germ ℚ}

theorem val_eq_hom_of_mem {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [FieldValuedPoint.val, h]

theorem has_value_at_add {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y + y') = 𝒢.z.val y + 𝒢.z.val y' := by
  rw [val_eq_hom_of_mem h, val_eq_hom_of_mem h', val_eq_hom_of_mem (add_mem h h'), ← map_add]; rfl

theorem residue_congr_mul {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y * y') = 𝒢.z.val y * 𝒢.z.val y' := by
  rw [val_eq_hom_of_mem h, val_eq_hom_of_mem h', val_eq_hom_of_mem (mul_mem h h'), ← map_mul]; rfl

theorem val_sub_1 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y - y') = 𝒢.z.val y - 𝒢.z.val y' := by
  rw [val_eq_hom_of_mem h, val_eq_hom_of_mem h', val_eq_hom_of_mem (sub_mem h h'), ← map_sub]; rfl

theorem place_val_zero : 𝒢.z.val 0 = 0 := by
  rw [val_eq_hom_of_mem (zero_mem _), ← map_zero 𝒢.z.φ]; rfl

theorem val_100 : 𝒢.z.val 1 = 1 := by
  rw [val_eq_hom_of_mem (one_mem _), ← map_one 𝒢.z.φ]; rfl

theorem place_val_linear_combination {β : Type} (s : Finset β) {t : β → 𝒢.K} (h : ∀ j, t j ∈ 𝒢.z.A) :
    (∑ j ∈ s, t j) ∈ 𝒢.z.A ∧ 𝒢.z.val (∑ j ∈ s, t j) = ∑ j ∈ s, 𝒢.z.val (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [place_val_zero]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem (h i) ih.1, by rw [has_value_at_add (h i) ih.1, ih.2]⟩

theorem map_inv_of_mem {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y⁻¹ ∈ 𝒢.z.A) : 𝒢.z.val y⁻¹ = (𝒢.z.val y)⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, place_val_zero]
  · refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← residue_congr_mul h h', mul_inv_cancel₀ hy, val_100]

theorem inv_mem_coordinate_ring {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (wed_100 : 𝒢.z.val y ≠ 0) : y⁻¹ ∈ 𝒢.z.A :=
  𝒢.isLocal y h wed_100

theorem int_cast_mem_and_val (n : ℤ) : (n : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (n : 𝒢.K) = n := by
  refine ⟨intCast_mem _ n, ?_⟩
  rw [val_eq_hom_of_mem (intCast_mem _ n), show (⟨(n : 𝒢.K), intCast_mem _ n⟩ : 𝒢.z.A) = (n : 𝒢.z.A) from
    Subtype.ext (by simp), map_intCast]

theorem rat_cast_mem_and_val_1 (q : ℚ) : (q : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (q : 𝒢.K) = q := by
  obtain ⟨hn, h_loc_21909⟩ := int_cast_mem_and_val (𝒢 := 𝒢) q.num
  obtain ⟨hd, h_loc_17015⟩ := int_cast_mem_and_val (𝒢 := 𝒢) q.den
  have has_matrix_derivative_at_ratio : 𝒢.z.val ((q.den : ℤ) : 𝒢.K) ≠ 0 := by rw [h_loc_17015]; exact_mod_cast q.den_ne_zero
  have hi := inv_mem_coordinate_ring hd has_matrix_derivative_at_ratio
  have hq : (q : 𝒢.K) = (q.num : 𝒢.K) * ((q.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]; norm_cast
  rw [hq]
  refine ⟨mul_mem hn hi, ?_⟩
  rw [residue_congr_mul hn hi, map_inv_of_mem hd hi, h_loc_21909, h_loc_17015]
  push_cast
  rw [← div_eq_mul_inv, Rat.num_div_den]

theorem rational_mul_mem_and_val (q : ℚ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (q : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((q : 𝒢.K) * y) = q * 𝒢.z.val y := by
  obtain ⟨hq, hqv⟩ := rat_cast_mem_and_val_1 (𝒢 := 𝒢) q
  exact ⟨mul_mem hq h, by rw [residue_congr_mul hq h, hqv]⟩

theorem valuation_witness_eq_sum {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) :
    (∑ j, e j • v j) y = ∑ j, (e j : 𝒢.K) * v j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, Rat.smul_def]

theorem regular_linear_combination {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) {y : 𝒢.K}
    (h : ∀ j, v j y ∈ 𝒢.z.A) :
    (∑ j, e j • v j) y ∈ 𝒢.z.A ∧ 𝒢.z.val ((∑ j, e j • v j) y) = ∑ j, e j * 𝒢.z.val (v j y) := by
  rw [valuation_witness_eq_sum]
  obtain ⟨h1, h2⟩ := place_val_linear_combination (𝒢 := 𝒢) Finset.univ fun j => (rational_mul_mem_and_val (e j) (h j)).1
  exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun j _ => (rational_mul_mem_and_val (e j) (h j)).2⟩

theorem det_mem_and_map_1 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K)
    (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    𝒢.z.val M.det = (M.map 𝒢.z.val).det := by
  let tensor_action_measure_and_linearity : Matrix n n 𝒢.z.A := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = 𝒢.z.A.subtype.mapMatrix tensor_action_measure_and_linearity := by ext i j; rfl
  have dif_105 : M.det = 𝒢.z.A.subtype tensor_action_measure_and_linearity.det := by rw [hM, RingHom.map_det]
  have hmem : 𝒢.z.A.subtype tensor_action_measure_and_linearity.det ∈ 𝒢.z.A := tensor_action_measure_and_linearity.det.2
  rw [dif_105, val_eq_hom_of_mem hmem, show (⟨𝒢.z.A.subtype tensor_action_measure_and_linearity.det, hmem⟩ : 𝒢.z.A) = tensor_action_measure_and_linearity.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [tensor_action_measure_and_linearity, val_eq_hom_of_mem (h i j)]

end Values

section DifferentialExactness
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]

def derivation_pairing_linear_form (f g : ι → K) : Derivation ℚ K K →ₗ[K] K where
  toFun := reflected_polynomial_derivation_bound f g
  map_add' d e := by
    simp only [reflected_polynomial_derivation_bound, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' k d := by
    simp only [reflected_polynomial_derivation_bound, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rat_smul_derivation (q : ℚ) (d : Derivation ℚ K K) : q • d = (q : K) • d := by
  ext y; simp [Derivation.smul_apply, Rat.smul_def]

theorem reflected_derivation_rat_smul (f g : ι → K) (q : ℚ) (d : Derivation ℚ K K) :
    reflected_polynomial_derivation_bound f g (q • d) = (q : K) * reflected_polynomial_derivation_bound f g d := by
  rw [rat_smul_derivation]; exact (derivation_pairing_linear_form f g).map_smul _ _

theorem reflected_derivation_finset_sum (f g : ι → K) {β : Type} (s : Finset β) (d : β → Derivation ℚ K K) :
    reflected_polynomial_derivation_bound f g (∑ j ∈ s, d j) = ∑ j ∈ s, reflected_polynomial_derivation_bound f g (d j) := map_sum (derivation_pairing_linear_form f g) d s

theorem reflected_derivation_neg (f g : ι → K) (d : Derivation ℚ K K) : reflected_polynomial_derivation_bound f g (-d) = -reflected_polynomial_derivation_bound f g d :=
  map_neg (derivation_pairing_linear_form f g) d

theorem reflected_derivation_div_const (f g : ι → K) (c : K) (d : Derivation ℚ K K) :
    reflected_polynomial_derivation_bound f (fun i => g i / c) d = c⁻¹ * reflected_polynomial_derivation_bound f g d := by
  simp only [reflected_polynomial_derivation_bound, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem log_derivation_eq_of_mem_span {κ' : Type} [Fintype κ'] (f g : ι → K) (f' g' : κ' → K) {β : Type}
    (b : β → Derivation ℚ K K) (h : ∀ x, reflected_polynomial_derivation_bound f g (b x) = reflected_polynomial_derivation_bound f' g' (b x))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range b)) :
    reflected_polynomial_derivation_bound f g d = reflected_polynomial_derivation_bound f' g' d :=
  LinearMap.eqOn_span (f := derivation_pairing_linear_form f g) (g := derivation_pairing_linear_form f' g')
    (by rintro _ ⟨x, rfl⟩; exact h x) hd

end DifferentialExactness

section h_arg_6634
variable {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]

theorem residue_log_derivation_eq_sum (F G : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hG : ∀ i, G i ∈ 𝒢.z.A)
    (hd : ∀ i, d (F i) ∈ 𝒢.z.A) (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    𝒢.z.val (reflected_polynomial_derivation_bound F G d) = ∑ i, 𝒢.z.val (G i) * (𝒢.z.val (d (F i)) / 𝒢.z.val (F i)) := by
  have he : reflected_polynomial_derivation_bound F G d = ∑ i, G i * (d (F i) * (F i)⁻¹) := by simp [reflected_polynomial_derivation_bound, div_eq_mul_inv]
  have hm : ∀ i, d (F i) * (F i)⁻¹ ∈ 𝒢.z.A := fun i => mul_mem (hd i) (hF' i)
  rw [he, (place_val_linear_combination Finset.univ fun i => mul_mem (hG i) (hm i)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residue_congr_mul (hG i) (hm i), residue_congr_mul (hd i) (hF' i), map_inv_of_mem (hF i) (hF' i), div_eq_mul_inv]

theorem log_derivation_mem_local_ring (F G : κ → 𝒢.K) (v h : Derivation ℚ 𝒢.K 𝒢.K) (h_loc_2787 : ∀ i, v (G i) ∈ 𝒢.z.A)
    (h_le_6588 : ∀ i, h (G i) ∈ 𝒢.z.A) (h_loc_12629 : ∀ i, v (F i) ∈ 𝒢.z.A) (h_loc_3855 : ∀ i, h (F i) ∈ 𝒢.z.A)
    (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    alternating_log_derivation_pairing F G v h ∈ 𝒢.z.A ∧ 𝒢.z.val (alternating_log_derivation_pairing F G v h) =
      ∑ i, (𝒢.z.val (h (G i)) * (𝒢.z.val (v (F i)) / 𝒢.z.val (F i)) -
        𝒢.z.val (v (G i)) * (𝒢.z.val (h (F i)) / 𝒢.z.val (F i))) := by
  have he : alternating_log_derivation_pairing F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [alternating_log_derivation_pairing, div_eq_mul_inv]
  have hm : ∀ i, h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹) ∈ 𝒢.z.A := fun i =>
    sub_mem (mul_mem (h_le_6588 i) (mul_mem (h_loc_12629 i) (hF' i))) (mul_mem (h_loc_2787 i) (mul_mem (h_loc_3855 i) (hF' i)))
  obtain ⟨h1, h2⟩ := place_val_linear_combination Finset.univ hm
  rw [he]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [val_sub_1 (mul_mem (h_le_6588 i) (mul_mem (h_loc_12629 i) (hF' i)))
      (mul_mem (h_loc_2787 i) (mul_mem (h_loc_3855 i) (hF' i))),
    residue_congr_mul (h_le_6588 i) (mul_mem (h_loc_12629 i) (hF' i)), residue_congr_mul (h_loc_2787 i) (mul_mem (h_loc_3855 i) (hF' i)),
    residue_congr_mul (h_loc_12629 i) (hF' i), residue_congr_mul (h_loc_3855 i) (hF' i), map_inv_of_mem (hF i) (hF' i), div_eq_mul_inv,
    div_eq_mul_inv]

variable {a X M : ℕ} (hR : absolute_value_integral_condition)
include hR

theorem derivation_scale_estimate_1 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.ArithmeticScaleConditions a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.EquivariantDomainMap X M (F i)) (hG : ∀ i, 𝒢.EquivariantDomainMap X M (G i))
    {v : Derivation ℚ 𝒢.K 𝒢.K} (wed_100 : ∀ j, 𝒢.EquivariantDomainMap X M (v (𝒢.T j))) :
    𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 2 + 4 * submodule_dimension_bound_of_span a 1) (reflected_polynomial_derivation_bound F G v) := by
  have hr0 : 𝒢.ArithmeticScaleConditions a X M 0 :=
    arithmetic_scale_of_bound_le hr haM (by have := genus_bound_mono a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ submodule_dimension_bound_of_span a 2 := one_le_one_add_log_discr_1 a 2
  have h_loc_12629 : ∀ i, 𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 2) (v (F i)) := fun i => equivariant_domain_map_derivative hR hr (hF i) wed_100
  have hFi : ∀ i, 𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 2) (F i)⁻¹ := fun i =>
    equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) (equivariant_domain_inv hR hr0 (hF i))
  have ht : ∀ i, 𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 1) (G i * (v (F i) * (F i)⁻¹)) :=
    fun i =>
    domain_mul hR hs (by omega) hX ha (equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) (hG i))
      (domain_mul hR hs (by omega) hX ha (h_loc_12629 i) (hFi i))
  have hsum := projective_point_of_domain_maps hR hs (by omega) hX hκ ht
  have he : reflected_polynomial_derivation_bound F G v = ∑ i, G i * (v (F i) * (F i)⁻¹) := by simp [reflected_polynomial_derivation_bound, div_eq_mul_inv]
  rw [he]
  exact equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) hsum

theorem log_derivation_pullback_identity (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.ArithmeticScaleConditions a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.EquivariantDomainMap X M (F i)) (hG : ∀ i, 𝒢.EquivariantDomainMap X M (G i))
    {v h : Derivation ℚ 𝒢.K 𝒢.K} (wed_100 : ∀ j, 𝒢.EquivariantDomainMap X M (v (𝒢.T j)))
    (hh : ∀ j, 𝒢.EquivariantDomainMap X M (h (𝒢.T j))) :
    𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 2 + 4 * submodule_dimension_bound_of_span a 1) (alternating_log_derivation_pairing F G v h) := by
  have hr0 : 𝒢.ArithmeticScaleConditions a X M 0 :=
    arithmetic_scale_of_bound_le hr haM (by have := genus_bound_mono a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ submodule_dimension_bound_of_span a 2 := one_le_one_add_log_discr_1 a 2
  have hFi : ∀ i, 𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 2) (F i)⁻¹ := fun i =>
    equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) (equivariant_domain_inv hR hr0 (hF i))
  have hq : ∀ (d e : Derivation ℚ 𝒢.K 𝒢.K), (∀ j, 𝒢.EquivariantDomainMap X M (d (𝒢.T j))) →
      (∀ j, 𝒢.EquivariantDomainMap X M (e (𝒢.T j))) →
      ∀ i, 𝒢.EquivariantDomainMap X (M + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 1) (d (G i) * (e (F i) * (F i)⁻¹)) :=
    fun d e hd he i => domain_mul hR hs (by omega) hX ha
      (equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) (equivariant_domain_map_derivative hR hr (hG i) hd))
      (domain_mul hR hs (by omega) hX ha (equivariant_domain_map_derivative hR hr (hF i) he) (hFi i))
  have ht := fun i => equivariant_domain_sub hR hs (by omega) hX ha (hq h v hh wed_100 i) (hq v h wed_100 hh i)
  have hsum := projective_point_of_domain_maps hR hs (by omega) hX hκ ht
  have he : alternating_log_derivation_pairing F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [alternating_log_derivation_pairing, div_eq_mul_inv]
  rw [he]
  exact equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) hsum

end h_arg_6634

theorem lie_rat_smul_left {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅q • d, e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem lie_bracket_rat_smul {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅d, q • e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem commuting_derivations_relation {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K)
    (h_loc_1568 : ∀ a x, reflected_polynomial_derivation_bound f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0)
    (eventually_one_le_weighted_norm_sq h_arg_4542 : Fin r → ℚ) (y y' : Fin c → ℚ) :
    reflected_polynomial_derivation_bound f g ⁅∑ x, Sum.elim eventually_one_le_weighted_norm_sq y x • b (.inl x), ∑ x, Sum.elim h_arg_4542 y' x • b (.inl x)⁆ =
      ∑ i, ∑ j, (y i : K) * ((y' j : K) * reflected_polynomial_derivation_bound f g ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆) := by
  have h_loc_7610 : ∀ i a, reflected_polynomial_derivation_bound f g ⁅b (.inl (.inr i)), b (.inl (.inl a))⁆ = 0 := fun i a => by
    rw [← lie_skew, reflected_derivation_neg, h_loc_1568, neg_zero]
  have combine_arithmetic_bounds : ∀ d : Derivation ℚ K K, reflected_polynomial_derivation_bound f g ⁅d, ∑ x, Sum.elim h_arg_4542 y' x • b (.inl x)⁆ =
      ∑ x, ((Sum.elim h_arg_4542 y' x : ℚ) : K) * reflected_polynomial_derivation_bound f g ⁅d, b (.inl x)⁆ := fun d => by
    rw [lie_sum, reflected_derivation_finset_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [lie_bracket_rat_smul, reflected_derivation_rat_smul]
  rw [sum_lie, reflected_derivation_finset_sum, Fintype.sum_sum_type]
  have h1 : ∀ a, reflected_polynomial_derivation_bound f g
      ⁅Sum.elim eventually_one_le_weighted_norm_sq y (.inl a) • b (.inl (.inl a)), ∑ x, Sum.elim h_arg_4542 y' x • b (.inl x)⁆ = 0 := by
    intro a
    rw [lie_rat_smul_left, reflected_derivation_rat_smul, combine_arithmetic_bounds, Finset.sum_eq_zero fun x _ => by rw [h_loc_1568, mul_zero],
      mul_zero]
  rw [Finset.sum_eq_zero fun a _ => h1 a, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_rat_smul_left, reflected_derivation_rat_smul, combine_arithmetic_bounds, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun a _ => by rw [h_loc_7610, mul_zero], zero_add, Finset.mul_sum]
  rfl

theorem rational_matrix_bound_antitone {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : rational_matrix_bound_3 x V U G) (hle : G' ≤ G) :
    rational_matrix_bound_3 x V U G' := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact ⟨o, h1, hle.trans h2, h3⟩

theorem derivation_int_mul {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℤ) (t : K) :
    D (n * t) = n * D t := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem int_mul_mem_and_value {𝒢 : Germ ℚ} (n : ℤ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (n : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((n : 𝒢.K) * y) = n * 𝒢.z.val y := by
  have := rational_mul_mem_and_val (𝒢 := 𝒢) (n : ℚ) h
  push_cast at this
  exact this


end prime_abs_value_condition_2
end w_arith.V.number_field_polynomial_2
