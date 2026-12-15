module
public import P.AlgebraicRelationOfCofiniteSpecializat_M84902
public import P.DeterminantFiberBound_M39675
public import P.WeightedDoubleExpSumLe_M48041
import all P.WeightedDoubleExpSumLe_M48041

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p} {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p}
  {m : PairedCoordinateIndices p → Fin r → Fin r → prime_complex_subring p} {R : PairedCoordinateIndices p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {U W : Sub p} {i y : ℕ} {X B : residue_ring_mod_nat p}

def bounded_comparison_of_total_degree (p : ℕ) [Fact p.Prime] : LinearMap.BilinForm (ZMod p) (residue_ring_mod_nat p) :=
  LinearMap.mk₂ _ (fun Y X => zmod_two_by_two_matrix_pairing X Y) (fun _ _ _ => matrix_pairing_add_right_1 _ _ _) (fun _ _ _ => matrix_pairing_smul_right _ _ _)
    (fun _ _ _ => matrix_pairing_add_left _ _ _) fun _ _ _ => by simp only [matrix_pairing_eq_1, Matrix.smul_apply, smul_eq_mul]; ring
def int_102 (U : Sub p) : Sub p := (bounded_comparison_of_total_degree p).orthogonal U
theorem mem_intertwining_iff_tensor : X ∈ int_102 U ↔ tensor_subspace_condition U X := Iff.rfl
theorem matrix_form_reflexive : (bounded_comparison_of_total_degree p).IsRefl := fun _ _ h => (matrix_pairing_comm_1 _ _).trans h
theorem matrix_form_nondegenerate : (bounded_comparison_of_total_degree p).Nondegenerate := (matrix_form_reflexive (p := p)).nondegenerate_iff_separatingLeft.2 fun _ h =>
  by_contra fun k => (exists_pairing_ne_zero k).elim fun Y a => a (h Y)
theorem finrank_intertwining_complement (U : Sub p) : finrank (ZMod p) (int_102 U) = 4 - finrank (ZMod p) U :=
  (LinearMap.BilinForm.finrank_orthogonal matrix_form_nondegenerate U).trans (by simp [finrank_matrix])
theorem det_add_scalar_mul (X Y : residue_ring_mod_nat p) (k : ZMod p) : (X + k • Y).det = X.det + k * zmod_two_by_two_matrix_pairing X Y + k ^ 2 * Y.det := by
  simp only [det_fin_two, matrix_pairing_eq_1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem singular_subspace_le_orthogonal (h : ¬ ∃ B ∈ W, B.det ≠ 0) : W ≤ int_102 W := fun X a Y b => by
  push Not at h
  show zmod_two_by_two_matrix_pairing X Y = 0
  simpa [h _ a, h _ b, h _ (W.add_mem a b)] using (det_add_scalar_mul X Y 1).symm
theorem inv_mem_of_residue_ne_zero (h : PolynomialListBounds i U) : (∃ B ∈ U, B.det ≠ 0) ∧ (i = 2 → ∃ B ∈ int_102 U, B.det ≠ 0) := by
  have a : ∃ B ∈ U, B.det ≠ 0 := h.2.elim (fun a => by_contra fun k => by
    have := Submodule.finrank_mono (singular_subspace_le_orthogonal k); rw [finrank_intertwining_complement, h.1, a.1] at this; omega) And.right
  refine ⟨a, fun e => by_contra fun k => k ?_⟩
  rwa [Submodule.eq_of_le_of_finrank_eq ((singular_subspace_le_orthogonal k).trans_eq (LinearMap.BilinForm.orthogonal_orthogonal matrix_form_nondegenerate matrix_form_reflexive U))
    (by rw [finrank_intertwining_complement, h.1, e])]

theorem card_subspace_eq_pow_finrank (W : Sub p) : (#{A | A ∈ W} : ℝ) = p ^ finrank (ZMod p) W := by
  rw [← Fintype.card_subtype, card_eq_pow_finrank (K := ZMod p), ZMod.card, Nat.cast_pow]

theorem card_det_fiber_le (s : ZMod p) (h : s ≠ 0 ∨ ∃ B ∈ W, B.det ≠ 0) :
    (#{A | A ∈ W ∧ A.det = s} : ℝ) * p ≤ 2 * p ^ finrank (ZMod p) W := by
  by_cases k : ∃ B ∈ W, B.det ≠ 0
  swap
  · rw [filter_false_of_mem fun A _ (a : A ∈ W ∧ A.det = s) => k ⟨A, a.1, a.2 ▸ h.resolve_right k⟩]; simp
  obtain ⟨B, a, e⟩ := k
  rw [← card_subspace_eq_pow_finrank, mul_comm 2]
  have := card_le_mul_card_image_of_maps_to (s := ({A | A ∈ W ∧ A.det = s} : Finset _) ×ˢ (univ : Finset (ZMod p)))
    (t := {A | A ∈ W}) (f := fun z => z.1 - z.2 • B) (fun z a' => by
      simpa using W.sub_mem (mem_filter.1 (mem_product.1 a').1).2.1 (W.smul_mem _ a)) 2 fun A _ => not_lt.1 fun l => by
    obtain ⟨⟨_, u⟩, ⟨_, v⟩, ⟨_, w⟩, hu, wed_100, hw, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := two_lt_card_iff.1 l
    simp only [mem_filter, mem_product, mem_univ, true_and, and_true, sub_eq_iff_eq_add] at hu wed_100 hw
    obtain ⟨⟨-, hu⟩, rfl⟩ := hu; obtain ⟨⟨-, wed_100⟩, rfl⟩ := wed_100; obtain ⟨⟨-, hw⟩, rfl⟩ := hw
    rw [det_add_scalar_mul] at hu wed_100 hw
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero e (sub_ne_zero.2 fun k : u = v => n1 (k ▸ rfl)))
      (sub_ne_zero.2 fun k : u = w => power_growth_estimate_of_le_pow (k ▸ rfl))) (sub_ne_zero.2 fun k : v = w => polynomial_bound_by_sixth_power (k ▸ rfl)) ?_
    linear_combination (v - w) * hu - (u - w) * wed_100 + (u - v) * hw
  rw [card_product, card_univ, ZMod.card, mul_comm 2] at this
  exact_mod_cast this

theorem card_transporter_mul_card_le {G α ι : Type} [Group G] [Fintype G] [Fintype ι] (f : G → α → α) (hf : ∀ h g x, f (h * g) x = f h (f g x))
    (x a : α) (h : ι → G) (hi : Function.Injective fun i => f (h i) a) : #{g | f g x = a} * Fintype.card ι ≤ Fintype.card G := by
  rw [← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun z => h z.2 * z.1) (fun _ _ => mem_univ _) fun z u z' v e => ?_
  have := congrArg (f · x) e
  simp only [hf, (mem_filter.1 (mem_product.1 u).1).2, (mem_filter.1 (mem_product.1 v).1).2] at this
  exact Prod.ext (by simpa [hi this] using e) (hi this)

theorem exists_max_valuation_on_progression (h : B ≠ 0) : ∃ g k : SL(2, ZMod p), (g.1 * B * k.1) 0 0 ≠ 0 := by
  by_contra! a
  let S : SL(2, ZMod p) := ⟨!![0, 1; -1, 0], by simp⟩
  have := a 1 1; have := a S 1; have := a 1 S; have := a S S
  refine h (by ext i j; fin_cases i <;> fin_cases j <;> simp_all [S, mul_apply, vecMul, dotProduct])

theorem transformed_eval_zero_iff (h : X ≠ 0) (g k : SL(2, ZMod p)) : g.1 * X * k.1 ≠ 0 := fun e => h (by
  simpa [Matrix.mul_assoc, mul_adjugate, ← Matrix.mul_assoc g.1.adjugate, adjugate_mul] using congrArg ((g⁻¹).1 * · * (k⁻¹).1) e)

theorem exi_113 (h : X ≠ 0) (B : residue_ring_mod_nat p) : (#{g : SL(2, ZMod p) | g.1 * X = B} : ℝ) * p ^ 2 ≤ 2 * Fintype.card SL(2, ZMod p) ∧
    (#{z : SL(2, ZMod p) × SL(2, ZMod p) | z.1.1 * X * (z.2⁻¹).1 = B} : ℝ) * p ^ 3 ≤ 2 * Fintype.card SL(2, ZMod p) ^ 2 := by
  by_cases e : B = 0
  · rw [filter_false_of_mem fun g _ a => transformed_eval_zero_iff h g 1 (by simpa [e] using a), filter_false_of_mem fun z _ a => transformed_eval_zero_iff h _ _ (a.trans e)]
    simp
  obtain ⟨g, k, a⟩ := exists_max_valuation_on_progression e
  let L : {x : ZMod p // ¬ x = 0} × ZMod p → SL(2, ZMod p) := fun z => ⟨!![z.1.1, 0; z.2, z.1.1⁻¹], by simp [z.1.2]⟩
  let T : ZMod p → SL(2, ZMod p) := fun z => ⟨!![1, z; 0, 1], by simp⟩
  have inj : Function.Injective fun z : ({x : ZMod p // ¬ x = 0} × ZMod p) × ZMod p => (L z.1).1 * (g.1 * B * k.1) * (T z.2).1 := by
    generalize g.1 * B * k.1 = C at a
    rintro ⟨⟨⟨u, hu⟩, s⟩, v⟩ ⟨⟨⟨u', _⟩, s'⟩, v'⟩ e
    obtain rfl : u = u' := by simpa [L, T, mul_apply, vecMul, dotProduct, a, hu] using congrFun (congrFun e 0) 0
    obtain rfl : s = s' := by simpa [L, T, mul_apply, vecMul, dotProduct, a, hu] using congrFun (congrFun e 1) 0
    obtain rfl : v = v' := by simpa [L, T, mul_apply, vecMul, dotProduct, a, hu] using congrFun (congrFun e 0) 1
    rfl
  have h1 := card_transporter_mul_card_le (fun (g : SL(2, ZMod p)) (X : residue_ring_mod_nat p) => g.1 * X) (fun _ _ _ => Matrix.mul_assoc _ _ _) X B (L · * g)
    fun z z' e => congrArg Prod.fst (@inj (z, 0) (z', 0) (by
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc] using congrArg (· * k.1 * (T 0).1) e))
  have h2 := card_transporter_mul_card_le (fun (z : SL(2, ZMod p) × SL(2, ZMod p)) (X : residue_ring_mod_nat p) => z.1.1 * X * (z.2⁻¹).1)
    (fun _ _ _ => by simp only [Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]) X B
    (fun z => (L z.1 * g, (k * T z.2)⁻¹)) fun z z' e => inj (by
      simpa only [inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc] using e)
  have p2 := (Fact.out : p.Prime).two_le
  have q : p ≤ 2 * (p - 1) := by omega
  simp only [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card] at h1 h2
  generalize p - 1 = q at *
  exact_mod_cast And.intro (le_trans (by rw [mul_left_comm, ← mul_assoc 2, sq]; gcongr) (Nat.mul_le_mul_left 2 h1))
    (le_trans (by rw [mul_left_comm, ← mul_assoc 2, ← mul_assoc 2, pow_three']; gcongr)
      (Nat.mul_le_mul_left 2 (h2.trans_eq (sq _).symm)))

noncomputable def o153732 (W : Sub p) (X : residue_ring_mod_nat p) : ℝ := #{g : SL(2, ZMod p) | g.1 * X ∈ W}

theorem pro_100 {ι : Type} [Fintype ι] (X : ι → residue_ring_mod_nat p) (h0 : ∀ l, X l ≠ 0 ∧ (X l).det = 0)
    (h : ∀ l l', (∀ v, X l *ᵥ v = 0 → X l' *ᵥ v = 0) → l = l') :
    ∑ l, o153732 W (X l) ≤ #{A | A ∈ W ∧ A.det = 0} * (2 * Fintype.card SL(2, ZMod p) / p ^ 2) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine (sum_le_sum (g := fun l => ∑ A with A ∈ W ∧ A.det = 0, (#{g : SL(2, ZMod p) | g.1 * X l = A} : ℝ)) fun l _ => ?_).trans ?_
  · rw [o153732, ← Nat.cast_sum, Nat.cast_le]
    exact le_trans (card_le_card fun g a => mem_biUnion.2 ⟨g.1 * X l, by simpa [(h0 l).2] using a, by simp⟩) card_biUnion_le
  rw [sum_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun A _ => ?_
  by_cases k : ∃ (l : ι) (g : SL(2, ZMod p)), g.1 * X l = A
  · obtain ⟨l, g, rfl⟩ := k
    rw [sum_eq_single l (fun l' _ n => ?_) (by simp), le_div_iff₀ (by positivity)]
    · exact (exi_113 (h0 l).1 _).1
    · rw [filter_false_of_mem fun g' _ e => n (h _ _ fun v a => eq_zero_of_mulVec_eq_zero (g.2.trans_ne one_ne_zero)
        (by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, a, mulVec_zero])), card_empty, Nat.cast_zero]
  · rw [sum_eq_zero fun l _ => by rw [filter_false_of_mem fun g _ e => k ⟨l, g, e⟩, card_empty, Nat.cast_zero]]
    positivity

theorem card_det_fiber_le_1 (W : Sub p) (s : ZMod p) : (#{A | A ∈ W ∧ A.det = s} : ℝ) ≤ p ^ finrank (ZMod p) W :=
  (Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun _ _ => And.left))).trans_eq (card_subspace_eq_pow_finrank W)

theorem orbit_count_le_card_sl (W : Sub p) (X : residue_ring_mod_nat p) : o153732 W X ≤ Fintype.card SL(2, ZMod p) := Nat.cast_le.2 (card_le_univ _)

theorem lie_character_index_unique {u : Fin 2 → ZMod p} (h : u ≠ 0) (l : Option (ZMod p)) : (exists_character_of_lie_compatibility 0 l u ≠ 0 ∧ (exists_character_of_lie_compatibility 0 l u).det = 0) ∧
    ∀ l' u', (∀ v, exists_character_of_lie_compatibility 0 l' u' *ᵥ v = 0 → exists_character_of_lie_compatibility 0 l u *ᵥ v = 0) → l' = l := by
  simp only [exists_character_of_lie_compatibility, if_true, vecMulVec_mulVec, op_smul_eq_smul, smul_eq_zero, h, or_false]
  refine ⟨⟨vecMulVec_ne_zero h (by cases l <;> simp [projective_representative, funext_iff]), by simp [det_fin_two, vecMulVec_apply]; ring⟩,
    fun l' u' a => ?_⟩
  have := a ![projective_representative l' 1 1, -projective_representative l' 1 0] (.inl (by simp [dotProduct]; ring))
  cases l <;> cases l' <;> simp_all [projective_representative, dotProduct, add_neg_eq_zero]

theorem weighted_matrix_exponential_sum_bound {v ρ : ℝ} (wed_100 : 0 < v) (family_projection_1 : 0 ≤ ρ) (M : ℕ)
    (hρ : ∀ u, u ≠ 0 → o153732 W (exists_character_of_lie_compatibility 0 none u) ≤ Fintype.card SL(2, ZMod p) * ρ) :
    ∑ a ∈ Icc 1 M, ∑ d ∈ Icc 1 M, ∑ b, (a : ℝ) * (exp (-(v * (a * d))) * o153732 W (prime_residue_element a b d)) ≤
      Fintype.card SL(2, ZMod p) / v ^ 2 * (12 * p ^ finrank (ZMod p) W / p ^ 3 + 2 * ρ + 2 / p ^ 3) := by
  have hp := (Fact.out : p.Prime).pos
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp
  have hG := cube_le_twice_card_special_linear (p := p)
  have s1 := weighted_double_exp_sum_le wed_100 M
  have s2 : ∑ a ∈ Icc 1 M, ∑ d ∈ Icc 1 M, (if p ∣ d then (a : ℝ) * exp (-(v * (a * d))) else 0) ≤ 2 / (v * p) ^ 2 :=
    (sum_le_sum fun a _ => (sum_over_divisible_le_sum_multiples hp M fun d => by positivity).trans_eq (sum_congr rfl fun d _ => by
      push_cast; ring_nf)).trans (weighted_double_exp_sum_le (by positivity) M)
  have mul_vec_eq_zero_of_det_ne_zero : ∑ a ∈ Icc 1 M, ∑ d ∈ Icc 1 M, (if p ∣ a then (a : ℝ) * exp (-(v * (a * d))) else 0) ≤ p * (2 / (v * p) ^ 2) := by
    simp only [sum_ite_irrel, sum_const_zero]
    refine ((sum_over_divisible_le_sum_multiples hp M fun a => by positivity).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left (weighted_double_exp_sum_le (by positivity) M) (by positivity))
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by push_cast; ring_nf
  have determinant_product_equations_of_pos : ∑ a ∈ Icc 1 M, ∑ d ∈ Icc 1 M, (if p ∣ a ∧ p ∣ d then (a : ℝ) * exp (-(v * (a * d))) else 0) ≤
      p * (2 / (v * p ^ 2) ^ 2) := by
    refine ((sum_multiples_le_double_sum hp M fun a d => by positivity).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left (weighted_double_exp_sum_le (by positivity) M) (by positivity))
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by push_cast; ring_nf
  have hw := card_det_fiber_le_1 W 0
  have key : ∀ a d : ℕ, ∑ b, o153732 W (prime_residue_element a b d) ≤ 2 * p ^ finrank (ZMod p) W + p ^ finrank (ZMod p) W *
      (2 * Fintype.card SL(2, ZMod p) / p ^ 2) * (if p ∣ d then 1 else 0) + p * (Fintype.card SL(2, ZMod p) * ρ) *
      (if p ∣ a then 1 else 0) + Fintype.card SL(2, ZMod p) * if p ∣ a ∧ p ∣ d then 1 else 0 := fun a d => by
    simp only [← ZMod.natCast_eq_zero_iff]
    by_cases ha : (a : ZMod p) = 0
    · refine (sum_le_sum (g := fun b => Fintype.card SL(2, ZMod p) * ρ + if b = 0 then (Fintype.card SL(2, ZMod p) *
        if (d : ZMod p) = 0 then 1 else 0 : ℝ) else 0) fun b _ => ?_).trans ?_
      · by_cases k : b = 0 ∧ (d : ZMod p) = 0
        · exact (orbit_count_le_card_sl _ _).trans (by simp only [k, if_true, mul_one, le_add_iff_nonneg_left]; positivity)
        · refine le_trans (le_of_eq_of_le (congrArg _ ?_) (hρ ![b, d] (by simpa using k))) (le_add_of_nonneg_right (by positivity))
          ext i j; fin_cases i <;> fin_cases j <;> simp [prime_residue_element, exists_character_of_lie_compatibility, projective_representative, vecMulVec_apply, ha]
      · simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true, ha, true_and]
        split_ifs <;> linarith [show (0 : ℝ) ≤ p ^ finrank (ZMod p) W by positivity,
          show (0 : ℝ) ≤ p ^ finrank (ZMod p) W * (2 * Fintype.card SL(2, ZMod p) / p ^ 2) by positivity]
    simp only [ha, false_and, if_false, mul_zero, add_zero]
    split_ifs with hd
    · refine (pro_100 _ (fun b => ⟨fun e => ha (by simpa [prime_residue_element] using congrFun (congrFun e 0) 0), by simp [prime_residue_element, hd]⟩)
        fun b b' k => ?_).trans (le_add_of_nonneg_of_le (by positivity) (by rw [mul_one]; gcongr))
      have := congrFun (k ![b, -a] (by ext i; fin_cases i <;> simp [prime_residue_element, hd, mulVec, dotProduct, mul_comm])) 0
      simpa [prime_residue_element, mulVec, dotProduct, ha, mul_comm, add_neg_eq_zero] using this
    · refine (sum_le_card_nsmul _ _ _ fun b _ => Nat.cast_le.2 (card_le_card_of_injOn (t := {A | A ∈ W ∧ A.det = a * d})
        (fun g => g.1 * prime_residue_element a b d) (fun g k => by simpa [prime_residue_element, g.2] using (mem_filter.1 k).2) fun g _ g' _ e => Subtype.ext
        (((isUnit_iff_isUnit_det _).2 (by simp [prime_residue_element, ha, hd])).mul_right_cancel e))).trans ?_
      simpa [mul_comm] using card_det_fiber_le (W := W) (a * d) (.inl (mul_ne_zero ha hd))
  simp only [← mul_assoc _ _ (o153732 W _), ← mul_sum _ _ (_ * exp _)]
  refine (sum_le_sum fun a _ => sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (key a d) (by positivity)).trans ?_
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  have period_function_space : 0 ≤ G := by linarith [pow_nonneg (zero_le_one.trans p1) 3]
  have wei_121 : (0 : ℝ) ≤ p ^ finrank (ZMod p) W := by positivity
  generalize (p : ℝ) ^ finrank (ZMod p) W = w at *
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left s1 (a := 2 * w) (by positivity))
    (mul_le_mul_of_nonneg_left s2 (a := w * (2 * G / p ^ 2)) (by positivity))) (mul_le_mul_of_nonneg_left mul_vec_eq_zero_of_det_ne_zero (a := p * (G * ρ))
    (by positivity))) (mul_le_mul_of_nonneg_left determinant_product_equations_of_pos period_function_space)).trans ?_)
  · simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by split_ifs <;> ring
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hG (mul_nonneg wei_121 (zero_le_one.trans p1)), mul_le_mul_of_nonneg_left p1 (mul_nonneg wei_121 period_function_space)]

theorem sum_over_compatible_places {κ : Type} [Fintype κ] (f : κ → residue_ring_mod_nat p) (x : ℝ) : ∑ z, wt i y U (f z) x =
    exp (-(2 * π / √y * x)) * #{z | f z ∈ U} + y / p ^ (4 - i) * (exp (-(2 * π * √y / p ^ 2 * x)) * #{z | f z ∈ int_102 U}) := by
  simp only [wt, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mem_intertwining_iff_tensor]
  ring_nf

end PrimeValuations.E
