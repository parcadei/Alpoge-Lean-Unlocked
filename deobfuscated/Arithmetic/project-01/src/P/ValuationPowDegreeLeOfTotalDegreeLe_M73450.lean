import Mathlib

namespace E291425
open IntermediateField WithZero
noncomputable section

class IsCurveFunctionField (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Prop where
  out : ∃ t : Φ, Transcendental k t ∧ FiniteDimensional k⟮t⟯ Φ

@[ext] structure Place_1 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] where
  val : Valuation Φ ℤᵐ⁰
  surj : Function.Surjective val
  const : ∀ c : k, c ≠ 0 → val (algebraMap k Φ c) = 1

def finrank_adjoin_le_card_of_galois_labels (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] (u : Φ) : ℕ := Module.finrank k⟮u⟯ Φ

def exi_111 {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] (φ : E →ₐ[k] L) : ℕ :=
  Module.finrank φ.fieldRange L

variable {k Φ : Type} [Field k] [Field Φ] [Algebra k Φ]

namespace Place_1
variable (v : Place_1 k Φ)

def valuation_pow_degree_le_of_total_degree_le (u : Φ) : ℤ := -log (v.val u)

def domain_vector_condition (u : Φ) (n : ℤ) : Prop := v.val u ≤ exp (-n)

def eventually_norm_sub_fderiv_le_second_variable : Φ := (v.surj (exp (-1))).choose

theorem valuation_gap_value : v.val v.eventually_norm_sub_fderiv_le_second_variable = exp (-1) := (v.surj (exp (-1))).choose_spec
theorem valuation_gap_ne_zero : v.eventually_norm_sub_fderiv_le_second_variable ≠ 0 := fun h => by
  have := v.valuation_gap_value
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm
@[simp] theorem uniformizer_order : v.valuation_pow_degree_le_of_total_degree_le v.eventually_norm_sub_fderiv_le_second_variable = 1 := by simp [valuation_pow_degree_le_of_total_degree_le, valuation_gap_value]
@[simp] theorem valuation_eq_exp_neg_order : v.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by simp [valuation_pow_degree_le_of_total_degree_le]
@[simp] theorem neighborhood_condition_prod : v.valuation_pow_degree_le_of_total_degree_le 1 = 0 := by simp [valuation_pow_degree_le_of_total_degree_le]
@[simp] theorem valuation_neg (u : Φ) : v.valuation_pow_degree_le_of_total_degree_le (-u) = v.valuation_pow_degree_le_of_total_degree_le u := by simp [valuation_pow_degree_le_of_total_degree_le]
@[simp] theorem valuation_exponent_inv_3 (u : Φ) : v.valuation_pow_degree_le_of_total_degree_le u⁻¹ = -v.valuation_pow_degree_le_of_total_degree_le u := by simp [valuation_pow_degree_le_of_total_degree_le]
@[simp] theorem valuation_exponent_pow (u : Φ) (n : ℕ) : v.valuation_pow_degree_le_of_total_degree_le (u ^ n) = n * v.valuation_pow_degree_le_of_total_degree_le u := by simp [valuation_pow_degree_le_of_total_degree_le]
@[simp] theorem valuation_exponent_zpow_1 (u : Φ) (n : ℤ) : v.valuation_pow_degree_le_of_total_degree_le (u ^ n) = n * v.valuation_pow_degree_le_of_total_degree_le u := by simp [valuation_pow_degree_le_of_total_degree_le]
@[simp] theorem order_constant_eq_zero (c : k) : v.valuation_pow_degree_le_of_total_degree_le (algebraMap k Φ c) = 0 := by
  by_cases h : c = 0
  · simp [h]
  · simp [valuation_pow_degree_le_of_total_degree_le, v.const c h]

theorem transfer_of_surjective_reindexing {u : Φ} (h : u ≠ 0) : v.val u = exp (-v.valuation_pow_degree_le_of_total_degree_le u) := by
  rw [valuation_pow_degree_le_of_total_degree_le, neg_neg, exp_log (by simpa using h)]

theorem valuation_exponent_mul {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.valuation_pow_degree_le_of_total_degree_le (u * w) = v.valuation_pow_degree_le_of_total_degree_le u + v.valuation_pow_degree_le_of_total_degree_le w := by
  rw [valuation_pow_degree_le_of_total_degree_le, map_mul, log_mul (by simpa using hu) (by simpa using hw), valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le]; ring

theorem ord_div {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.valuation_pow_degree_le_of_total_degree_le (u / w) = v.valuation_pow_degree_le_of_total_degree_le u - v.valuation_pow_degree_le_of_total_degree_le w := by
  rw [div_eq_mul_inv, v.valuation_exponent_mul hu (inv_ne_zero hw), valuation_exponent_inv_3]; ring

theorem submodule_exponent_prod {ι : Type*} (s : Finset ι) (u : ι → Φ) (h : ∀ i ∈ s, u i ≠ 0) :
    v.valuation_pow_degree_le_of_total_degree_le (∏ i ∈ s, u i) = ∑ i ∈ s, v.valuation_pow_degree_le_of_total_degree_le (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v.valuation_exponent_mul (h i (by simp))
      (Finset.prod_ne_zero_iff.2 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem domain_condition_iff_valuation_le {u : Φ} (h : u ≠ 0) {n : ℤ} : v.domain_vector_condition u n ↔ n ≤ v.valuation_pow_degree_le_of_total_degree_le u := by
  rw [domain_vector_condition, v.transfer_of_surjective_reindexing h, exp_le_exp]; omega

theorem order_condition_iff_div_uniformizer {u : Φ} {n : ℤ} : v.domain_vector_condition u n ↔ u = 0 ∨ n ≤ v.valuation_pow_degree_le_of_total_degree_le u := by
  by_cases h : u = 0
  · simp [h, domain_vector_condition]
  · simp [h, v.domain_condition_iff_valuation_le h]

@[simp] theorem local_rank_bound_of_over (n : ℤ) : v.domain_vector_condition 0 n := by simp [domain_vector_condition]
theorem valuation_exponent_spec_1 (u : Φ) : v.domain_vector_condition u (v.valuation_pow_degree_le_of_total_degree_le u) := v.order_condition_iff_div_uniformizer.2 (Or.inr le_rfl)
theorem domain_zero_iff_valuation_le_one {u : Φ} : v.domain_vector_condition u 0 ↔ v.val u ≤ 1 := by simp [domain_vector_condition]
theorem order_sub_const_iff {u : Φ} : v.domain_vector_condition u 1 ↔ v.val u < 1 := by
  by_cases h : u = 0
  · simp [h]
  · rw [v.domain_condition_iff_valuation_le h, v.transfer_of_surjective_reindexing h, ← exp_zero, exp_lt_exp]; omega
theorem constant_regular_at_place (c : k) : v.domain_vector_condition (algebraMap k Φ c) 0 := v.order_condition_iff_div_uniformizer.2 (Or.inr (by simp))
theorem order_one_iff_nonunit : v.domain_vector_condition 1 0 := v.order_condition_iff_div_uniformizer.2 (Or.inr (by simp))
theorem constant_domain_iff_zero {c : k} : v.domain_vector_condition (algebraMap k Φ c) 1 ↔ c = 0 := by
  rw [order_condition_iff_div_uniformizer]; simp

variable {v}
theorem domain_vector_condition.mono {u : Φ} {m n : ℤ} (h : v.domain_vector_condition u n) (hm : m ≤ n) : v.domain_vector_condition u m :=
  le_trans h (exp_le_exp.2 (by omega))
theorem domain_vector_condition.add {u w : Φ} {n : ℤ} (hu : v.domain_vector_condition u n) (hw : v.domain_vector_condition w n) : v.domain_vector_condition (u + w) n := v.val.map_add_le hu hw
theorem domain_vector_condition.exi_106 {u : Φ} {n : ℤ} (hu : v.domain_vector_condition u n) : v.domain_vector_condition (-u) n := by simpa [domain_vector_condition] using hu
theorem domain_vector_condition.fg_adjoin_and_is_transcendence_basis {u w : Φ} {n : ℤ} (hu : v.domain_vector_condition u n) (hw : v.domain_vector_condition w n) : v.domain_vector_condition (u - w) n := v.val.map_sub_le hu hw
theorem domain_vector_condition.mul {u w : Φ} {m n : ℤ} (hu : v.domain_vector_condition u m) (hw : v.domain_vector_condition w n) : v.domain_vector_condition (u * w) (m + n) := by
  unfold domain_vector_condition at *
  rw [map_mul, neg_add, exp_add]; exact mul_le_mul' hu hw
theorem domain_vector_condition.smul {u : Φ} {n : ℤ} (hu : v.domain_vector_condition u n) (c : k) : v.domain_vector_condition (c • u) n := by
  simpa [Algebra.smul_def] using (v.constant_regular_at_place c).mul hu
theorem domain_vector_condition.pol_100 {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ℤ} (h : ∀ i ∈ s, v.domain_vector_condition (u i) n) :
    v.domain_vector_condition (∑ i ∈ s, u i) n := v.val.map_sum_le h
theorem domain_vector_condition.witt_filtration_finset_prod {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ι → ℤ} (h : ∀ i ∈ s, v.domain_vector_condition (u i) (n i)) :
    v.domain_vector_condition (∏ i ∈ s, u i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.order_one_iff_nonunit
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem domain_vector_condition.pow {u : Φ} {n : ℤ} (hu : v.domain_vector_condition u n) (m : ℕ) : v.domain_vector_condition (u ^ m) (m * n) := by
  simpa using domain_vector_condition.witt_filtration_finset_prod (s := Finset.range m) (u := fun _ => u) (n := fun _ => n) fun _ _ => hu
theorem domain_vector_condition.aeval {σ : Type*} {y : σ → Φ} (hy : ∀ i, v.domain_vector_condition (y i) 0) (A : MvPolynomial σ k) :
    v.domain_vector_condition (MvPolynomial.aeval y A) 0 := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using v.constant_regular_at_place a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hy i)
theorem domain_vector_condition.cancel_nonzero_differentiable_factor {u w : Φ} {m n : ℤ} (h : v.domain_vector_condition (u * w) (m + n)) (hu : ¬ v.domain_vector_condition u (m + 1)) : v.domain_vector_condition w n := by
  by_cases hw : w = 0
  · simp [hw]
  have hu0 : u ≠ 0 := fun e => hu (by simp [e])
  rw [v.domain_condition_iff_valuation_le (mul_ne_zero hu0 hw), v.valuation_exponent_mul hu0 hw] at h
  rw [v.domain_condition_iff_valuation_le hu0] at hu
  rw [v.domain_condition_iff_valuation_le hw]; omega

variable (v)
def valuation_pair_one_supported {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ := -log (Finset.univ.sup fun i => v.val (y i))

def exists_derivation_prescribed_orders (D : Derivation k Φ Φ) : ℤ := v.valuation_pow_degree_le_of_total_degree_le (D v.eventually_norm_sub_fderiv_le_second_variable)
end Place_1

def ht (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ :=
  ∑ᶠ v : Place_1 k Φ, -v.valuation_pair_one_supported y

open Classical in
def aev_100 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Derivation k Φ Φ :=
  if h : ∃ D : Derivation k Φ Φ, D ≠ 0 then h.choose else 0

def exists_bounded_eliminant_of_invariant_family (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : ℤ := ∑ᶠ v : Place_1 k Φ, v.exists_derivation_prescribed_orders (aev_100 k Φ)

end
end E291425
