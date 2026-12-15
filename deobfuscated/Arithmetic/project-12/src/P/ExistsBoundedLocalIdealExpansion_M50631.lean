module

public import P.AlgebraicIndependentOfAdjoinEqTop_M74047

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : determinant_product_equations → Prop} {a b w : DifferentialHeightData} {ι : Type}

private lemma exponent_sum_add (e e' : determinant_product_equations) : norm_sum_le_homogeneous_card (e + e') = norm_sum_le_homogeneous_card e + norm_sum_le_homogeneous_card e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma total_weight_single (i : ℕ) (k : ℤ) : norm_sum_le_homogeneous_card (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
private lemma norm_sum_eq_zero_of_weights_zero : norm_sum_le_homogeneous_card 0 = 0 := rfl
private lemma exponent_sum_eq_sum_range {e : determinant_product_equations} (h : ∀ j ∈ e.support, j < i) : norm_sum_le_homogeneous_card e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
private lemma abs_coeff_sum_eq_sum_of_support_subset {e : determinant_product_equations} {s : Finset ℕ} (h : e.support ⊆ s) : sum_nat_abs_coeff_le e = ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
private lemma exponent_norm_add_le (e e' : determinant_product_equations) : sum_nat_abs_coeff_le (e + e') ≤ sum_nat_abs_coeff_le e + sum_nat_abs_coeff_le e' := by
  rw [abs_coeff_sum_eq_sum_of_support_subset (Finsupp.support_add (g₁ := e) (g₂ := e')), abs_coeff_sum_eq_sum_of_support_subset (e := e) subset_union_left,
    abs_coeff_sum_eq_sum_of_support_subset (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
private lemma exponent_norm_single (i : ℕ) (k : ℤ) : sum_nat_abs_coeff_le (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
private lemma abs_coeff_le_sum_abs_coeff (e : determinant_product_equations) (k : ℕ) : (e k).natAbs ≤ sum_nat_abs_coeff_le e := by
  rw [abs_coeff_sum_eq_sum_of_support_subset (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

private lemma int_cast_eq_single_zero (z : ℤ) : (z : DifferentialHeightData) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
private lemma eq_sum_single_coeff (w : DifferentialHeightData) : w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm

private def wt (D : ℕ) (e : determinant_product_equations) : ℝ := 2 ^ ((sum_nat_abs_coeff_le e : ℝ) / D)
private lemma one_le_weight (D : ℕ) (e : determinant_product_equations) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma wt_nonneg (D : ℕ) (e : determinant_product_equations) : 0 ≤ wt D e := zero_le_one.trans (one_le_weight D e)
private lemma with_top_cast_add_le (D : ℕ) (e e' : determinant_product_equations) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast exponent_norm_add_le e e'
private lemma weighted_norm_finite_sum {s : Finset determinant_product_equations} (h : w.coeff.support ⊆ s) :
    isi_100 D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
private lemma weighted_norm_single (e : determinant_product_equations) (z : ℤ) : isi_100 D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  rw [isi_100, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
private lemma weighted_coeff_le_norm (e : determinant_product_equations) : |(w.coeff e : ℝ)| * wt D e ≤ isi_100 D w := by
  rw [weighted_norm_finite_sum (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (wt_nonneg D e)) (mem_insert_self _ _)
private lemma sum_abs_coeff_le_weighted_norm : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ isi_100 D w := by
  rw [weighted_norm_finite_sum Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_weight D e)

lemma matrix_norm_nonneg (D w) : 0 ≤ isi_100 D w :=
  (mul_nonneg (abs_nonneg _) (wt_nonneg D 0)).trans (weighted_coeff_le_norm (w := w) 0)
@[simp] lemma prime_local_map_zero : isi_100 D 0 = 0 := by simp [isi_100]
@[simp] lemma local_factor_one : isi_100 D 1 = 1 := by simp [AddMonoidAlgebra.one_def, weighted_norm_single, wt, sum_nat_abs_coeff_le]
@[simp] lemma local_integrality_neg : isi_100 D (-w) = isi_100 D w := by
  rw [weighted_norm_finite_sum (w := -w) (s := w.coeff.support) (by simp), weighted_norm_finite_sum (w := w) Subset.rfl]
  simp
lemma sum_abs_coeff_add_le : isi_100 D (a + b) ≤ isi_100 D a + isi_100 D b := by
  have h : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [weighted_norm_finite_sum h, weighted_norm_finite_sum (w := a) subset_union_left, weighted_norm_finite_sum (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (wt_nonneg D e)
private lemma weighted_norm_sum_le_2 (s : Finset ι) (f : ι → DifferentialHeightData) : isi_100 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, isi_100 D (f i) :=
  Finset.le_sum_of_subadditive (isi_100 D) prime_local_map_zero.le (fun _ _ => sum_abs_coeff_add_le) s f
lemma nonarchimedean_matrix_mul_bound : isi_100 D (a * b) ≤ isi_100 D a * isi_100 D b := by
  conv_lhs => rw [eq_sum_single_coeff a, eq_sum_single_coeff b, sum_mul_sum]
  rw [weighted_norm_finite_sum (w := a) Subset.rfl, weighted_norm_finite_sum (w := b) Subset.rfl, sum_mul_sum]
  refine (weighted_norm_sum_le_2 _ _).trans (sum_le_sum fun e _ => (weighted_norm_sum_le_2 _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, weighted_norm_single, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (with_top_cast_add_le D e e') (by positivity)
lemma differential_height_data_sum_le (s : Finset ι) (f : ι → DifferentialHeightData) : isi_100 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, isi_100 D (f i) := weighted_norm_sum_le_2 s f
lemma size_prod_le (s : Finset ι) (f : ι → DifferentialHeightData) : isi_100 D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, isi_100 D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact nonarchimedean_matrix_mul_bound.trans (mul_le_mul_of_nonneg_left ih (matrix_norm_nonneg _ _))
lemma is_admissible_scalar.exists_uniform_weight_power_bound (h : is_admissible_scalar w) : isi_100 D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma integral_bound_le_one (p : Prop) : isi_100 D (algebraic_independent_of_adjoin_eq_top p) ≤ 1 := (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top p).exists_uniform_weight_power_bound
lemma determinant_semi_invariant_mono {p : SignType × ℤ} (h : |p.2| ≤ D) : isi_100 D (mono i p) ≤ 2 := by
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [exponent_norm_single, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, weighted_norm_single]
  exact (mul_le_of_le_one_left (wt_nonneg _ _) h1).trans h2
lemma weighted_norm_monomial (e : determinant_product_equations) : isi_100 D (tripotent_period_estimate e) = 2 ^ ((sum_nat_abs_coeff_le e : ℝ) / D) := by simp [tripotent_period_estimate, weighted_norm_single, wt]
lemma exp_bound_of_scale_separation {c : ℕ} (h : isi_100 D w ≤ 2 ^ c) (e : determinant_product_equations) : |w.coeff e| ≤ 2 ^ c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (one_le_weight D e)).trans (weighted_coeff_le_norm (w := w) e)).trans h
  exact_mod_cast this
lemma exponential_scale_bound {c : ℕ} (hD : 0 < D) (h : isi_100 D w ≤ 2 ^ c) {e : determinant_product_equations} (he : e ∈ w.coeff.support) : sum_nat_abs_coeff_le e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (wt_nonneg D e) h1).trans (weighted_coeff_le_norm e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2

private lemma support_projector_single {e : determinant_product_equations} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    LieSupportProjector lo hi (AddMonoidAlgebra.single e z) := fun e' lie_bracket_eq_zero_of_ne => by
  rw [AddMonoidAlgebra.coeff_single] at lie_bracket_eq_zero_of_ne
  rwa [mem_singleton.1 (Finsupp.support_single_subset lie_bracket_eq_zero_of_ne)]
lemma LieSupportProjector.mono (h : LieSupportProjector lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : LieSupportProjector lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma LieSupportProjector.exists_bounded_local_ideal_expansion : LieSupportProjector lo hi 0 := fun e he => by simp at he
lemma LieSupportProjector.power_series_condition_map (z : ℤ) : LieSupportProjector lo hi (z : DifferentialHeightData) := int_cast_eq_single_zero z ▸ support_projector_single z (by simp)
lemma is_admissible_scalar.f670928 (h : is_admissible_scalar w) : LieSupportProjector lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact LieSupportProjector.power_series_condition_map _
lemma LieSupportProjector.add (h : LieSupportProjector lo hi a) (h' : LieSupportProjector lo hi b) : LieSupportProjector lo hi (a + b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
lemma LieSupportProjector.mul (h : LieSupportProjector lo hi a) (h' : LieSupportProjector lo hi b) : LieSupportProjector lo hi (a * b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
lemma LieSupportProjector.pol_100 {s : Finset ι} {f : ι → DifferentialHeightData} (h : ∀ i ∈ s, LieSupportProjector lo hi (f i)) : LieSupportProjector lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => LieSupportProjector.add) LieSupportProjector.exists_bounded_local_ideal_expansion h
lemma LieSupportProjector.witt_filtration_finset_prod {s : Finset ι} {f : ι → DifferentialHeightData} (h : ∀ i ∈ s, LieSupportProjector lo hi (f i)) : LieSupportProjector lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => LieSupportProjector.mul) is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928 h
lemma mono_mem_lie_window (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : LieSupportProjector lo hi (mono i p) :=
  support_projector_single _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
lemma monomial_support_in_interval {e : determinant_product_equations} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : LieSupportProjector lo hi (tripotent_period_estimate e) := support_projector_single 1 h

private lemma differential_equation_weight_zero : differential_equation_weight P 0 = 0 := by simp [differential_equation_weight]
private lemma dyadic_support_sum :
    differential_equation_weight P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-norm_sum_le_homogeneous_card e) else 0 := rfl
lemma differential_weight_add : differential_equation_weight P (a + b) = differential_equation_weight P a + differential_equation_weight P b := by
  unfold differential_equation_weight
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
lemma differential_weight_sum (s : Finset ι) (f : ι → DifferentialHeightData) : differential_equation_weight P (∑ i ∈ s, f i) = ∑ i ∈ s, differential_equation_weight P (f i) :=
  map_sum (⟨⟨differential_equation_weight P, differential_equation_weight_zero⟩, fun _ _ => differential_weight_add⟩ : DifferentialHeightData →+ ℚ) f s
lemma differential_weight_mul (z : ℤ) : differential_equation_weight P ((z : DifferentialHeightData) * w) = z * differential_equation_weight P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨differential_equation_weight P, differential_equation_weight_zero⟩, fun _ _ => differential_weight_add⟩ : DifferentialHeightData →+ ℚ) z w
lemma weighted_single_value (e : determinant_product_equations) (z : ℤ) :
    differential_equation_weight P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-norm_sum_le_homogeneous_card e) else 0 := by
  rw [differential_equation_weight, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma filtered_weight_mul_eval (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    differential_equation_weight P (a * b) = differential_equation_weight P a * ev b := by
  conv_lhs => rw [eq_sum_single_coeff a, eq_sum_single_coeff b, sum_mul_sum]
  rw [dyadic_support_sum (w := a), ev, dyadic_support_sum (w := b), sum_mul_sum, differential_weight_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [differential_weight_sum]
  refine sum_congr rfl fun e' lie_bracket_eq_zero_of_ne => ?_
  rw [AddMonoidAlgebra.single_mul_single, weighted_single_value, ite_eq_left trivial, if_congr (hP e e' lie_bracket_eq_zero_of_ne) rfl rfl]
  split_ifs
  · rw [exponent_sum_add, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
lemma ev_mul_congr : ev (a * b) = ev a * ev b := filtered_weight_mul_eval fun _ _ _ => Iff.rfl
lemma eval_mem_complexity_filtration_1 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  rw [ev, mono, weighted_single_value, ite_eq_left trivial, total_weight_single]
lemma evaluation_int_cast (z : ℤ) : ev (z : DifferentialHeightData) = z := by
  simp [ev, int_cast_eq_single_zero, weighted_single_value, norm_sum_eq_zero_of_weights_zero]
lemma weight_mul_of_support (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : LieSupportProjector i (i + 1) b) :
    differential_equation_weight P (a * b) = differential_equation_weight P a * ev b := by
  refine filtered_weight_mul_eval fun e e' lie_bracket_eq_zero_of_ne => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' lie_bracket_eq_zero_of_ne j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma determinant_bound_add_single (h : j ≤ i) (e : determinant_product_equations) (k : ℤ) : determinant_equation_bound H j (e + Finsupp.single i k) ↔ determinant_equation_bound H j e := by
  refine forall₂_congr fun l hl => ?_
  have : ∑ m ∈ range (l + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (l + 1), e m :=
    sum_congr rfl fun m hm => by
      have : m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
private lemma exists_bounded_positive_exponent_sum {e : determinant_product_equations} :
    determinant_equation_bound H (i + 1) e ↔ determinant_equation_bound H i e ∧ 0 < ∑ k ∈ range (i + 1), e k ∧ ∑ k ∈ range (i + 1), e k ≤ H i := by
  simp only [determinant_equation_bound, Nat.forall_lt_succ_right]
private lemma exists_positive_bounded_equation (h : LieSupportProjector 0 (i + 1) w) {e : determinant_product_equations} (he : e ∈ w.coeff.support) :
    determinant_equation_bound H (i + 1) e ↔ determinant_equation_bound H i e ∧ 0 < norm_sum_le_homogeneous_card e ∧ norm_sum_le_homogeneous_card e ≤ H i := by
  rw [exists_bounded_positive_exponent_sum, exponent_sum_eq_sum_range fun j hj => (h e he j hj).2]
private lemma equation_bound_le_previous (hi : 1 ≤ i) (h : LieSupportProjector 0 i w) {e : determinant_product_equations} (he : e ∈ w.coeff.support)
    (hw : determinant_equation_bound H i e) : 0 < norm_sum_le_homogeneous_card e ∧ norm_sum_le_homogeneous_card e ≤ H (i - 1) := by
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact ((exists_positive_bounded_equation h he).1 hw).2

private lemma filtered_weight_congr {Q : determinant_product_equations → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : differential_equation_weight P w = differential_equation_weight Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
private lemma filtered_weight_split (Q : determinant_product_equations → Prop) :
    differential_equation_weight P w = differential_equation_weight (fun e => P e ∧ Q e) w + differential_equation_weight (fun e => P e ∧ ¬ Q e) w := by
  simp only [dyadic_support_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
private lemma rational_weight_of_support_bound {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → norm_sum_le_homogeneous_card e ≤ k) : rational_weight_condition_1 (-k) (differential_equation_weight P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - norm_sum_le_homogeneous_card e).toNat else 0, ?_⟩
  rw [dyadic_support_sum, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
private lemma abs_filtered_weight_le_div_pow {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ norm_sum_le_homogeneous_card e) :
    (|differential_equation_weight P w| : ℝ) ≤ isi_100 D w / 2 ^ k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right sum_abs_coeff_le_weighted_norm (by positivity))
  rw [dyadic_support_sum, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity

lemma abs_derivation_defect_le (hi : 1 ≤ i) (h : LieSupportProjector 0 i w) : (|local_derivation_defect_le H i w| : ℝ) ≤ isi_100 D w := by
  simpa [local_derivation_defect_le] using abs_filtered_weight_le_div_pow (D := D) (k := 0) fun e he hw => (equation_bound_le_previous (H := H) hi h he hw).1.le
lemma derivation_defect_support (hi : 1 ≤ i) (h : LieSupportProjector 0 i w) : rational_weight_condition_1 (-(H (i - 1) : ℤ)) (local_derivation_defect_le H i w) :=
  rational_weight_of_support_bound fun _ he hw => (equation_bound_le_previous hi h he hw).2
lemma derivation_defect_succ_eq (hi : 1 ≤ i) (h : LieSupportProjector 0 i w) (hH : H (i - 1) ≤ H i) : local_derivation_defect_le H (i + 1) w = local_derivation_defect_le H i w := by
  refine filtered_weight_congr fun e he => ?_
  rw [exists_positive_bounded_equation (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := equation_bound_le_previous hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
lemma single_period_mul_eq_div (h : 0 < H 0) (z : ℤ) :
    local_derivation_defect_le H 1 (tripotent_period_estimate (Finsupp.single 0 (H 0)) * (z : DifferentialHeightData)) = z / 2 ^ H 0 := by
  have hw : determinant_equation_bound H 1 (Finsupp.single 0 (H 0)) := by simpa [determinant_equation_bound] using h
  rw [local_derivation_defect_le, mul_comm, differential_weight_mul, tripotent_period_estimate, weighted_single_value, ite_eq_left hw, total_weight_single]
  simp [div_eq_mul_inv]

lemma congruent_at_prime.exists_root_reflection_matrix {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : congruent_at_prime ε a a := ⟨0, by simpa using h⟩
lemma congruent_at_prime.trans {ε ε' a b c : ℚ} (h : congruent_at_prime ε a b) (h' : congruent_at_prime ε' b c) : congruent_at_prime (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
lemma congruent_at_prime.mono {ε ε' a b : ℚ} (h : congruent_at_prime ε a b) (h' : ε ≤ ε') : congruent_at_prime ε' a b := h.imp fun _ k => k.trans h'
lemma congruent_at_prime.leading_term_add_of_vanish {ε a b : ℚ} (h : congruent_at_prime ε a b) (c : ℚ) : congruent_at_prime ε (a + c) (b + c) := by
  simpa only [congruent_at_prime, add_sub_add_right_eq_sub] using h

theorem trunc {c s : ℕ} (h : LieSupportProjector 0 (i + 1) w) (hn : isi_100 D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    congruent_at_prime (1 / 2 ^ s) (local_derivation_defect_le H i w) (local_derivation_defect_le H (i + 1) w) := by
  obtain ⟨z, hz⟩ : rational_weight_condition_1 (-0) (differential_equation_weight (fun e => determinant_equation_bound H i e ∧ norm_sum_le_homogeneous_card e ≤ 0) w) := rational_weight_of_support_bound fun _ _ h => h.2
  have h_loc_18716 := abs_filtered_weight_le_div_pow (D := D) (w := w) (k := c + s)
    (P := fun e => (determinant_equation_bound H i e ∧ ¬ norm_sum_le_homogeneous_card e ≤ 0) ∧ ¬ norm_sum_le_homogeneous_card e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext : local_derivation_defect_le H (i + 1) w = differential_equation_weight (fun e => (determinant_equation_bound H i e ∧ ¬ norm_sum_le_homogeneous_card e ≤ 0) ∧ norm_sum_le_homogeneous_card e ≤ H i) w :=
    filtered_weight_congr fun e he => by rw [exists_positive_bounded_equation h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, local_derivation_defect_le, filtered_weight_split fun e => norm_sum_le_homogeneous_card e ≤ 0, hz,
    filtered_weight_split (P := fun e => determinant_equation_bound H i e ∧ ¬ norm_sum_le_homogeneous_card e ≤ 0) fun e => norm_sum_le_homogeneous_card e ≤ H i]
  have hle : isi_100 D w / 2 ^ (c + s) ≤ 1 / 2 ^ s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq : |differential_equation_weight (fun e => (determinant_equation_bound H i e ∧ ¬ norm_sum_le_homogeneous_card e ≤ 0) ∧ ¬ norm_sum_le_homogeneous_card e ≤ H i) w| ≤ 1 / 2 ^ s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h_loc_18716.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring

lemma height_data_comparison.exists_root_reflection_matrix (w : DifferentialHeightData) : height_data_comparison i w w := fun _ _ _ => rfl
lemma height_data_comparison.mul {a' b' : DifferentialHeightData} (h : height_data_comparison i a' a) (h' : height_data_comparison i b' b) : height_data_comparison i (a' * b') (a * b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
lemma height_data_comparison.pol_100 {s : Finset ι} {f f' : ι → DifferentialHeightData} (h : ∀ k ∈ s, height_data_comparison i (f' k) (f k)) :
    height_data_comparison i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, differential_weight_sum, differential_weight_sum]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma height_data_comparison.witt_filtration_finset_prod {s : Finset ι} {f f' : ι → DifferentialHeightData} (h : ∀ k ∈ s, height_data_comparison i (f' k) (f k)) :
    height_data_comparison i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact height_data_comparison.exists_root_reflection_matrix _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
lemma height_data_comparison.local_derivation_defect_le {a' : DifferentialHeightData} (h : height_data_comparison i a' a) (L : DifferentialHeightData) : local_derivation_defect_le H i (L * a') = local_derivation_defect_le H i (L * a) :=
  h _ (fun e k => determinant_bound_add_single le_rfl e k) L
private lemma exists_signed_binary_expansion : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c + 1, n, h => by
    by_cases hn : n < 2 ^ c
    · obtain ⟨b, hb⟩ := exists_signed_binary_expansion hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := exists_signed_binary_expansion (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
lemma exists_indep_uniform_split {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  have hlt : z.natAbs < 2 ^ (c + 1) := by
    have : z.natAbs ≤ 2 ^ c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := exists_signed_binary_expansion hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
def weighted_determinant_equations {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : determinant_product_equations := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section weighted_determinant_equations
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma weighted_determinant_apply (wed_100 : v.Injective) (n : R → ℕ) (r : R) : weighted_determinant_equations v d n (v r) = (n r : ℤ) - d := by
  rw [weighted_determinant_equations, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (wed_100.ne hr).symm,
    Finsupp.single_eq_same]
private lemma encoded_exponent_eq_zero_off_range (n : R → ℕ) (hj : j ∉ Set.range v) : weighted_determinant_equations v d n j = 0 := by
  rw [weighted_determinant_equations, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
private lemma encoded_exponent_injective (wed_100 : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => weighted_determinant_equations v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e : determinant_product_equations => e (v r)) h
  simp only [weighted_determinant_apply wed_100] at this
  omega
private lemma exists_bounded_exponent_encoding (wed_100 : v.Injective) {e : determinant_product_equations} (hl : sum_nat_abs_coeff_le e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (weighted_determinant_equations v d fun r => n r) = e := by
  have hb : ∀ r, (e (v r)).natAbs ≤ d := fun r => (abs_coeff_le_sum_abs_coeff e _).trans hl
  refine ⟨fun r => ⟨(e (v r) + d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [weighted_determinant_apply wed_100]
    omega
  · rw [encoded_exponent_eq_zero_off_range _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end weighted_determinant_equations

private lemma dyadic_monomial_comparison (s : SignType) (k : ℕ) : height_data_comparison i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : DifferentialHeightData) :=
  fun P hP L => by
    rw [weight_mul_of_support hP (mono_mem_lie_window _ le_rfl (Nat.lt_succ_self i)), eval_mem_complexity_filtration_1, mul_comm L, differential_weight_mul, mul_comm]
    simp

theorem inp_100 {R : Type} [Fintype R] {v : R → ℕ} (wed_100 : v.Injective) {c : ℕ} (hD : 0 < D) (h : isi_100 D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      height_data_comparison i (∑ n, ∑ k, tripotent_period_estimate (weighted_determinant_equations v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  set ex : (R → Fin (2 * (D * c) + 1)) → determinant_product_equations := fun n => weighted_determinant_equations v (D * c) fun r => n r with hex
  choose b hb using fun n => exists_indep_uniform_split (exp_bound_of_scale_separation h (ex n))
  refine ⟨b, ?_⟩
  have hsupp : w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := exists_bounded_exponent_encoding wed_100 (exponential_scale_bound hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum : ∑ n, ∑ k, tripotent_period_estimate (ex n) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : DifferentialHeightData) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (encoded_exponent_injective wed_100).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, int_cast_eq_single_zero, tripotent_period_estimate, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact height_data_comparison.pol_100 fun n _ => height_data_comparison.pol_100 fun k _ => (height_data_comparison.exists_root_reflection_matrix _).mul (dyadic_monomial_comparison _ _)

end
end Ari_102.PolynomialEliminationData
