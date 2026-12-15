module
public import P.AlgebraicIndependentOfAdjoinEqTop_M74047

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : determinant_product_equations → Prop} {a b w : DifferentialHeightData} {ι : Type}

private lemma exponent_sum_add (e e' : determinant_product_equations) : norm_sum_le_homogeneous_card (e + e') = norm_sum_le_homogeneous_card e + norm_sum_le_homogeneous_card e' := by
  unfold norm_sum_le_homogeneous_card; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma total_weight_single (i : ℕ) (k : ℤ) : norm_sum_le_homogeneous_card (Finsupp.single i k) = k := by
  unfold norm_sum_le_homogeneous_card; exact Finsupp.sum_single_index rfl
private lemma exponent_sum_eq_sum_range {e : determinant_product_equations} (h : ∀ j ∈ e.support, j < i) : norm_sum_le_homogeneous_card e = ∑ k ∈ range i, e k := by
  unfold norm_sum_le_homogeneous_card; exact Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ (fun _ _ => rfl)
private lemma abs_coeff_sum_eq_sum_of_support_subset {e : determinant_product_equations} {s : Finset ℕ} (h : e.support ⊆ s) : sum_nat_abs_coeff_le e = ∑ k ∈ s, (e k).natAbs := by
  unfold sum_nat_abs_coeff_le; exact Finsupp.sum_of_support_subset e h _ (fun _ _ => rfl)
private lemma exponent_norm_add_le (e e' : determinant_product_equations) : sum_nat_abs_coeff_le (e + e') ≤ sum_nat_abs_coeff_le e + sum_nat_abs_coeff_le e' := by
  rw [abs_coeff_sum_eq_sum_of_support_subset Finsupp.support_add, abs_coeff_sum_eq_sum_of_support_subset (subset_union_left : e.support ⊆ e.support ∪ e'.support),
    abs_coeff_sum_eq_sum_of_support_subset (subset_union_right : e'.support ⊆ e.support ∪ e'.support), ← sum_add_distrib]
  exact sum_le_sum fun k _ => by simp only [Finsupp.add_apply]; exact Int.natAbs_add_le _ _
private lemma exponent_norm_single (i : ℕ) (k : ℤ) : sum_nat_abs_coeff_le (Finsupp.single i k) = k.natAbs := by
  unfold sum_nat_abs_coeff_le; exact Finsupp.sum_single_index rfl
private lemma abs_coeff_le_sum_abs_coeff (e : determinant_product_equations) (k : ℕ) : (e k).natAbs ≤ sum_nat_abs_coeff_le e := by
  rw [abs_coeff_sum_eq_sum_of_support_subset (subset_insert k e.support)]
  exact single_le_sum (f := fun j => (e j).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self k _)

private lemma int_cast_eq_single_zero (z : ℤ) : (z : DifferentialHeightData) = AddMonoidAlgebra.single 0 z := by rfl

private def wt (D : ℕ) (e : determinant_product_equations) : ℝ := 2 ^ ((sum_nat_abs_coeff_le e : ℝ) / D)
private lemma one_le_weight (D : ℕ) (e : determinant_product_equations) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma with_top_cast_add_le (D : ℕ) (e e' : determinant_product_equations) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast exponent_norm_add_le e e'
private lemma weighted_norm_finite_sum {s : Finset determinant_product_equations} (h : w.coeff.support ⊆ s) :
    isi_100 D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e := by
  unfold isi_100; exact Finsupp.sum_of_support_subset _ h _ (fun _ _ => by simp)
private lemma weighted_norm_single (e : determinant_product_equations) (z : ℤ) : isi_100 D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  unfold isi_100; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; rfl
private lemma weighted_coeff_le_norm (e : determinant_product_equations) : |(w.coeff e : ℝ)| * wt D e ≤ isi_100 D w := by
  rw [weighted_norm_finite_sum (subset_insert e _)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_weight D e))) (mem_insert_self e _)
private lemma sum_abs_coeff_le_weighted_norm : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ isi_100 D w := by
  rw [weighted_norm_finite_sum subset_rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_weight D e)

lemma matrix_norm_nonneg (D w) : 0 ≤ isi_100 D w := by
  rw [weighted_norm_finite_sum subset_rfl]; exact sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_weight D e))
@[simp] lemma prime_local_map_zero : isi_100 D 0 = 0 := by simp [isi_100]
@[simp] lemma local_factor_one : isi_100 D 1 = 1 := by rw [AddMonoidAlgebra.one_def, weighted_norm_single]; simp [wt, sum_nat_abs_coeff_le]
@[simp] lemma local_integrality_neg : isi_100 D (-w) = isi_100 D w := by
  unfold isi_100; rw [AddMonoidAlgebra.coeff_neg, Finsupp.sum_neg_index (by simp)]; simp
lemma sum_abs_coeff_add_le : isi_100 D (a + b) ≤ isi_100 D a + isi_100 D b := by
  rw [weighted_norm_finite_sum (w := a + b) (s := a.coeff.support ∪ b.coeff.support) Finsupp.support_add,
    weighted_norm_finite_sum (w := a) (s := a.coeff.support ∪ b.coeff.support) subset_union_left,
    weighted_norm_finite_sum (w := b) (s := a.coeff.support ∪ b.coeff.support) subset_union_right, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans (one_le_weight D e))
lemma differential_height_data_sum_le (s : Finset ι) (f : ι → DifferentialHeightData) : isi_100 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, isi_100 D (f i) := by
  exact Finset.le_sum_of_subadditive (isi_100 D) prime_local_map_zero.le (fun _ _ => sum_abs_coeff_add_le) s f
lemma nonarchimedean_matrix_mul_bound : isi_100 D (a * b) ≤ isi_100 D a * isi_100 D b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  rw [Finsupp.sum, Finsupp.sum, sum_mul_sum]
  refine (differential_height_data_sum_le _ _).trans ?_
  rw [weighted_norm_finite_sum (w := a) subset_rfl, weighted_norm_finite_sum (w := b) subset_rfl, sum_mul_sum]
  refine sum_le_sum fun e _ => (differential_height_data_sum_le _ _).trans (sum_le_sum fun e' _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, weighted_norm_single, Int.cast_mul, abs_mul]
  calc |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * wt D (e + e')
      ≤ |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * (wt D e * wt D e') :=
        mul_le_mul_of_nonneg_left (with_top_cast_add_le D e e') (by positivity)
    _ = _ := by ring
lemma size_prod_le (s : Finset ι) (f : ι → DifferentialHeightData) : isi_100 D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, isi_100 D (f i) := by
  refine Finset.prod_hom_rel (r := fun x y => isi_100 D x ≤ y) local_factor_one.le (fun k x y h => ?_)
  exact nonarchimedean_matrix_mul_bound.trans (mul_le_mul_of_nonneg_left h (matrix_norm_nonneg _ _))
lemma is_admissible_scalar.exists_uniform_weight_power_bound (h : is_admissible_scalar w) : isi_100 D w ≤ 1 := by obtain ⟨s, rfl⟩ := h; cases s <;> simp
lemma integral_bound_le_one (p : Prop) : isi_100 D (algebraic_independent_of_adjoin_eq_top p) ≤ 1 := (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top p).exists_uniform_weight_power_bound
lemma determinant_semi_invariant_mono {p : SignType × ℤ} (h : |p.2| ≤ D) : isi_100 D (mono i p) ≤ 2 := by
  unfold mono
  rw [weighted_norm_single]
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h3 : (p.2.natAbs : ℝ) ≤ D := by
    have : (p.2.natAbs : ℤ) ≤ D := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    unfold wt; rw [exponent_norm_single]
    calc (2 : ℝ) ^ ((p.2.natAbs : ℝ) / D) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ h3 (Nat.cast_nonneg _))
      _ = 2 := Real.rpow_one 2
  calc _ ≤ 1 * 2 := mul_le_mul h1 h2 (zero_le_one.trans (one_le_weight _ _)) zero_le_one
    _ = 2 := one_mul 2
lemma weighted_norm_monomial (e : determinant_product_equations) : isi_100 D (tripotent_period_estimate e) = 2 ^ ((sum_nat_abs_coeff_le e : ℝ) / D) := by unfold tripotent_period_estimate; rw [weighted_norm_single]; simp [wt]
lemma exp_bound_of_scale_separation {c : ℕ} (h : isi_100 D w ≤ 2 ^ c) (e : determinant_product_equations) : |w.coeff e| ≤ 2 ^ c := by
  have h2 : |(w.coeff e : ℝ)| ≤ 2 ^ c :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_weight D e)).trans ((weighted_coeff_le_norm e).trans h)
  exact_mod_cast h2
lemma exponential_scale_bound {c : ℕ} (hD : 0 < D) (h : isi_100 D w ≤ 2 ^ c) {e : determinant_product_equations} (he : e ∈ w.coeff.support) : sum_nat_abs_coeff_le e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ c :=
    (le_mul_of_one_le_left (zero_le_one.trans (one_le_weight D e)) h1).trans ((weighted_coeff_le_norm e).trans h)
  unfold wt at h2
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀ (by exact_mod_cast hD)] at h2
  exact_mod_cast (show (sum_nat_abs_coeff_le e : ℝ) ≤ (D : ℝ) * c by linarith)

private lemma support_projector_single {e : determinant_product_equations} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    LieSupportProjector lo hi (AddMonoidAlgebra.single e z) := by
  intro e' lie_bracket_eq_zero_of_ne
  rw [AddMonoidAlgebra.coeff_single] at lie_bracket_eq_zero_of_ne
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset lie_bracket_eq_zero_of_ne)]
  exact h
lemma LieSupportProjector.mono (h : LieSupportProjector lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : LieSupportProjector lo' hi' w := by
  exact fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma LieSupportProjector.exists_bounded_local_ideal_expansion : LieSupportProjector lo hi 0 := by intro e he; simp at he
lemma LieSupportProjector.power_series_condition_map (z : ℤ) : LieSupportProjector lo hi (z : DifferentialHeightData) := by rw [int_cast_eq_single_zero]; exact support_projector_single z (by simp)
lemma is_admissible_scalar.f670928 (h : is_admissible_scalar w) : LieSupportProjector lo hi w := by obtain ⟨s, rfl⟩ := h; rw [← SignType.intCast_cast]; exact LieSupportProjector.power_series_condition_map _
lemma LieSupportProjector.add (h : LieSupportProjector lo hi a) (h' : LieSupportProjector lo hi b) : LieSupportProjector lo hi (a + b) := by
  intro e he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h1 | h1
  exacts [h e h1, h' e h1]
lemma LieSupportProjector.mul (h : LieSupportProjector lo hi a) (h' : LieSupportProjector lo hi b) : LieSupportProjector lo hi (a * b) := by
  intro e he j hj
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  rcases Finset.mem_union.1 (Finsupp.support_add hj) with h1 | h1
  exacts [h x hx j h1, h' y hy j h1]
lemma LieSupportProjector.pol_100 {s : Finset ι} {f : ι → DifferentialHeightData} (h : ∀ i ∈ s, LieSupportProjector lo hi (f i)) : LieSupportProjector lo hi (∑ i ∈ s, f i) := by
  exact Finset.sum_induction f (LieSupportProjector lo hi) (fun _ _ => LieSupportProjector.add) LieSupportProjector.exists_bounded_local_ideal_expansion h
lemma LieSupportProjector.witt_filtration_finset_prod {s : Finset ι} {f : ι → DifferentialHeightData} (h : ∀ i ∈ s, LieSupportProjector lo hi (f i)) : LieSupportProjector lo hi (∏ i ∈ s, f i) := by
  exact Finset.prod_induction f (LieSupportProjector lo hi) (fun _ _ => LieSupportProjector.mul) (by simpa using LieSupportProjector.power_series_condition_map (lo := lo) (hi := hi) 1) h
lemma mono_mem_lie_window (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : LieSupportProjector lo hi (mono i p) := by
  unfold mono; exact support_projector_single _ fun j hj => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]; exact ⟨h1, h2⟩
lemma monomial_support_in_interval {e : determinant_product_equations} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : LieSupportProjector lo hi (tripotent_period_estimate e) := support_projector_single 1 h

private lemma dyadic_support_sum :
    differential_equation_weight P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-norm_sum_le_homogeneous_card e) else 0 := rfl
lemma differential_weight_add : differential_equation_weight P (a + b) = differential_equation_weight P a + differential_equation_weight P b := by
  unfold differential_equation_weight; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun e x y => by split_ifs <;> push_cast <;> ring)
lemma differential_weight_sum (s : Finset ι) (f : ι → DifferentialHeightData) : differential_equation_weight P (∑ i ∈ s, f i) = ∑ i ∈ s, differential_equation_weight P (f i) := by
  exact map_sum (AddMonoidHom.mk' (differential_equation_weight P) fun _ _ => differential_weight_add) f s
lemma differential_weight_mul (z : ℤ) : differential_equation_weight P ((z : DifferentialHeightData) * w) = z * differential_equation_weight P w := by
  have := map_zsmul (AddMonoidHom.mk' (differential_equation_weight P) fun _ _ => differential_weight_add) z w
  simpa [zsmul_eq_mul] using this
lemma weighted_single_value (e : determinant_product_equations) (z : ℤ) :
    differential_equation_weight P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-norm_sum_le_homogeneous_card e) else 0 := by
  unfold differential_equation_weight; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma filtered_weight_mul_eval (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    differential_equation_weight P (a * b) = differential_equation_weight P a * ev b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  simp only [Finsupp.sum, sum_mul_sum, AddMonoidAlgebra.single_mul_single, differential_weight_sum, weighted_single_value, ev, ↓reduceIte]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' lie_bracket_eq_zero_of_ne => ?_
  rw [hP e e' lie_bracket_eq_zero_of_ne, exponent_sum_add, neg_add, zpow_add₀ two_ne_zero]
  split_ifs <;> push_cast <;> ring
lemma ev_mul_congr : ev (a * b) = ev a * ev b := filtered_weight_mul_eval (P := fun _ => True) fun _ _ _ => Iff.rfl
lemma eval_mem_complexity_filtration_1 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  unfold ev mono; rw [weighted_single_value, total_weight_single, ite_eq_left trivial]
lemma evaluation_int_cast (z : ℤ) : ev (z : DifferentialHeightData) = z := by rw [int_cast_eq_single_zero]; unfold ev; rw [weighted_single_value]; simp [norm_sum_le_homogeneous_card]
lemma weight_mul_of_support (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : LieSupportProjector i (i + 1) b) :
    differential_equation_weight P (a * b) = differential_equation_weight P a * ev b := by
  refine filtered_weight_mul_eval fun e e' lie_bracket_eq_zero_of_ne => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' lie_bracket_eq_zero_of_ne j hj; rw [Finset.mem_singleton]; omega
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma determinant_bound_add_single (h : j ≤ i) (e : determinant_product_equations) (k : ℤ) : determinant_equation_bound H j (e + Finsupp.single i k) ↔ determinant_equation_bound H j e := by
  have key : ∀ j' < j, ∑ m ∈ range (j' + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (j' + 1), e m := by
    intro j' hj'
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by omega), add_zero]
  unfold determinant_equation_bound
  exact forall₂_congr fun j' hj' => by rw [key j' hj']
private lemma exists_positive_bounded_equation (h : LieSupportProjector 0 (i + 1) w) {e : determinant_product_equations} (he : e ∈ w.coeff.support) :
    determinant_equation_bound H (i + 1) e ↔ determinant_equation_bound H i e ∧ 0 < norm_sum_le_homogeneous_card e ∧ norm_sum_le_homogeneous_card e ≤ H i := by
  have ht := exponent_sum_eq_sum_range (i := i + 1) fun j hj => (h e he j hj).2
  unfold determinant_equation_bound
  rw [Nat.forall_lt_succ_right, ht]
private lemma equation_bound_le_previous (hi : 1 ≤ i) (h : LieSupportProjector 0 i w) {e : determinant_product_equations} (he : e ∈ w.coeff.support)
    (hw : determinant_equation_bound H i e) : 0 < norm_sum_le_homogeneous_card e ∧ norm_sum_le_homogeneous_card e ≤ H (i - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  simpa using ((exists_positive_bounded_equation (H := H) h he).1 hw).2

private lemma filtered_weight_congr {Q : determinant_product_equations → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : differential_equation_weight P w = differential_equation_weight Q w := by
  rw [dyadic_support_sum, dyadic_support_sum]
  exact sum_congr rfl fun e he => by simp only [h e he]
private lemma filtered_weight_split (Q : determinant_product_equations → Prop) :
    differential_equation_weight P w = differential_equation_weight (fun e => P e ∧ Q e) w + differential_equation_weight (fun e => P e ∧ ¬ Q e) w := by
  simp only [dyadic_support_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hp : P e <;> by_cases hq : Q e <;> simp [hp, hq]
private lemma rational_weight_of_support_bound {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → norm_sum_le_homogeneous_card e ≤ k) : rational_weight_condition_1 (-k) (differential_equation_weight P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - norm_sum_le_homogeneous_card e).toNat else 0, ?_⟩
  rw [dyadic_support_sum, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · have h1 := h e he hp
    push_cast
    rw [show ((2 : ℚ) ^ (k - norm_sum_le_homogeneous_card e).toNat) = (2 : ℚ) ^ (k - norm_sum_le_homogeneous_card e) by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
    rw [mul_left_comm, ← zpow_add₀ two_ne_zero, show -k + (k - norm_sum_le_homogeneous_card e) = -norm_sum_le_homogeneous_card e by ring]
  · simp
private lemma abs_filtered_weight_le_div_pow {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ norm_sum_le_homogeneous_card e) :
    (|differential_equation_weight P w| : ℝ) ≤ isi_100 D w / 2 ^ k := by
  have h1 : |differential_equation_weight P w| ≤ (∑ e ∈ w.coeff.support, |(w.coeff e : ℚ)|) / 2 ^ k := by
    rw [dyadic_support_sum, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    split_ifs with hp
    · rw [abs_mul, abs_of_pos (zpow_pos two_pos (-norm_sum_le_homogeneous_card e) : (0 : ℚ) < 2 ^ (-norm_sum_le_homogeneous_card e)), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two ?_) (abs_nonneg _)
      have := h e he hp; omega
    · rw [abs_zero]; positivity
  have h2 := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at h2 ⊢
  exact h2.trans (div_le_div_of_nonneg_right sum_abs_coeff_le_weighted_norm (by positivity))

lemma abs_derivation_defect_le (hi : 1 ≤ i) (h : LieSupportProjector 0 i w) : (|local_derivation_defect_le H i w| : ℝ) ≤ isi_100 D w := by
  have := abs_filtered_weight_le_div_pow (D := D) (P := determinant_equation_bound H i) (w := w) (k := 0) fun e he hw => (equation_bound_le_previous hi h he hw).1.le
  unfold local_derivation_defect_le
  simpa using this
lemma derivation_defect_support (hi : 1 ≤ i) (h : LieSupportProjector 0 i w) : rational_weight_condition_1 (-(H (i - 1) : ℤ)) (local_derivation_defect_le H i w) := by
  exact rational_weight_of_support_bound fun e he hw => (equation_bound_le_previous hi h he hw).2
lemma derivation_defect_succ_eq (hi : 1 ≤ i) (h : LieSupportProjector 0 i w) (hH : H (i - 1) ≤ H i) : local_derivation_defect_le H (i + 1) w = local_derivation_defect_le H i w := by
  unfold local_derivation_defect_le
  refine filtered_weight_congr fun e he => ?_
  rw [exists_positive_bounded_equation (h.mono le_rfl (Nat.le_succ i)) he]
  constructor
  · exact fun h' => h'.1
  · intro hw
    have := equation_bound_le_previous hi h he hw
    exact ⟨hw, this.1, this.2.trans (by exact_mod_cast hH)⟩
lemma single_period_mul_eq_div (h : 0 < H 0) (z : ℤ) :
    local_derivation_defect_le H 1 (tripotent_period_estimate (Finsupp.single 0 (H 0)) * (z : DifferentialHeightData)) = z / 2 ^ H 0 := by
  unfold local_derivation_defect_le tripotent_period_estimate
  rw [mul_comm, differential_weight_mul, weighted_single_value, total_weight_single, ite_eq_left ?_]
  · simp [zpow_neg, div_eq_mul_inv]
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp [h]

lemma congruent_at_prime.exists_root_reflection_matrix {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : congruent_at_prime ε a a := ⟨0, by simpa using h⟩
lemma congruent_at_prime.trans {ε ε' a b c : ℚ} (h : congruent_at_prime ε a b) (h' : congruent_at_prime ε' b c) : congruent_at_prime (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', ?_⟩
  have := abs_add_le (a - b - z) (b - c - z')
  push_cast
  rw [show a - c - ((z : ℚ) + z') = (a - b - z) + (b - c - z') by ring]
  linarith
lemma congruent_at_prime.mono {ε ε' a b : ℚ} (h : congruent_at_prime ε a b) (h' : ε ≤ ε') : congruent_at_prime ε' a b := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, hz.trans h'⟩
lemma congruent_at_prime.leading_term_add_of_vanish {ε a b : ℚ} (h : congruent_at_prime ε a b) (c : ℚ) : congruent_at_prime ε (a + c) (b + c) := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, by rwa [show a + c - (b + c) - (z : ℚ) = a - b - z by ring]⟩

theorem trunc {c s : ℕ} (h : LieSupportProjector 0 (i + 1) w) (hn : isi_100 D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    congruent_at_prime (1 / 2 ^ s) (local_derivation_defect_le H i w) (local_derivation_defect_le H (i + 1) w) := by
  have e1 := filtered_weight_split (P := determinant_equation_bound H i) (w := w) (fun e => norm_sum_le_homogeneous_card e ≤ 0)
  have e2 := filtered_weight_split (P := fun e => determinant_equation_bound H i e ∧ ¬ norm_sum_le_homogeneous_card e ≤ 0) (w := w) (fun e => norm_sum_le_homogeneous_card e ≤ H i)
  have spe_100 : differential_equation_weight (fun e => (determinant_equation_bound H i e ∧ ¬ norm_sum_le_homogeneous_card e ≤ 0) ∧ norm_sum_le_homogeneous_card e ≤ H i) w = local_derivation_defect_le H (i + 1) w := by
    unfold local_derivation_defect_le
    refine filtered_weight_congr fun e he => ?_
    rw [exists_positive_bounded_equation h he, not_le]
    tauto
  obtain ⟨z, hz⟩ := rational_weight_of_support_bound (P := fun e => determinant_equation_bound H i e ∧ norm_sum_le_homogeneous_card e ≤ 0) (w := w) (k := 0) fun e _ he => he.2
  rw [neg_zero, zpow_zero, one_mul] at hz
  have hr := abs_filtered_weight_le_div_pow (D := D) (P := fun e => (determinant_equation_bound H i e ∧ ¬ norm_sum_le_homogeneous_card e ≤ 0) ∧ ¬ norm_sum_le_homogeneous_card e ≤ H i) (w := w)
    (k := c + s) fun e _ he => by have := he.2; push_cast; omega
  refine ⟨z, ?_⟩
  have key : local_derivation_defect_le H i w - local_derivation_defect_le H (i + 1) w - z =
      differential_equation_weight (fun e => (determinant_equation_bound H i e ∧ ¬ norm_sum_le_homogeneous_card e ≤ 0) ∧ ¬ norm_sum_le_homogeneous_card e ≤ H i) w := by
    rw [show local_derivation_defect_le H i w = differential_equation_weight (determinant_equation_bound H i) w from rfl, e1, e2, spe_100, hz]; ring
  rw [key]
  have h3 : (|differential_equation_weight (fun e => (determinant_equation_bound H i e ∧ ¬ norm_sum_le_homogeneous_card e ≤ 0) ∧ ¬ norm_sum_le_homogeneous_card e ≤ H i) w| : ℝ) ≤ ((1 / 2 ^ s : ℚ) : ℝ) := by
    refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    calc isi_100 D w ≤ 2 ^ c := hn
      _ = 1 / 2 ^ s * 2 ^ (c + s) := by rw [pow_add]; field_simp
  exact_mod_cast h3

lemma height_data_comparison.exists_root_reflection_matrix (w : DifferentialHeightData) : height_data_comparison i w w := fun _ _ _ => rfl
lemma height_data_comparison.mul {a' b' : DifferentialHeightData} (h : height_data_comparison i a' a) (h' : height_data_comparison i b' b) : height_data_comparison i (a' * b') (a * b) := by
  intro P hP L
  calc differential_equation_weight P (L * (a' * b')) = differential_equation_weight P ((L * b') * a') := by congr 1; ring
    _ = differential_equation_weight P ((L * b') * a) := h P hP _
    _ = differential_equation_weight P ((L * a) * b') := by congr 1; ring
    _ = differential_equation_weight P ((L * a) * b) := h' P hP _
    _ = differential_equation_weight P (L * (a * b)) := by congr 1; ring
lemma height_data_comparison.pol_100 {s : Finset ι} {f f' : ι → DifferentialHeightData} (h : ∀ k ∈ s, height_data_comparison i (f' k) (f k)) :
    height_data_comparison i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := by
  intro P hP L
  rw [mul_sum, mul_sum, differential_weight_sum, differential_weight_sum]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma height_data_comparison.witt_filtration_finset_prod {s : Finset ι} {f f' : ι → DifferentialHeightData} (h : ∀ k ∈ s, height_data_comparison i (f' k) (f k)) :
    height_data_comparison i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact height_data_comparison.exists_root_reflection_matrix 1
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self k s)).mul (ih fun k' hk' => h k' (mem_insert_of_mem hk'))
lemma height_data_comparison.local_derivation_defect_le {a' : DifferentialHeightData} (h : height_data_comparison i a' a) (L : DifferentialHeightData) : local_derivation_defect_le H i (L * a') = local_derivation_defect_le H i (L * a) := by
  exact h (determinant_equation_bound H i) (fun e k => determinant_bound_add_single le_rfl e k) L
private lemma exists_signed_binary_expansion : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  intro c
  induction c with
  | zero => intro n hn; exact ⟨Fin.elim0, by simp at hn; simp [hn]⟩
  | succ c ih =>
    intro n hn
    obtain ⟨b, hb⟩ := ih (n := n / 2) (by rw [pow_succ] at hn; omega)
    refine ⟨Fin.cons (α := fun _ => SignType) (if n % 2 = 1 then 1 else 0) b, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
    have : ∑ k : Fin c, (b k : ℤ) * (2 ^ k.1 * 2) = 2 * ∑ k : Fin c, (b k : ℤ) * 2 ^ k.1 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, ← hb]
    split_ifs with h2 <;> simp only [SignType.coe_one, SignType.coe_zero] <;> omega
lemma exists_indep_uniform_split {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  obtain ⟨b, hb⟩ := exists_signed_binary_expansion (c := c + 1) (n := z.natAbs) (by
    have h1 : (z.natAbs : ℤ) ≤ 2 ^ c := by rw [Int.natCast_natAbs]; exact h
    have h2 : z.natAbs ≤ 2 ^ c := by exact_mod_cast h1
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self c)))
  rcases le_or_gt 0 z with hz | hz
  · exact ⟨b, by rw [← hb, Int.natCast_natAbs, abs_of_nonneg hz]⟩
  · refine ⟨fun k => -b k, ?_⟩
    simp only [SignType.coe_neg, neg_mul, sum_neg_distrib, ← hb]
    rw [Int.natCast_natAbs, abs_of_neg hz, neg_neg]
def weighted_determinant_equations {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : determinant_product_equations := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section weighted_determinant_equations
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma weighted_determinant_apply (wed_100 : v.Injective) (n : R → ℕ) (r : R) : weighted_determinant_equations v d n (v r) = (n r : ℤ) - d := by
  simp [weighted_determinant_equations, Finsupp.single_apply, wed_100.eq_iff]
private lemma encoded_exponent_eq_zero_off_range (n : R → ℕ) (hj : j ∉ Set.range v) : weighted_determinant_equations v d n j = 0 := by
  simp only [Set.mem_range, not_exists] at hj
  simp [weighted_determinant_equations, hj]
private lemma encoded_exponent_injective (wed_100 : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => weighted_determinant_equations v d fun r => n r := by
  intro n n' hnn
  funext r
  have := congrArg (fun e : determinant_product_equations => e (v r)) hnn
  simp only [weighted_determinant_apply wed_100] at this
  exact Fin.ext (by omega)
private lemma exists_bounded_exponent_encoding (wed_100 : v.Injective) {e : determinant_product_equations} (hl : sum_nat_abs_coeff_le e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (weighted_determinant_equations v d fun r => n r) = e := by
  refine ⟨fun r => ⟨(e (v r) + d).toNat, ?_⟩, ?_⟩
  · have := abs_coeff_le_sum_abs_coeff e (v r); omega
  · ext j
    by_cases hj : j ∈ Set.range v
    · obtain ⟨r, rfl⟩ := hj
      rw [weighted_determinant_apply wed_100]
      have := abs_coeff_le_sum_abs_coeff e (v r)
      dsimp only
      omega
    · rw [encoded_exponent_eq_zero_off_range _ hj]
      by_contra eva_108
      exact hj (he j (Finsupp.mem_support_iff.2 (Ne.symm eva_108)))
end weighted_determinant_equations

private lemma dyadic_monomial_comparison (s : SignType) (k : ℕ) : height_data_comparison i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : DifferentialHeightData) := by
  intro P hP L
  rw [weight_mul_of_support hP (mono_mem_lie_window _ le_rfl (Nat.lt_succ_self i)), weight_mul_of_support hP (LieSupportProjector.power_series_condition_map _), eval_mem_complexity_filtration_1,
    evaluation_int_cast]
  push_cast [neg_neg, zpow_natCast]
  ring

theorem inp_100 {R : Type} [Fintype R] {v : R → ℕ} (wed_100 : v.Injective) {c : ℕ} (hD : 0 < D) (h : isi_100 D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      height_data_comparison i (∑ n, ∑ k, tripotent_period_estimate (weighted_determinant_equations v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  have hb : ∀ n : R → Fin (2 * (D * c) + 1), ∃ b : Fin (c + 1) → SignType,
      w.coeff (weighted_determinant_equations v (D * c) fun r => n r) = ∑ k, (b k : ℤ) * 2 ^ k.1 := fun n => exists_indep_uniform_split (exp_bound_of_scale_separation h _)
  choose b hb using hb
  refine ⟨b, ?_⟩
  have hsub : w.coeff.support ⊆
      Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (weighted_determinant_equations v (D * c) fun r => n r)) := by
    intro e he
    obtain ⟨n, hn⟩ := exists_bounded_exponent_encoding wed_100 (d := D * c) (exponential_scale_bound hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have h1 : ∀ n : R → Fin (2 * (D * c) + 1), ∑ k, tripotent_period_estimate (weighted_determinant_equations v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : DifferentialHeightData)
      = AddMonoidAlgebra.single (weighted_determinant_equations v (D * c) fun r => n r) (w.coeff (weighted_determinant_equations v (D * c) fun r => n r)) := by
    intro n
    rw [← mul_sum, ← Int.cast_sum, ← hb n, int_cast_eq_single_zero, tripotent_period_estimate, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hw' : w = ∑ n : R → Fin (2 * (D * c) + 1), ∑ k, tripotent_period_estimate (weighted_determinant_equations v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : DifferentialHeightData) := by
    simp only [h1]
    calc w = w.coeff.sum AddMonoidAlgebra.single := (AddMonoidAlgebra.sum_coeff_single w).symm
      _ = ∑ e ∈ Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (weighted_determinant_equations v (D * c) fun r => n r)),
            AddMonoidAlgebra.single e (w.coeff e) :=
          Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)
      _ = _ := sum_image fun n _ n' _ hnn => encoded_exponent_injective wed_100 hnn
  conv_rhs => rw [hw']
  exact height_data_comparison.pol_100 fun n _ => height_data_comparison.pol_100 fun k _ => (height_data_comparison.exists_root_reflection_matrix _).mul (dyadic_monomial_comparison _ _)

end
end Ari_102.PolynomialEliminationData
