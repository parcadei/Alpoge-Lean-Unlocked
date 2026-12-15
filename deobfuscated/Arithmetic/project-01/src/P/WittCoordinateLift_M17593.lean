import P.ExistsResidueSpecialization_M28273
import P.ContDiffAtComplexLinearApply_M39456

namespace E291425
open MvPolynomial IntermediateField
noncomputable section
variable {k : Type} [Field k]

section
variable {Φ : Type} [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι]
def Place_1.norm (v : Place_1 k Φ) (y : ι → Φ) : ι → Φ := v.eventually_norm_sub_fderiv_le_second_variable ^ (-v.valuation_pair_one_supported y) • y
def Place_1.padic_matrix_polynomial_condition (v : Place_1 k Φ) (y : ι → Φ) (A : MvPolynomial ι k) (n : ℤ) : Prop := v.domain_vector_condition (aeval (v.norm y) A) n
def Place_1.valuation_tuple_compatibility (v : Place_1 k Φ) (y : ι → Φ) (x : ι → k) : Prop :=
  x ≠ 0 ∧ ∃ c : Φ, ∀ i, v.domain_vector_condition (c * y i - algebraMap k Φ (x i)) 1

variable {v : Place_1 k Φ} {y : ι → Φ} {A B : MvPolynomial ι k} {m n : ℤ}
theorem Place_1.domain_mul_iff {c u : Φ} (hc : c ≠ 0) : v.domain_vector_condition (c * u) n ↔ v.domain_vector_condition u (n - v.valuation_pow_degree_le_of_total_degree_le c) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.domain_condition_iff_valuation_le (mul_ne_zero hc hu), v.domain_condition_iff_valuation_le hu, v.valuation_exponent_mul hc hu]; omega
theorem Place_1.valuation_eq_of_exact_order {i : ι} (h : ∀ j, v.domain_vector_condition (y j) n) (hi : ¬ v.domain_vector_condition (y i) (n + 1)) : v.valuation_pair_one_supported y = n := by
  obtain ⟨j, h1, h2⟩ := v.exists_coordinate_attaining_valuation_1 (y := y) fun e => hi (by simp [e])
  have := (v.domain_condition_iff_valuation_le h1).1 (h j)
  have : ¬ n + 1 ≤ v.valuation_pair_one_supported y := fun e => hi ((v.domain_vector_at_coordinate y i).mono e)
  omega
theorem Place_1.normalized_coordinate_integral (v : Place_1 k Φ) (y : ι → Φ) (i : ι) : v.domain_vector_condition (v.norm y i) 0 :=
  (Place_1.domain_mul_iff (zpow_ne_zero _ v.valuation_gap_ne_zero)).2 (by simpa using v.domain_vector_at_coordinate y i)
omit [Fintype ι] in
theorem Place_1.aeval_sub_eval_valuation_bound {x : ι → k} (h : ∀ i, v.domain_vector_condition (y i - algebraMap k Φ (x i)) 1) (A : MvPolynomial ι k) :
    v.domain_vector_condition (aeval y A - algebraMap k Φ (eval x A)) 1 := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [add_sub_add_comm] using hp.add hq
  | mul_X p i hp =>
    have h0 : v.domain_vector_condition (y i) 0 := by simpa using ((h i).mono zero_le_one).add (v.constant_regular_at_place (x i))
    have h1 := ((hp.mul h0).mono (m := 1) (by norm_num)).add ((h i).smul (eval x p))
    convert h1 using 1
    simp only [map_mul, aeval_X, eval_X, Algebra.smul_def]
    ring
omit [Fintype ι] in
theorem exists_smul_of_linear_vanishing {x x' : ι → k} (hx : x ≠ 0)
    (h : ∀ A : MvPolynomial ι k, A.IsHomogeneous 1 → eval x A = 0 → eval x' A = 0) : ∃ c : k, x' = c • x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨x' i / x i, funext fun j => ?_⟩
  have h1 := h (C (x i) * X j - C (x j) * X i) ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))
    (by simp [mul_comm])
  simp only [map_sub, map_mul, eval_C, eval_X] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination h1
omit [Fintype ι] in
theorem alg_hom_aeval {L : Type} [CommRing L] [Algebra k L] (φ : Φ →ₐ[k] L) (y : ι → Φ) (A : MvPolynomial ι k) :
    φ (aeval y A) = aeval (fun i => φ (y i)) A := comp_aeval_apply y φ A
omit [Fintype ι] in
theorem exists_homogeneous_extension_1 (G : MvPolynomial ι k) (b : ι) {D : ℕ} (hD : G.totalDegree ≤ D) : ∃ A : MvPolynomial ι k,
    A.IsHomogeneous D ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : ι → L), y b = 1 → aeval y A = aeval y G :=
  ⟨∑ n ∈ Finset.range (G.totalDegree + 1), X b ^ (D - n) * homogeneousComponent n G,
    IsHomogeneous.sum _ _ _ fun n hn => by
      have := (isHomogeneous_X_pow (R := k) b (D - n)).mul (homogeneousComponent_isHomogeneous n G)
      rwa [Nat.sub_add_cancel (by have := Finset.mem_range.1 hn; omega)] at this, fun L _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent G]
    simp [hy]⟩
omit [Fintype ι] in
theorem trdeg_quotient_succ_le_of_lt (y : ι → Φ) (A : MvPolynomial ι k) (h0 : A ≠ 0) (h : aeval y A = 0) :
    ∃ H, Prime H ∧ H ∣ A ∧ aeval y H = 0 := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ x hx => exact absurd h (hx.map _).ne_zero
  | h₃ a p ha hp ih =>
    rw [map_mul, mul_eq_zero] at h
    exact h.elim (fun h => ⟨p, hp, dvd_mul_right _ _, h⟩) fun h =>
      (ih ha h).imp fun _ h => ⟨h.1, h.2.1.mul_left _, h.2.2⟩
theorem Place_1.eq_zero_of_valuation_independence (v : Place_1 k Φ) (y : ι → Φ) (A : MvPolynomial ι k) : v.padic_matrix_polynomial_condition y A 0 := Place_1.domain_vector_condition.aeval (v.normalized_coordinate_integral y) A
theorem Place_1.padic_matrix_polynomial_condition.mono (h : v.padic_matrix_polynomial_condition y A n) (hm : m ≤ n) : v.padic_matrix_polynomial_condition y A m := Place_1.domain_vector_condition.mono h hm
theorem Place_1.padic_matrix_polynomial_condition.mul (hA : v.padic_matrix_polynomial_condition y A m) (hB : v.padic_matrix_polynomial_condition y B n) : v.padic_matrix_polynomial_condition y (A * B) (m + n) := by
  simpa only [Place_1.padic_matrix_polynomial_condition, map_mul] using Place_1.domain_vector_condition.mul hA hB
theorem Place_1.padic_matrix_polynomial_condition.integral_condition_of_dvd (hA : v.padic_matrix_polynomial_condition y A n) (h : A ∣ B) : v.padic_matrix_polynomial_condition y B n := by
  obtain ⟨D, rfl⟩ := h
  simpa using hA.mul (v.eq_zero_of_valuation_independence y D)
theorem Place_1.padic_matrix_polynomial_condition.cancel_nonzero_differentiable_factor (h : v.padic_matrix_polynomial_condition y (A * B) (m + n)) (hA : ¬ v.padic_matrix_polynomial_condition y A (m + 1)) : v.padic_matrix_polynomial_condition y B n := by
  rw [Place_1.padic_matrix_polynomial_condition, map_mul] at h
  exact h.cancel_nonzero_differentiable_factor hA
theorem Place_1.padic_matrix_polynomial_condition.integral_outside_of_pow {r : ℕ} (h : v.padic_matrix_polynomial_condition y (A ^ r) 1) : v.padic_matrix_polynomial_condition y A 1 := by
  by_contra h0
  induction r with
  | zero => simp [Place_1.padic_matrix_polynomial_condition, Place_1.order_condition_iff_div_uniformizer] at h
  | succ r ih => exact ih (Place_1.padic_matrix_polynomial_condition.cancel_nonzero_differentiable_factor (m := 0) (by rwa [← pow_succ', zero_add]) (by rwa [zero_add]))
theorem Place_1.pullback_place_iff {r : ℕ} (hA : A.IsHomogeneous r) : v.padic_matrix_polynomial_condition y A n ↔ v.domain_vector_condition (aeval y A) (r * v.valuation_pair_one_supported y + n) := by
  rw [Place_1.padic_matrix_polynomial_condition, Place_1.norm, aeval_smul_of_homogeneous_3 hA, Place_1.domain_mul_iff (pow_ne_zero _ (zpow_ne_zero _ v.valuation_gap_ne_zero)),
    show n - _ = r * v.valuation_pair_one_supported y + n by simp; ring]
theorem Place_1.valuation_tuple_compatibility.pullback_place_iff {x : ι → k} (h : v.valuation_tuple_compatibility y x) {r : ℕ} (hA : A.IsHomogeneous r) :
    v.padic_matrix_polynomial_condition y A 1 ↔ eval x A = 0 := by
  obtain ⟨hx, c, hc⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : ∀ j, v.domain_vector_condition ((c • y) j) 0 := fun j => by simpa using ((hc j).mono zero_le_one).add (v.constant_regular_at_place (x j))
  have h2 : ¬ v.domain_vector_condition ((c • y) i) (0 + 1) := fun h =>
    hi (v.constant_domain_iff_zero.1 (by simpa using Place_1.domain_vector_condition.fg_adjoin_and_is_transcendence_basis (n := 1) h (hc i)))
  have h3 : c ≠ 0 := by rintro rfl; simp at h2
  have h4 : y ≠ 0 := by rintro rfl; simp at h2
  have h5 := (v.valuation_pair_smul h4 h3).symm.trans (Place_1.valuation_eq_of_exact_order h1 h2)
  have abv_100 := Place_1.aeval_sub_eval_valuation_bound (y := c • y) hc A
  rw [Place_1.pullback_place_iff hA, show r * v.valuation_pair_one_supported y + 1 = 1 - v.valuation_pow_degree_le_of_total_degree_le (c ^ r) by rw [Place_1.valuation_exponent_pow]; linear_combination r * h5,
    ← Place_1.domain_mul_iff (pow_ne_zero _ h3), ← aeval_smul_of_homogeneous_3 hA, ← v.constant_domain_iff_zero]
  exact ⟨fun h => by simpa using h.fg_adjoin_and_is_transcendence_basis abv_100, fun h => by simpa using abv_100.add h⟩
theorem Place_1.valuation_tuple_compatibility.plane_interpolation_bound {x x' : ι → k} (h : v.valuation_tuple_compatibility y x) (h' : v.valuation_tuple_compatibility y x') : ∃ c : k, x' = c • x := exists_smul_of_linear_vanishing h.1 fun _ hA h0 => (h'.pullback_place_iff hA).1 ((h.pullback_place_iff hA).2 h0)
variable [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ]
theorem Place_1.exists_center_of_proper_1 (v : Place_1 k Φ) (hy : y ≠ 0) : ∃ x, v.valuation_tuple_compatibility y x := by
  choose x hx using fun i => v.valuation_specialization_of_injective (v.normalized_coordinate_integral y i)
  refine ⟨x, ?_, _, hx⟩
  rintro rfl
  obtain ⟨i, h1, h2⟩ := v.exists_coordinate_attaining_valuation_1 hy
  have h3 := hx i
  rw [Pi.zero_apply, map_zero, sub_zero, Place_1.norm, Pi.smul_apply, smul_eq_mul,
    Place_1.domain_mul_iff (zpow_ne_zero _ v.valuation_gap_ne_zero), v.domain_condition_iff_valuation_le h1, h2] at h3
  simp at h3
theorem negative_valuation_support_finite (y : ι → Φ) : (Function.support fun v : Place_1 k Φ => -v.valuation_pair_one_supported y).Finite :=
  (finite_support_valuation_pairing y).subset fun _ wed_100 => neg_ne_zero.1 wed_100
theorem sum_orders_le_degree_mul_height {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (Place_1 k Φ)) (n : Place_1 k Φ → ℤ)
    (hS : ∀ v ∈ S, v.padic_matrix_polynomial_condition y A (n v)) : ∑ v ∈ S, n v ≤ r * ht k y := by
  classical
  have h1 : ∀ (v : Place_1 k Φ) (m : ℤ), v.padic_matrix_polynomial_condition y A m → m ≤ v.valuation_pow_degree_le_of_total_degree_le (aeval y A) + r * -v.valuation_pair_one_supported y := fun v m h => by
    linarith [(v.domain_condition_iff_valuation_le h0).1 ((Place_1.pullback_place_iff hA).1 h)]
  have e1 := sum_place_orders_eq_zero (k := k) (aeval y A)
  set T := S ∪ ((finite_support_place_exponents (k := k) (aeval y A)).toFinset ∪ (negative_valuation_support_finite (k := k) y).toFinset) with hT
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v wed_100 => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 wed_100)))] at e1
  rw [ht, finsum_eq_sum_of_support_subset (s := T) _ fun v wed_100 => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 wed_100))), Finset.mul_sum]
  refine ((Finset.sum_le_sum fun v wed_100 => h1 v _ (hS v wed_100)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := T) Finset.subset_union_left fun v _ _ => h1 v 0 (v.eq_zero_of_valuation_independence y A))).trans_eq ?_
  rw [Finset.sum_add_distrib, e1, zero_add]
theorem valuation_pair_map {N : ℕ} (f : DifferentialLieComparison k N) {y : Fin (N + 1) → Φ} (hy : y ≠ 0) (v : Place_1 k Φ) :
    v.valuation_pair_one_supported (f.cont_diff_at_complex_linear_apply y) = f.d * v.valuation_pair_one_supported y := by
  obtain ⟨x, hx⟩ := v.exists_center_of_proper_1 hy
  obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (f.common_zero_eq_zero x h)
  exact Place_1.valuation_eq_of_exact_order (i := i) (fun j => ((Place_1.pullback_place_iff (f.hom j)).1 (v.eq_zero_of_valuation_independence y _)).mono (add_zero _).ge)
    fun h => hi ((hx.pullback_place_iff (f.hom i)).1 ((Place_1.pullback_place_iff (f.hom i)).2 h))
theorem residue_specialization_valuation_formula {L : Type} [Field L] [Algebra k L] [IsCurveFunctionField k L] (φ : Φ →ₐ[k] L) (w : Place_1 k L) (hy : y ≠ 0) :
    w.valuation_pair_one_supported (fun i => φ (y i)) = exists_common_coordinate_indexing φ w * (exists_residue_specialization φ w).valuation_pair_one_supported y := by
  obtain ⟨i, h1, h2⟩ := (exists_residue_specialization φ w).exists_coordinate_attaining_valuation_1 hy
  refine Place_1.valuation_eq_of_exact_order (i := i) (fun j => (residue_specialization_condition_iff φ w _ _).2 (Place_1.domain_vector_at_coordinate _ y j)) fun h => ?_
  rw [w.domain_condition_iff_valuation_le ((map_ne_zero φ).2 h1), subgroup_invariant_map_injective, h2] at h
  omega
theorem card_places_le_degree_mul_height {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (Place_1 k Φ))
    (hS : ∀ v ∈ S, v.padic_matrix_polynomial_condition y A 1) : (S.card : ℤ) ≤ r * ht k y := by
  simpa using sum_orders_le_degree_mul_height hA h0 S (fun _ => 1) hS
theorem finite_places_of_nonzero_eval_1 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) : {v : Place_1 k Φ | v.padic_matrix_polynomial_condition y A 1}.Finite := by
  by_contra h
  obtain ⟨S, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h ((r * ht k y).toNat + 1)
  have := card_places_le_degree_mul_height hA h0 S fun v wed_100 => h1 wed_100
  omega
end

structure WittCoordinateLift (k : Type) [Field k] (N : ℕ) : Type 1 where
  Φ : Type
  [field : Field Φ]
  [algebra : Algebra k Φ]
  [has_100 : IsCurveFunctionField k Φ]
  y : Fin (N + 1) → Φ
  b : Fin (N + 1)
  one : y b = 1
  gen : adjoin k (Set.range y) = ⊤

attribute [instance] WittCoordinateLift.field WittCoordinateLift.algebra WittCoordinateLift.has_100

theorem WittCoordinateLift.witt_lift_y_ne_zero {N : ℕ} (P : WittCoordinateLift k N) : P.y ≠ 0 := fun h => one_ne_zero (P.one.symm.trans (congrFun h _))
structure Over {N : ℕ} (f : DifferentialLieComparison k N) (P' P : WittCoordinateLift k N) where
  φ : P.Φ →ₐ[k] P'.Φ
  c : P'.Φ
  eq : ∀ i, φ (P.y i) = c * f.cont_diff_at_complex_linear_apply P'.y i

variable [IsAlgClosed k] [CharZero k]

namespace Over
variable {N : ℕ} {f g : DifferentialLieComparison k N} {P'' P' P : WittCoordinateLift k N}
def comp (o' : Over f P'' P') (o : Over g P' P) : Over (f.differential_lie_comparison g) P'' P where
  φ := o'.φ.comp o.φ
  c := o'.φ o.c * o'.c ^ g.d
  eq := fun i => by
    have h : (fun j => o'.φ (P'.y j)) = o'.c • f.cont_diff_at_complex_linear_apply P''.y := funext o'.eq
    rw [AlgHom.comp_apply, o.eq, map_mul, DifferentialLieComparison.cont_diff_at_complex_linear_apply, alg_hom_aeval, h, aeval_smul_of_homogeneous_3 (g.hom i), DifferentialLieComparison.composition_apply, mul_assoc]
    rfl
variable (o : Over f P' P)
omit [IsAlgClosed k] [CharZero k] in
theorem map_coordinates_eq_smul : (fun i => o.φ (P.y i)) = o.c • f.cont_diff_at_complex_linear_apply P'.y := funext o.eq
omit [IsAlgClosed k] [CharZero k] in
theorem scale_ne_zero : o.c ≠ 0 := fun h => by simpa [P.one, h] using o.eq P.b
theorem valuation_bound_of_homogeneous_eval {A : GeneratedDegreeBound k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : Place_1 k P'.Φ) (n : ℤ) :
    w.padic_matrix_polynomial_condition P'.y (f.pull A) n ↔ w.domain_vector_condition (o.φ (aeval ((exists_residue_specialization o.φ w).norm P.y) A)) n := by
  have h1 := residue_specialization_valuation_formula o.φ w P.witt_lift_y_ne_zero
  rw [o.map_coordinates_eq_smul, w.valuation_pair_smul (f.linear_apply_ne_zero P'.witt_lift_y_ne_zero) o.scale_ne_zero, valuation_pair_map f P'.witt_lift_y_ne_zero] at h1
  rw [Place_1.pullback_place_iff (f.is_homogeneous_pull hA), f.aeval_pull, Place_1.norm, aeval_smul_of_homogeneous_3 hA, map_mul,
    Place_1.domain_mul_iff ((map_ne_zero _).2 (pow_ne_zero _ (zpow_ne_zero _ (Place_1.valuation_gap_ne_zero _)))), alg_hom_aeval, o.map_coordinates_eq_smul,
    aeval_smul_of_homogeneous_3 hA, Place_1.domain_mul_iff (pow_ne_zero _ o.scale_ne_zero), subgroup_invariant_map_injective]
  refine iff_of_eq (congrArg _ ?_)
  simp only [Place_1.valuation_exponent_pow, Place_1.valuation_exponent_zpow_1, Place_1.uniformizer_order, Nat.cast_mul]
  linear_combination r * h1
theorem height_eq_of_complex_coordinates_eq : exi_111 o.φ * ht k P.y = f.d * ht k P'.y := by
  rw [← height_map_2, o.map_coordinates_eq_smul, height_smul_of_ne_zero _ o.scale_ne_zero, ht, ht]
  simp only [valuation_pair_map f P'.witt_lift_y_ne_zero, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (f.d : ℤ)).map_finsum (negative_valuation_support_finite P'.y)).symm
include o in
theorem laurent_aeval_eq_zero_iff {A : GeneratedDegreeBound k N} {r : ℕ} (hA : A.IsHomogeneous r) :
    aeval P'.y (f.pull A) = 0 ↔ aeval P.y A = 0 := by
  rw [← map_eq_zero o.φ, alg_hom_aeval, o.map_coordinates_eq_smul, aeval_smul_of_homogeneous_3 hA, f.aeval_pull,
    mul_eq_zero_iff_left (pow_ne_zero _ o.scale_ne_zero)]
theorem pullback_place_iff {A : GeneratedDegreeBound k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : Place_1 k P'.Φ) (n : ℤ) :
    w.padic_matrix_polynomial_condition P'.y (f.pull A) (exists_common_coordinate_indexing o.φ w * n) ↔ (exists_residue_specialization o.φ w).padic_matrix_polynomial_condition P.y A n := (o.valuation_bound_of_homogeneous_eval hA w _).trans (residue_specialization_condition_iff _ _ _ _)
theorem padic_specialization_of_degree_bound {A : GeneratedDegreeBound k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : Place_1 k P'.Φ) :
    w.padic_matrix_polynomial_condition P'.y (f.pull A) 1 ↔ (exists_residue_specialization o.φ w).padic_matrix_polynomial_condition P.y A 1 := (o.valuation_bound_of_homogeneous_eval hA w _).trans (domain_vector_specialization _ _ _)
theorem exists_balanced_affine_rescaling {w : Place_1 k P'.Φ} {x : Fin (N + 1) → k} (h : w.valuation_tuple_compatibility P'.y x) :
    (exists_residue_specialization o.φ w).valuation_tuple_compatibility P.y (f.cont_diff_at_complex_linear_apply x) := by
  obtain ⟨z, hz⟩ := (exists_residue_specialization o.φ w).exists_center_of_proper_1 P.witt_lift_y_ne_zero
  obtain ⟨c, hc⟩ := exists_smul_of_linear_vanishing (x' := f.cont_diff_at_complex_linear_apply x) hz.1 fun A hA h0 => (f.aeval_pull x A).symm.trans
    ((h.pullback_place_iff (f.is_homogeneous_pull hA)).1 ((o.padic_specialization_of_degree_bound hA w).2 ((hz.pullback_place_iff hA).2 h0)))
  obtain ⟨-, a, ha⟩ := hz
  refine ⟨f.linear_apply_ne_zero h.1, c • a, fun i => ?_⟩
  simpa [hc, Algebra.smul_def, mul_sub, mul_assoc] using (ha i).smul c
end Over

namespace WittCoordinateLift
theorem exists_transcendental_coordinate {N : ℕ} (P : WittCoordinateLift k N) : ∃ i, Transcendental k (P.y i) := by
  by_contra h
  obtain ⟨t, ht, -⟩ := IsCurveFunctionField.out (k := k) (Φ := P.Φ)
  have h1 : adjoin k (Set.range P.y) ≤ ⊥ := adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => by
    by_contra h2
    exact h ⟨i, E291425.transcendental_alg_equiv_iff.2 fun c hc => h2 (IntermediateField.mem_bot.2 ⟨c, hc.symm⟩)⟩)
  rw [P.gen] at h1
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h1 (IntermediateField.mem_top (x := t)))
  exact E291425.transcendental_alg_equiv_iff.1 ht c hc.symm
variable (P : WittCoordinateLift k 2)
theorem exists_relation_not_dvd_by_chart {β : GeneratedDegreeBound k 2} {e : ℕ} (he : ht k P.y = e) (hβ : CommonFormallyEtaleHypersurfaceChart β) (h : e < β.totalDegree) :
    ∃ (A : GeneratedDegreeBound k 2) (r : ℕ), A.IsHomogeneous r ∧ aeval P.y A = 0 ∧ ¬ β ∣ A := by
  obtain ⟨v⟩ : Nonempty (Place_1 k P.Φ) := by
    obtain ⟨i, hi⟩ := P.exists_transcendental_coordinate
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := sum_positive_orders_eq_degree (k := k) (P.y i)
    rw [finsum_of_isEmpty] at h1
    exact (flag_rank_pos hi).ne (by exact_mod_cast h1)
  obtain ⟨A, a1, a2⟩ := exists_homogeneous_family_independent_mod_factor hβ (β.totalDegree * e + 2)
  obtain ⟨c, c0, hc⟩ := exists_nonzero_combination_high_order (fun i => aeval (v.norm P.y) (A i)) {v}
    ((β.totalDegree * e + 2 + β.totalDegree) * e + 1) (fun w hw i => by
      rw [Finset.mem_singleton.1 hw]; exact v.eq_zero_of_valuation_independence _ _) (by
      rw [Finset.card_singleton, Fintype.card_fin]
      have := Nat.mul_le_mul_right (β.totalDegree * e + 2) (show e + 1 ≤ _ from h)
      linarith)
  have hA := IsHomogeneous.sum Finset.univ (fun i => c i • A i) _ fun i _ =>
    (homogeneousSubmodule _ k _).smul_mem (c i) (a1 i)
  refine ⟨_, _, hA, by_contra fun h0 => ?_, fun h => c0 (a2 c h)⟩
  have h1 := sum_orders_le_degree_mul_height hA h0 {v} (fun _ => ((β.totalDegree * e + 2 + β.totalDegree) * e + 1 : ℕ)) fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    simpa only [Place_1.padic_matrix_polynomial_condition, map_sum, map_smul] using hc v (Finset.mem_singleton_self v)
  rw [Finset.sum_singleton, he] at h1
  push_cast at h1
  linarith
theorem dyadic_tail_sum_le_sq {H : GeneratedDegreeBound k 2} (hH : CommonFormallyEtaleHypersurfaceChart H) (h0 : aeval P.y H = 0) : ht k P.y ≤ H.totalDegree := by
  classical
  obtain ⟨c, -, hc⟩ := linear_combination_attains_height (k := k) P.y P.one
  have hT : (∑ i, C (c i) * X i : GeneratedDegreeBound k 2).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have eT : aeval P.y (∑ i, C (c i) * X i : GeneratedDegreeBound k 2) = ∑ i, c i • P.y i := by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : GeneratedDegreeBound k 2) = T at hT eT
  generalize ∑ i, c i • P.y i = t at hc eT
  rw [← hc, Nat.cast_le]
  by_contra hlt
  have ht : Transcendental k t := E291425.transcendental_alg_equiv_iff.2 fun a ha => by
    have h1 := sum_positive_orders_eq_degree (k := k) t
    conv_lhs at h1 => simp [ha]
    omega
  obtain ⟨ω, -, hω⟩ := exists_integral_basis_over_adjoin ht
  have h1 : ∀ j, ∃ a b : GeneratedDegreeBound k 2, aeval P.y b ≠ 0 ∧ aeval P.y a = ω j * aeval P.y b := fun j => by
    obtain ⟨a, b, h⟩ := (mem_adjoin_range_iff k P.y (ω j)).1 (P.gen ▸ IntermediateField.mem_top)
    by_cases hb : aeval P.y b = 0
    · exact ⟨0, 1, by simp, by simp [h, hb]⟩
    · exact ⟨a, b, hb, by rw [h, div_mul_cancel₀ _ hb]⟩
  choose a b exi_122 hab using h1
  choose A a1 a2 using fun j => exists_homogeneous_extension_1 (a j * ∏ l ∈ Finset.univ.erase j, b l) P.b
    (Finset.le_sup (f := fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) (Finset.mem_univ j))
  generalize Finset.univ.sup (fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) = D at a1
  have eA : ∀ j, aeval P.y (A j) = ω j * ∏ l, aeval P.y (b l) := fun j => by
    rw [a2 j _ _ P.one, map_mul, hab, map_prod, mul_assoc,
      Finset.mul_prod_erase _ (fun l => aeval P.y (b l)) (Finset.mem_univ j)]
  obtain ⟨n, hn⟩ : ∃ n, n = H.totalDegree * (D + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨z, z0, U, hU⟩ := exists_dvd_linear_combination hH (n + D)
    (fun p : Fin n × Fin (finrank_adjoin_le_card_of_galois_labels k t) => T ^ (p.1 : ℕ) * X P.b ^ (n - p.1) * A p.2) (fun p => by
      have := ((hT.pow p.1).mul (isHomogeneous_X_pow P.b (n - p.1))).mul (a1 p.2)
      rwa [one_mul, Nat.add_sub_cancel' p.1.2.le] at this) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have := Nat.mul_le_mul_left n (show H.totalDegree + 1 ≤ finrank_adjoin_le_card_of_galois_labels k t by omega)
      linarith)
  have h2 := congrArg (aeval P.y) hU
  simp only [map_sum, map_smul, map_mul, map_pow, aeval_X, P.one, one_pow, mul_one, eT, eA, h0, zero_mul] at h2
  refine z0 (funext (Fintype.linearIndependent_iff.1 (hω.comp (Prod.map (Fin.val : Fin n → ℕ) id)
    (Fin.val_injective.prodMap Function.injective_id)) z (mul_right_cancel₀
      (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => exi_122 l) ?_)))
  rw [Finset.sum_mul, zero_mul, ← h2]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_assoc]
theorem exists_monic_bivariate_relation : ∃ H : GeneratedDegreeBound k 2, CommonFormallyEtaleHypersurfaceChart H ∧ Prime H ∧ (H.totalDegree : ℤ) = ht k P.y ∧
    ∀ (A : GeneratedDegreeBound k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (ht_nonneg_of_number_field (k := k) P.y)
  obtain ⟨evr_100, blm_100⟩ := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (isHomogeneous_X_pow (R := k) (0 : Fin 3) (e + 1))
    (pow_ne_zero _ (X_ne_zero _))
  obtain ⟨A, r, a1, a2, a3⟩ := P.exists_relation_not_dvd_by_chart he evr_100 (by omega)
  have a0 : A ≠ 0 := fun h => a3 (h ▸ dvd_zero _)
  obtain ⟨H, h1, h2, h3⟩ := trdeg_quotient_succ_le_of_lt P.y A a0 a2
  have hH := (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous a1 a0).1.integral_condition_of_dvd h2
  have key : ∀ (A : GeneratedDegreeBound k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := fun A r hA =>
    ⟨fun h => by_contra fun hn => by
      obtain ⟨j, hj⟩ := P.exists_transcendental_coordinate
      obtain ⟨ρ, U, V, g1, g2⟩ := elim hH (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous hA fun h => hn (h ▸ dvd_zero _)).1
        (h1.irreducible.isRelPrime_iff_not_dvd.2 hn) P.b j fun e => hj (by rw [← e, P.one]; exact isAlgebraic_one)
      exact hj ⟨ρ, g1, by rw [g2 _ P.y P.one, h3, h]; simp⟩, by rintro ⟨D, rfl⟩; simp [h3]⟩
  refine ⟨H, hH, h1, le_antisymm ?_ (P.dyadic_tail_sum_le_sq hH h3), key⟩
  by_contra hlt
  obtain ⟨A, r, a1, a2, a3⟩ := P.exists_relation_not_dvd_by_chart he hH (by omega)
  exact a3 ((key A r a1).1 a2)
def H : GeneratedDegreeBound k 2 := P.exists_monic_bivariate_relation.choose
def e : ℕ := P.H.totalDegree
theorem singular_etale_chart_holds : CommonFormallyEtaleHypersurfaceChart P.H := P.exists_monic_bivariate_relation.choose_spec.1
theorem prime_height : Prime P.H := P.exists_monic_bivariate_relation.choose_spec.2.1
theorem eval_fderiv_eq_sum : (P.e : ℤ) = ht k P.y := P.exists_monic_bivariate_relation.choose_spec.2.2.1
theorem laurent_aeval_eq_zero_iff {A : GeneratedDegreeBound k 2} {r : ℕ} (hA : A.IsHomogeneous r) : aeval P.y A = 0 ↔ P.H ∣ A :=
  P.exists_monic_bivariate_relation.choose_spec.2.2.2 A r hA
theorem ramification_index_pos : 0 < P.e := Nat.pos_of_ne_zero fun h => by
  have h1 := totalDegree_eq_zero_iff_eq_C.1 h
  have h2 := P.prime_height
  rw [h1] at h2
  exact h2.not_unit ((isUnit_iff_ne_zero.2 fun h0 => h2.ne_zero (by rw [h0, map_zero])).map C)
theorem rational_eval_of_projective_valuation {A : GeneratedDegreeBound k 2} (hA : CommonFormallyEtaleHypersurfaceChart A) (h : A.totalDegree < P.e) : aeval P.y A ≠ 0 := fun h0 =>
  h.not_ge (totalDegree_le_of_dvd_of_isDomain ((P.laurent_aeval_eq_zero_iff hA.2).1 h0) hA.1)
theorem coprime_curve_degree_criterion {x : Fin 3 → k} (hx : x ≠ 0) (h : eval x P.H = 0) : ∃ v : Place_1 k P.Φ, v.valuation_tuple_compatibility P.y x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  replace hi : x i ≠ 0 := hi
  have hz : ∀ (A : GeneratedDegreeBound k 2) (r : ℕ), A.IsHomogeneous r → aeval P.y A = 0 → aeval x A = 0 := fun A r hA h0 => by
    obtain ⟨D, rfl⟩ := (P.laurent_aeval_eq_zero_iff hA).1 h0
    rw [map_mul, show aeval x P.H = 0 from h, zero_mul]
  have hy : P.y i ≠ 0 := fun h0 => hi (by simpa using hz (X i) 1 (isHomogeneous_X k i) (by simpa using h0))
  obtain ⟨v, wed_100⟩ := exists_place_of_specialization ((P.y i)⁻¹ • P.y) ((x i)⁻¹ • x) (by
    by_contra hc
    have h1 : ∀ j, IsAlgebraic k ((P.y i)⁻¹ * P.y j) := fun j => by_contra fun h => hc ⟨j, h⟩
    obtain ⟨j, hj⟩ := P.exists_transcendental_coordinate
    have h2 := (h1 P.b).inv.mul (h1 j)
    rw [P.one, mul_one, inv_inv, mul_inv_cancel_left₀ hy] at h2
    exact hj h2) fun G hG => by
      obtain ⟨A, a1, a2⟩ := exists_homogeneous_extension_1 G i le_rfl
      rw [← a2 _ _ (inv_mul_cancel₀ hy), aeval_smul_of_homogeneous_3 a1, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hy))] at hG
      exact (a2 k ((x i)⁻¹ • x) (inv_mul_cancel₀ hi)).symm.trans (by rw [aeval_smul_of_homogeneous_3 a1, hz A _ a1 hG, mul_zero])
  refine ⟨v, hx, x i • (P.y i)⁻¹, fun j => ?_⟩
  have h1 := (wed_100 j).smul (x i)
  rwa [smul_sub, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← smul_mul_assoc,
    Algebra.smul_def (x i) (algebraMap _ _ _), ← map_mul, mul_inv_cancel_left₀ hi] at h1
end WittCoordinateLift

namespace Over
variable {f : DifferentialLieComparison k 2} {P' P : WittCoordinateLift k 2} (o : Over f P' P)
include o
theorem target_divisor_dvd_pullback : P'.H ∣ f.pull P.H := (P'.laurent_aeval_eq_zero_iff (f.is_homogeneous_pull P.singular_etale_chart_holds.2)).1
  ((o.laurent_aeval_eq_zero_iff P.singular_etale_chart_holds.2).2 ((P.laurent_aeval_eq_zero_iff P.singular_etale_chart_holds.2).2 dvd_rfl))
theorem linear_count_le_log_cube : P'.e ≤ f.d * P.e := (totalDegree_le_of_dvd_of_isDomain o.target_divisor_dvd_pullback (f.singular_etale_pull_degree P.singular_etale_chart_holds).1.1).trans_eq (f.singular_etale_pull_degree P.singular_etale_chart_holds).2
theorem rank_mul_le_3 : exi_111 o.φ * P.e = f.d * P'.e := by
  have h := o.height_eq_of_complex_coordinates_eq
  rw [← P.eval_fderiv_eq_sum, ← P'.eval_fderiv_eq_sum] at h
  exact_mod_cast h
theorem algebraic_of_affine_coordinates : exi_111 o.φ ≤ f.d ^ 2 := Nat.le_of_mul_le_mul_right
  (o.rank_mul_le_3.trans_le ((Nat.mul_le_mul_left _ o.linear_count_le_log_cube).trans_eq (by ring))) P.ramification_index_pos
end Over

end
end E291425
