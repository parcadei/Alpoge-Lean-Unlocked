module

public import P.ExtendedFamilyValue_M54139

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem FiniteVariableFamily.growth_filtration_weight_component (a : FiniteVariableFamily) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.restrict_ultrascale fun x => if ∑ v, g v (x v) = e then a.T x else 0).PolynomialGrowthFiltration a := by
  classical
  let A (v : a.V) (x x' : ∀ v, a.X v) : Polynomial ℚ := if x v = x' v then Polynomial.X ^ g v (x v) else 0
  have hA (x x') : ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl : x = x' := funext fun v => not_not.1 fun wed_100 => hx v (ite_eq_right wed_100)
    exact le_rfl

theorem modular_relation_support_bound (hs : 0 ≤ s) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l, ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : half_support_integral (matrix_relation_of_modular_compatibility s t u k).y ≤ s + 4 * R := by
  have h₀ (p q : double_block_equiv) : dist (p + q) q = ‖p‖ := by simp
  have h₁ := half_support_integral_le_add_pi_mul (matrix_relation_of_modular_compatibility s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := half_support_integral_mono (Sum.elim (fun _ : t.L => (!₂[0, s] : double_block_equiv)) fun _ : u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃ : dist (!₂[0, s] : double_block_equiv) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [half_support_integral_pair, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))

omit [Fintype A] in
theorem Moc_101.norm_minor_derivative_le {a : ι → Moc_101 A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(eval_sum_elim_eq_algebra_map_mul a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]

variable (b : κ → Moc_101 A) (a : ι → Moc_101 A)

theorem homogeneous_test_factorization (s : ℝ) (m : Matrix κ ι ℚ) (z) : (homogeneous_zero_of_linear_tests s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (homogeneous_zero_of_linear_tests s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ : z (.inl none) = β.1
  · by_cases hα : z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := Moc_101.configuration_zero_of_label_ne (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c : ℚ) : c * _ * (Moc_101.eval_sum_elim_eq_algebra_map_mul a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (Moc_101.configuration_zero_of_label_ne (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm

theorem homogeneous_test_restrict (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (homogeneous_zero_of_linear_tests s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (homogeneous_zero_of_linear_tests s b a fun _ _ => 1).T z = T z) :
    homogeneous_zero_of_linear_tests s b a m' = (homogeneous_zero_of_linear_tests s b a m).restrict_ultrascale T :=
  congrArg (homogeneous_zero_of_linear_tests s b a m).restrict_ultrascale (funext fun z => (homogeneous_test_factorization b a s m' z).trans (h z))

theorem combined_weight_eq_sub_log (s : ℝ) (m : Matrix κ ι ℚ) (z) : (homogeneous_zero_of_linear_tests s b a m).norm_sum_le_homogeneous_card z =
    (Moc_101.eval_sum_elim_eq_algebra_map_mul b).norm_sum_le_homogeneous_card (fun l => z (.inl l)) + (Moc_101.eval_sum_elim_eq_algebra_map_mul a).norm_sum_le_homogeneous_card (fun l => z (.inr l)) - s * Real.log (Fintype.card A) :=
  (FiniteVariableFamily.up_apply ..).trans ((congrArg (· + _) (sum_transfer_norm_eq_add ..)).trans (sub_eq_add_neg ..).symm)

theorem exponent_zero_matrix : (homogeneous_zero_of_linear_tests s b a 0).ex F G = 0 :=
  FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun z => (homogeneous_test_factorization b a s 0 z).trans (zero_mul _))

theorem matrix_ex_sum_le (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (homogeneous_zero_of_linear_tests s b a (∑ j, m j)).ex F G ≤ ∑ j, (homogeneous_zero_of_linear_tests s b a (m j)).ex F G := by
  have hV : half_support_integral (homogeneous_zero_of_linear_tests s b a 0).y ≤ G :=
    (modular_relation_support_bound hs _ _ (fun _ _ => 0) hR (Moc_101.norm_minor_derivative_le hR hb) (Moc_101.norm_minor_derivative_le hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (FiniteVariableFamily.ex F G) (homogeneous_test_restrict b a s 0 _ _ fun z => ?_)))
    (FiniteVariableFamily.ex_sum_le_sum F (homogeneous_zero_of_linear_tests s b a 0) (fun j => (homogeneous_zero_of_linear_tests s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => homogeneous_test_factorization b a s (m j) z)

theorem exponent_row_restriction_le [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (homogeneous_zero_of_linear_tests s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (homogeneous_zero_of_linear_tests s b a m).ex F s := by
  obtain rfl : dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c : ∀ v, (homogeneous_zero_of_linear_tests s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S : Finset (homogeneous_zero_of_linear_tests s b a m).V := {.inl none, .inr none}
  have hc : (homogeneous_zero_of_linear_tests s b a m).variable_family_compatibility S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((homogeneous_test_factorization b a s m z).symm.trans_ne hz))
    have wed_100 : ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v wed_100 => by
      rcases mem_insert.1 wed_100 with rfl | wed_100
      · rfl
      · obtain rfl := mem_singleton.1 wed_100
        exact e.symm
    exact fun u hu v hv' => (wed_100 u hu).trans (wed_100 v hv').symm
  have hV : s ≤ half_support_integral fun v : S => (homogeneous_zero_of_linear_tests s b a m).y v := by
    have h₁ := half_support_integral_mono ![(0 : double_block_equiv) + !₂[0, s], 0] (fun v : S => (homogeneous_zero_of_linear_tests s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [half_support_integral_pair] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (FiniteVariableFamily.ex F s) ?_))
    (FiniteVariableFamily.fiber_ex_bound F (homogeneous_zero_of_linear_tests s b a m) S c hc (mem_insert_self ..) hs hV)
  refine homogeneous_test_restrict b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (homogeneous_test_factorization b a s m z).symm (zero_mul _))

theorem exponent_column_restriction_le (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (hG : 0 < G) : (homogeneous_zero_of_linear_tests s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  let g : ∀ v, (homogeneous_zero_of_linear_tests s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z : ∀ v, (homogeneous_zero_of_linear_tests s b a m).X v) : ∑ v, g v (z v) = ρ (z (.inl none)) + γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (FiniteVariableFamily.ex F G) ?_)) ((FiniteVariableFamily.growth_filtration_weight_component (homogeneous_zero_of_linear_tests s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((homogeneous_test_factorization b a s m z).symm.trans_ne hz))).trans (hg z).ge).ex_le_exp_mul F hG)
  refine homogeneous_test_restrict b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (homogeneous_test_factorization b a s m z).symm (zero_mul _))

omit [Fintype A] in
theorem Moc_101.combined_weight_up (c : ℝ) (z) : (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up c).norm_sum_le_homogeneous_card z = (eval_sum_elim_eq_algebra_map_mul a).norm_sum_le_homogeneous_card z + c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (eval_sum_elim_eq_algebra_map_mul a).wt o (z o)))).trans ?_
  exact add_right_comm ..

theorem matrix_ex_shift (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (homogeneous_zero_of_linear_tests s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  refine Eq.trans (FiniteVariableFamily.exponent_reweight_eq F G ((homogeneous_zero_of_linear_tests s b a m).up (c + c'))
    (homogeneous_zero_of_linear_tests s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (homogeneous_zero_of_linear_tests s b a m).wei_121 fun z => ?_) (FiniteVariableFamily.ex_up_eq_int_cast F _ _)
  have key {x y x' y' w : ℝ} (h : x' = x + c) (h' : y' = y + c') : x' + y' - w = x + y - w + (c + c') := by linarith
  exact (combined_weight_eq_sub_log (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (Moc_101.combined_weight_up b c _) (Moc_101.combined_weight_up a c' _)).trans
      ((FiniteVariableFamily.up_apply ..).trans (congrArg (· + (c + c')) (combined_weight_eq_sub_log b a s m z))).symm)

theorem matrix_relation_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (homogeneous_zero_of_linear_tests s b a m).labelled_configuration_relation (homogeneous_zero_of_linear_tests s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine FiniteVariableFamily.labelled_configuration_relation.up (FiniteVariableFamily.labelled_configuration_relation.trans ?_ (pair_step_of_loc (Moc_101.product_local_reindex b f) (Moc_101.product_local_reindex a e) _).prime_degree_bounds_map_cast_int_matrix) _
  rw [transfer_matrix_comparison s _ _ _ _ fun g => ?_]
  · exact FiniteVariableFamily.labelled_configuration_relation.exists_root_reflection_matrix _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl

theorem homogenization_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (homogeneous_zero_of_linear_tests s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  refine FiniteVariableFamily.expectation_eq_of_mutual_relation F G ?_ (matrix_relation_reindex b a m e f)
  simpa [Function.comp_assoc] using matrix_relation_reindex (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem exponent_mul_right_le (a' : ι' → Moc_101 A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').labelled_configuration_relation (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (homogeneous_zero_of_linear_tests s b a' (m * q)).ex F G ≤
      (homogeneous_zero_of_linear_tests s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  rw [homogeneous_zero_of_linear_tests, homogeneous_zero_of_linear_tests, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (matrix_relation_norm_bound F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (matrix_relation_of_modular_compatibility s (Moc_101.eval_sum_elim_eq_algebra_map_mul b) (Moc_101.eval_sum_elim_eq_algebra_map_mul a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]

theorem exponent_mul_left_le (b' : κ' → Moc_101 A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').labelled_configuration_relation (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG : 0 < G) :
    (homogeneous_zero_of_linear_tests s b' a (p * m)).ex F G ≤
      (homogeneous_zero_of_linear_tests s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  rw [homogeneous_zero_of_linear_tests, homogeneous_zero_of_linear_tests, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, mul_assoc, matrix_pairing_swap, matrix_pairing_swap F G s (Moc_101.eval_sum_elim_eq_algebra_map_mul b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (matrix_relation_norm_bound F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (matrix_relation_of_modular_compatibility (-s) (Moc_101.eval_sum_elim_eq_algebra_map_mul a) (Moc_101.eval_sum_elim_eq_algebra_map_mul b') k).ex F G) (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

open Classical in
private theorem matrix_unit_homogeneous_expansion (k : κ) (i : ι) (c : ℚ) : homogeneous_zero_of_linear_tests s b a (Matrix.single k i c) =
    (matrix_relation_of_modular_compatibility s ((Moc_101.eval_sum_elim_eq_algebra_map_mul b).exi_108 (Prod.mk k)) ((Moc_101.eval_sum_elim_eq_algebra_map_mul a).exi_108 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  refine congrArg (FiniteVariableFamily.up · _) (transfer_matrix_comparison s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]

open Classical in
theorem single_matrix_related_trace (k : κ) (i : ι) (c : ℚ) : (homogeneous_zero_of_linear_tests s b a (Matrix.single k i c)).labelled_configuration_relation (exi_114 s (b k) (a i)) :=
  matrix_unit_homogeneous_expansion b a k i c ▸ ((matrix_relation_scalar_compatible ..).trans
    (pair_step_of_loc (Moc_101.product_local_component b k) (Moc_101.product_local_component a i) _).prime_degree_bounds_map_cast_int_matrix).up _

open Classical in
theorem trace_related_single_one (k : κ) (i : ι) : (exi_114 s (b k) (a i)).labelled_configuration_relation (homogeneous_zero_of_linear_tests s b a (Matrix.single k i 1)) := by
  rw [matrix_unit_homogeneous_expansion]
  simp only [one_mul]
  exact (pair_step_of_loc (Moc_101.block_restriction_local b k) (Moc_101.block_restriction_local a i) _).prime_degree_bounds_map_cast_int_matrix.up _

theorem matrix_ex_le_sum (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (homogeneous_zero_of_linear_tests s b a m).ex F G ≤ ∑ k, ∑ i, (exi_114 s (b k) (a i)).ex F G := by
  classical
  have h := matrix_ex_sum_le F b a hs (fun p : κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (single_matrix_related_trace b a k i (m k i)).ex_le_exp_mul F h0

theorem trace_ex_shift (t u : Moc_101 A) (c c' : ℝ) :
    (exi_114 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (exi_114 s t u).ex F G := by
  rw [exi_114, exi_114, matrix_relation_shift_add, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, mul_left_comm]

end Ari_102.FiniteConfigurations
