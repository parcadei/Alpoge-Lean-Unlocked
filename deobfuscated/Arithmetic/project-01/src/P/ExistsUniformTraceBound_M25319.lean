import P.NumberFieldCoordinateConditions_M63426
set_option autoImplicit false
namespace estimate_le_of_index_le.RecursivePredicates
open RecursiveComplexity
abbrev exists_ball_eventually_regular (M : PadicComplexRealization) (f : ℕ → ℕ → ℕ) (x y : M.T .n) : M.T .n := M.ap (a := .n) (b := .n) (c := .n) f x y
def R (f : ℕ → ℕ → ℕ) : Prop := IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ a b, exists_ball_eventually_regular M f (sum_sq_norm_inner_matrix_mul_vec_eq M a) (sum_sq_norm_inner_matrix_mul_vec_eq M b) = sum_sq_norm_inner_matrix_mul_vec_eq M (f a b)
abbrev adjoint_translation_formula (t : ∀ M : PadicComplexRealization, RationalMatrixAlgebraConditions M [.n, .n] → M.T .n) : Prop := IsTerm (HasComplexityBound := HasComplexityBound) [model_pair_subobject.n, model_pair_subobject.n] model_pair_subobject.n t
theorem exists_nonarchimedean_product_approximation : adjoint_translation_formula fun _ e => e.2.1 := (IsTerm.tendsto_coeff_sum_smul model_pair_subobject.n (IsTerm.hd (HasComplexityBound := HasComplexityBound) [] model_pair_subobject.n) :)
theorem lie_projection_bound_mono : adjoint_translation_formula fun _ e => e.1 := IsTerm.hd [model_pair_subobject.n] model_pair_subobject.n
theorem tendsto_padic_of_pow_dvd_sub : adjoint_translation_formula fun M _ => sum_sq_norm_inner_matrix_mul_vec_eq M 0 := IsTerm.matrix_reduction_of_auxiliary_bounds (HasComplexityBound := HasComplexityBound) [model_pair_subobject.n, model_pair_subobject.n] model_pair_subobject.n (0 : ℕ)
variable {t u : ∀ M : PadicComplexRealization, RationalMatrixAlgebraConditions M [.n, .n] → M.T .n} {f g h p : ℕ → ℕ → ℕ}
theorem uniform_points_of_uniform_bounds (f : ℕ → ℕ → ℕ) (a : adjoint_translation_formula t) (b : adjoint_translation_formula u) : adjoint_translation_formula fun M e => exists_ball_eventually_regular M f (t M e) (u M e) := (IsTerm.ap (HasComplexityBound := HasComplexityBound) (a := model_pair_subobject.n) (b := model_pair_subobject.n) (c := model_pair_subobject.n) f a b :)
theorem ev (a : adjoint_translation_formula t) (b : adjoint_translation_formula u) (e : ∀ x y : ℕ, t (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (y, x, ()) = u (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (y, x, ())) : IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ x y : M.T model_pair_subobject.n, t M (y, x, ()) = u M (y, x, ()) :=
  ⟨_, (DefinableFormula.eq a b).all.all, e, fun _ h => h⟩
theorem scaled_from_cols_weight_le (M : PadicComplexRealization) (a : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq M (a + 1) = exists_ball_eventually_regular M (fun a _ => a + 1) (sum_sq_norm_inner_matrix_mul_vec_eq M a) (sum_sq_norm_inner_matrix_mul_vec_eq M a) := Function.iterate_succ_apply' _ _ _
theorem exists_level_three_translate : R fun a _ => a := (ev (uniform_points_of_uniform_bounds (fun a _ => a) exists_nonarchimedean_product_approximation lie_projection_bound_mono) exists_nonarchimedean_product_approximation fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem snd : R fun _ b => b := (ev (uniform_points_of_uniform_bounds (fun _ b => b) exists_nonarchimedean_product_approximation lie_projection_bound_mono) lie_projection_bound_mono fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem homogeneous_pullback_vanishing : R fun _ _ => 0 := (ev (uniform_points_of_uniform_bounds (fun _ _ => 0) exists_nonarchimedean_product_approximation lie_projection_bound_mono) tendsto_padic_of_pow_dvd_sub fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem succ_le_mul_of_two_le : R fun a _ => a + 1 := (ev (uniform_points_of_uniform_bounds (fun a _ => a + 1) exists_nonarchimedean_product_approximation lie_projection_bound_mono) (uniform_points_of_uniform_bounds (fun a _ => a + 1) exists_nonarchimedean_product_approximation exists_nonarchimedean_product_approximation) fun _ _ => rfl).mono fun M e a _ => (e _ _).trans (scaled_from_cols_weight_le M a).symm
theorem R.exists_computable_bound (a : R f) (b : R g) (c : R h) : R fun x y => f (g x y) (h x y) :=
  ((ev (uniform_points_of_uniform_bounds (fun x y => f (g x y) (h x y)) exists_nonarchimedean_product_approximation lie_projection_bound_mono) (uniform_points_of_uniform_bounds f (uniform_points_of_uniform_bounds g exists_nonarchimedean_product_approximation lie_projection_bound_mono) (uniform_points_of_uniform_bounds h exists_nonarchimedean_product_approximation lie_projection_bound_mono)) fun _ _ => rfl).eve_100 (a.eve_100 (b.eve_100 c))).mono fun M e x y =>
    (e.1 _ _).trans ((congrArg₂ (exists_ball_eventually_regular M f) (e.2.2.1 x y) (e.2.2.2 x y)).trans (e.2.1 _ _))
theorem R.reindex_bounded_family (a : R f) (e : ∀ x y, g x y = f x y) : R g := (funext₂ e : g = f) ▸ a
theorem exists_nonzero_twisted_power_sum (a : R f) (b : R g) (c : R p) (e0 : ∀ x, h x 0 = f x x) (e1 : ∀ x y, h x (y + 1) = g (p x y) (h x y)) : R h :=
  (((ev (uniform_points_of_uniform_bounds h exists_nonarchimedean_product_approximation tendsto_padic_of_pow_dvd_sub) (uniform_points_of_uniform_bounds f exists_nonarchimedean_product_approximation exists_nonarchimedean_product_approximation) fun x _ => e0 x).eve_100 (ev (uniform_points_of_uniform_bounds h exists_nonarchimedean_product_approximation (uniform_points_of_uniform_bounds (fun a _ => a + 1) lie_projection_bound_mono lie_projection_bound_mono)) (uniform_points_of_uniform_bounds g (uniform_points_of_uniform_bounds p exists_nonarchimedean_product_approximation lie_projection_bound_mono) (uniform_points_of_uniform_bounds h exists_nonarchimedean_product_approximation lie_projection_bound_mono)) e1)).eve_100 (a.eve_100 (b.eve_100 c))).mono
    fun M e x y => by
      induction y with
      | zero => exact (e.1.1 _ (sum_sq_norm_inner_matrix_mul_vec_eq M 0)).trans ((e.2.1 x x).trans (congrArg _ (e0 x).symm))
      | succ y ih =>
        rw [scaled_from_cols_weight_le, e1]
        exact (e.1.2 _ _).trans ((congrArg₂ (exists_ball_eventually_regular M g) (e.2.2.2 x y) ih).trans (e.2.2.1 _ _))
theorem add : R (· + ·) := exists_nonzero_twisted_power_sum exists_level_three_translate (succ_le_mul_of_two_le.exists_computable_bound snd snd) exists_level_three_translate (fun _ => rfl) fun _ _ => rfl
theorem mul : R (· * ·) := exists_nonzero_twisted_power_sum homogeneous_pullback_vanishing (add.exists_computable_bound snd exists_level_three_translate) exists_level_three_translate (fun _ => rfl) fun _ _ => rfl
theorem fg_adjoin_and_is_transcendence_basis : R (· - ·) := exists_nonzero_twisted_power_sum exists_level_three_translate (exists_nonzero_twisted_power_sum (h := fun _ b => b - 1) homogeneous_pullback_vanishing exists_level_three_translate snd (fun _ => rfl) fun _ _ => rfl) exists_level_three_translate (fun _ => rfl) fun _ _ => rfl
theorem exi_114 : R Nat.pair := by
  have o := succ_le_mul_of_two_le.exists_computable_bound homogeneous_pullback_vanishing homogeneous_pullback_vanishing
  have i := fg_adjoin_and_is_transcendence_basis.exists_computable_bound o (fg_adjoin_and_is_transcendence_basis.exists_computable_bound snd exists_level_three_translate)
  refine (add.exists_computable_bound (mul.exists_computable_bound (fg_adjoin_and_is_transcendence_basis.exists_computable_bound o i) (add.exists_computable_bound (mul.exists_computable_bound snd snd) exists_level_three_translate)) (mul.exists_computable_bound i (add.exists_computable_bound (add.exists_computable_bound (mul.exists_computable_bound exists_level_three_translate exists_level_three_translate) exists_level_three_translate) snd))).reindex_bounded_family fun x y => ?_
  rw [Nat.pair]
  split_ifs with l
  · simp [show 1 - (y - x) = 0 by omega]
  · simp [show y - x = 0 by omega]
theorem exi_104 {l : ℕ → ℕ} (a : R f) (e : ∀ x y, l (Nat.pair x y) = f x y) : R fun x _ => l x :=
  (((ev (uniform_points_of_uniform_bounds (fun x _ => l x) exists_nonarchimedean_product_approximation lie_projection_bound_mono) (uniform_points_of_uniform_bounds (fun x _ => l x) exists_nonarchimedean_product_approximation exists_nonarchimedean_product_approximation) fun _ _ => rfl).eve_100 (ev (uniform_points_of_uniform_bounds (fun x _ => l x) (uniform_points_of_uniform_bounds Nat.pair exists_nonarchimedean_product_approximation lie_projection_bound_mono) (uniform_points_of_uniform_bounds Nat.pair exists_nonarchimedean_product_approximation lie_projection_bound_mono)) (uniform_points_of_uniform_bounds f exists_nonarchimedean_product_approximation lie_projection_bound_mono) e)).eve_100
    (a.eve_100 exi_114)).mono fun M q x y => by
      obtain ⟨⟨b, c⟩, rfl⟩ : ∃ z : ℕ × ℕ, Nat.pair z.1 z.2 = x := ⟨_, Nat.pair_unpair x⟩
      refine (q.1.1 _ _).trans ?_
      show exists_ball_eventually_regular M _ (sum_sq_norm_inner_matrix_mul_vec_eq M (b.pair c)) (sum_sq_norm_inner_matrix_mul_vec_eq M (b.pair c)) = sum_sq_norm_inner_matrix_mul_vec_eq M (l (b.pair c))
      rw [e, ← q.2.2 b c]
      exact (q.1.2 _ _).trans (q.2.1 b c)
theorem exists_primitive_residue_multiple {l : ℕ → ℕ} (a : Nat.Primrec l) : R fun x _ => l x := by
  have le : R fun x _ => x.unpair.1 := exi_104 exists_level_three_translate fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have real_imag_entry_realizations : R fun x _ => x.unpair.2 := exi_104 snd fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  induction a with
  | zero => exact homogeneous_pullback_vanishing
  | succ => exact succ_le_mul_of_two_le
  | left => exact le
  | right => exact real_imag_entry_realizations
  | pair _ _ a b => exact exi_114.exists_computable_bound a b
  | comp _ _ a b => exact a.exists_computable_bound b b
  | @prec f g _ _ a b =>
    exact (exists_nonzero_twisted_power_sum (h := fun z n => n.rec (f z) fun y IH => g (z.pair (y.pair IH))) a (b.exists_computable_bound (exi_114.exists_computable_bound le (exi_114.exists_computable_bound real_imag_entry_realizations snd)) snd) exi_114 (fun _ => rfl)
      fun x y => (congrArg (fun q : ℕ × ℕ => g (q.1.pair (q.2.pair _))) (Nat.unpair_pair x y)).symm).exists_computable_bound le real_imag_entry_realizations

theorem rep : estimate_le_of_index_le.mv_polynomial_relation_condition := by
  refine ⟨fun f a => ((exists_primitive_residue_multiple (Primrec₂.unpaired'.2 a)).exists_computable_bound exi_114 exi_114).reindex_bounded_family fun x y => (congrArg (fun q : ℕ × ℕ => f q.1 q.2) (Nat.unpair_pair x y)).symm, ?_⟩
  have z := DefinableFormula.partial_derivative_relations (HasComplexityBound := HasComplexityBound) (a := model_pair_subobject.n) (b := model_pair_subobject.n) (· < ·) exists_nonarchimedean_product_approximation tendsto_padic_of_pow_dvd_sub
  have a := DefinableFormula.partial_derivative_relations (HasComplexityBound := HasComplexityBound) (a := model_pair_subobject.n) (b := model_pair_subobject.n) (· < ·) exists_nonarchimedean_product_approximation (uniform_points_of_uniform_bounds (fun a _ => a + 1) lie_projection_bound_mono lie_projection_bound_mono)
  have b := DefinableFormula.partial_derivative_relations (HasComplexityBound := HasComplexityBound) (a := model_pair_subobject.n) (b := model_pair_subobject.n) (· < ·) exists_nonarchimedean_product_approximation lie_projection_bound_mono
  have c := DefinableFormula.eq exists_nonarchimedean_product_approximation lie_projection_bound_mono
  refine ⟨_, (z.not.and ((a.and (b.not.and c.not)).not.and ((b.and a.not).not.and (c.and a.not).not))).all.all, fun (x y : ℕ) => ?_, fun M e x n => ?_⟩
  · show ¬ x < 0 ∧ ¬ (x < y + 1 ∧ ¬ x < y ∧ ¬ x = y) ∧ ¬ (x < y ∧ ¬ x < y + 1) ∧ ¬ (x = y ∧ ¬ x < y + 1)
    omega
  induction n with
  | zero => exact iff_of_false (e x x).1 fun ⟨_, l, _⟩ => absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨-, p, q, r⟩ := e x (sum_sq_norm_inner_matrix_mul_vec_eq M n)
    rw [scaled_from_cols_weight_le, Nat.exists_lt_succ_right, ← ih]
    exact ⟨fun l => by_contra fun o => p ⟨l, not_or.1 o⟩, fun l => by_contra fun o => l.elim (fun l => q ⟨l, o⟩) fun l => r ⟨l, o⟩⟩
end estimate_le_of_index_le.RecursivePredicates
