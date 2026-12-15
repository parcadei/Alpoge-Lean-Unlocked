import P.NumberFieldCoordinateConditions_M63426
import P.ExistsFormVanishingOnTranslates_M50640
set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.NaturalPowers
open RecursiveComplexity
section
variable {Γ : List model_pair_subobject} {a b c d : model_pair_subobject}
def T (Γ : List model_pair_subobject) (s : model_pair_subobject) := {t : ∀ M : PadicComplexRealization, RationalMatrixAlgebraConditions M Γ → M.T s // IsTerm Γ s t}
def F (Γ : List model_pair_subobject) := {φ : ∀ M : PadicComplexRealization, RationalMatrixAlgebraConditions M Γ → Prop // DefinableFormula Γ φ}
def torsion_valuation_of_unit_order : T (a :: Γ) a := ⟨_, .hd Γ a⟩
def valuation_bound_of_derivation_basis : T (b :: a :: Γ) a := ⟨_, .tendsto_coeff_sum_smul b (.hd Γ a)⟩
def pow_lt_of_scaled_bound : T (c :: b :: a :: Γ) a := ⟨_, .tendsto_coeff_sum_smul c (.tendsto_coeff_sum_smul b (.hd Γ a))⟩
def matrix_reduction_of_auxiliary_bounds (a : model_pair_subobject) (x : HasComplexityBound a) : T Γ a := ⟨_, .matrix_reduction_of_auxiliary_bounds Γ a x⟩
def exists_ball_eventually_regular (a b c : model_pair_subobject) (f : HasComplexityBound a → HasComplexityBound b → HasComplexityBound c) (t : T Γ a) (u : T Γ b) : T Γ c := ⟨_, .ap f t.2 u.2⟩
def eq (t u : T Γ a) : F Γ := ⟨_, .eq t.2 u.2⟩
def F.prime_power_window_not (φ : F Γ) : F Γ := ⟨_, φ.2.not⟩
def F.eve_100 (φ ψ : F Γ) : F Γ := ⟨_, φ.2.and ψ.2⟩
def all (a : model_pair_subobject) (φ : F (a :: Γ)) : F Γ := ⟨_, φ.2.all⟩
def ad : T Γ .k → T Γ .k → T Γ .k := exists_ball_eventually_regular .k .k .k (· + ·)
def scaled_det_eq_of_mem_span : T Γ .k → T Γ .k → T Γ .k := exists_ball_eventually_regular .k .k .k (· * ·)
def polynomial_family_relation_of_det_bound (t : T Γ .k) : T Γ .k := exists_ball_eventually_regular .k .k .k (fun x _ => -x) t t
def exists_uniform_adjoint_residual_bound (t : T Γ .k) : T Γ .k := exists_ball_eventually_regular .k .k .k (fun x _ => x⁻¹) t t
def eq_zero_of_pairing_vanishes : T Γ .k := matrix_reduction_of_auxiliary_bounds .k (0 : ℂ)
def map_zeta_ratio_inv_action : T Γ .k := matrix_reduction_of_auxiliary_bounds .k (1 : ℂ)
def degree_sum_le_cubic_bound : T Γ .n := matrix_reduction_of_auxiliary_bounds .n (0 : ℕ)
def scaled_from_cols_weight_le (t : T Γ .n) : T Γ .n := exists_ball_eventually_regular .n .n .n (fun a _ : ℕ => a + 1) t t
def algebraic_relation_of_cofinite_specializations (t : T Γ .n) : T Γ .k := exists_ball_eventually_regular .n .n .k (fun a _ : ℕ => (a : ℂ)) t t
def zpow_mul_mem_padic_int_iff : T Γ .e → T Γ .n → T Γ .k := exists_ball_eventually_regular .e .n .k fun e i => e i
def common_zero_iff_of_span_eq : T Γ .k → T Γ .e → T Γ .e := exists_ball_eventually_regular .k .e .e fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)
def extension_scalar_action : T Γ .e → T Γ .k → T Γ .e := exists_ball_eventually_regular .e .k .e fun (e : E) (x : ℂ) => exi_107 e x
end
def field_constant : F [] := all .k (all .k (all .k ((eq (ad (ad pow_lt_of_scaled_bound valuation_bound_of_derivation_basis) torsion_valuation_of_unit_order) (ad pow_lt_of_scaled_bound (ad valuation_bound_of_derivation_basis torsion_valuation_of_unit_order))).eve_100 ((eq (ad eq_zero_of_pairing_vanishes torsion_valuation_of_unit_order) torsion_valuation_of_unit_order).eve_100 ((eq (ad (polynomial_family_relation_of_det_bound torsion_valuation_of_unit_order) torsion_valuation_of_unit_order) eq_zero_of_pairing_vanishes).eve_100
  ((eq (scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span pow_lt_of_scaled_bound valuation_bound_of_derivation_basis) torsion_valuation_of_unit_order) (scaled_det_eq_of_mem_span pow_lt_of_scaled_bound (scaled_det_eq_of_mem_span valuation_bound_of_derivation_basis torsion_valuation_of_unit_order))).eve_100 ((eq (scaled_det_eq_of_mem_span valuation_bound_of_derivation_basis torsion_valuation_of_unit_order) (scaled_det_eq_of_mem_span torsion_valuation_of_unit_order valuation_bound_of_derivation_basis)).eve_100 ((eq (scaled_det_eq_of_mem_span map_zeta_ratio_inv_action torsion_valuation_of_unit_order) torsion_valuation_of_unit_order).eve_100 (((eq torsion_valuation_of_unit_order eq_zero_of_pairing_vanishes).prime_power_window_not.eve_100 (eq (scaled_det_eq_of_mem_span torsion_valuation_of_unit_order (exists_uniform_adjoint_residual_bound torsion_valuation_of_unit_order)) map_zeta_ratio_inv_action).prime_power_window_not).prime_power_window_not.eve_100
    ((eq (exists_uniform_adjoint_residual_bound eq_zero_of_pairing_vanishes) eq_zero_of_pairing_vanishes).eve_100 ((eq (scaled_det_eq_of_mem_span pow_lt_of_scaled_bound (ad valuation_bound_of_derivation_basis torsion_valuation_of_unit_order)) (ad (scaled_det_eq_of_mem_span pow_lt_of_scaled_bound valuation_bound_of_derivation_basis) (scaled_det_eq_of_mem_span pow_lt_of_scaled_bound torsion_valuation_of_unit_order))).eve_100 (eq eq_zero_of_pairing_vanishes map_zeta_ratio_inv_action).prime_power_window_not)))))))))))
def auxiliary_field_constant : F [] := all .k (all .e (all .n ((eq (algebraic_relation_of_cofinite_specializations degree_sum_le_cubic_bound) eq_zero_of_pairing_vanishes).eve_100 (((eq (algebraic_relation_of_cofinite_specializations (scaled_from_cols_weight_le torsion_valuation_of_unit_order)) (ad (algebraic_relation_of_cofinite_specializations torsion_valuation_of_unit_order) map_zeta_ratio_inv_action)).eve_100 (eq (algebraic_relation_of_cofinite_specializations (scaled_from_cols_weight_le torsion_valuation_of_unit_order)) eq_zero_of_pairing_vanishes).prime_power_window_not).eve_100
  ((eq (zpow_mul_mem_padic_int_iff (common_zero_iff_of_span_eq pow_lt_of_scaled_bound valuation_bound_of_derivation_basis) degree_sum_le_cubic_bound) pow_lt_of_scaled_bound).eve_100 ((eq (zpow_mul_mem_padic_int_iff (common_zero_iff_of_span_eq pow_lt_of_scaled_bound valuation_bound_of_derivation_basis) (scaled_from_cols_weight_le torsion_valuation_of_unit_order)) (zpow_mul_mem_padic_int_iff valuation_bound_of_derivation_basis torsion_valuation_of_unit_order)).eve_100 ((eq (zpow_mul_mem_padic_int_iff (extension_scalar_action valuation_bound_of_derivation_basis pow_lt_of_scaled_bound) degree_sum_le_cubic_bound) map_zeta_ratio_inv_action).eve_100
    ((eq (zpow_mul_mem_padic_int_iff (extension_scalar_action valuation_bound_of_derivation_basis pow_lt_of_scaled_bound) (scaled_from_cols_weight_le torsion_valuation_of_unit_order)) (ad (scaled_det_eq_of_mem_span (zpow_mul_mem_padic_int_iff (extension_scalar_action valuation_bound_of_derivation_basis pow_lt_of_scaled_bound) torsion_valuation_of_unit_order) pow_lt_of_scaled_bound) (zpow_mul_mem_padic_int_iff valuation_bound_of_derivation_basis torsion_valuation_of_unit_order))).eve_100 (all .k (eq (zpow_mul_mem_padic_int_iff (extension_scalar_action pow_lt_of_scaled_bound torsion_valuation_of_unit_order) (scaled_from_cols_weight_le valuation_bound_of_derivation_basis)) eq_zero_of_pairing_vanishes).prime_power_window_not).prime_power_window_not))))))))
theorem exists_bounded_conjugate_fields : power_series_valuation_hypothesis := by
  refine ⟨_, (field_constant.eve_100 auxiliary_field_constant).2, ⟨fun x y z : ℂ => ⟨add_assoc x y z, zero_add z, neg_add_cancel z, mul_assoc x y z, mul_comm y z, one_mul z,
    fun h => h.2 (mul_inv_cancel₀ (a := z) h.1), inv_zero (G₀ := ℂ), mul_add x y z, zero_ne_one (α := ℂ)⟩, fun (x : ℂ) (e : E) (n : ℕ) => ⟨Nat.cast_zero (R := ℂ),
      ⟨Nat.cast_succ (R := ℂ) n, Nat.cast_ne_zero (R := ℂ).2 n.succ_ne_zero⟩, rfl, rfl, rfl, rfl, fun h => (coordinate_derivative_of_simple_root e n).elim h⟩⟩, fun M ⟨h1, h2⟩ => ?_⟩
  let o := M.matrix_reduction_of_auxiliary_bounds (a := .k) (0 : ℂ)
  let e₀ := M.matrix_reduction_of_auxiliary_bounds (a := .e) (0 : E)
  have exists_injective_matrix_extension : ∀ a, sum_sq_norm_inner_matrix_mul_vec_eq M (a + 1) = M.ap (a := .n) (b := .n) (c := .n) (fun a _ : ℕ => a + 1) (sum_sq_norm_inner_matrix_mul_vec_eq M a) (sum_sq_norm_inner_matrix_mul_vec_eq M a) := fun a => Function.iterate_succ_apply' _ a _
  have co : ∀ (m : ℕ) (v : ℕ → M.T .k), ∃ e, ∀ i < m, eigenvalue_valuation_eq_of_integral_left_mul M e i = v i := fun m => by
    induction m with
    | zero => exact fun _ => ⟨e₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro v
      obtain ⟨e, he⟩ := ih fun i => v (i + 1)
      refine ⟨M.ap (a := .k) (b := .e) (c := .e) (fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)) (v 0) e, fun i l => ?_⟩
      cases i with
      | zero => exact (h2 (v 0) e (sum_sq_norm_inner_matrix_mul_vec_eq M 0)).2.2.1
      | succ i =>
        rw [eigenvalue_valuation_eq_of_integral_left_mul, exists_injective_matrix_extension]
        exact Eq.trans (h2 (v 0) e (sum_sq_norm_inner_matrix_mul_vec_eq M i)).2.2.2.1 (he i (Nat.lt_of_succ_lt_succ l))
  let K : Field (M.T .k) := @Field.ofMinimalAxioms _ ⟨M.ap (a := .k) (b := .k) (c := .k) (· + ·)⟩ ⟨M.ap (a := .k) (b := .k) (c := .k) (· * ·)⟩
    ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => -x) x x⟩ ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => x⁻¹) x x⟩ ⟨o⟩ ⟨M.matrix_reduction_of_auxiliary_bounds (a := .k) (1 : ℂ)⟩
    (fun x y z => (h1 x y z).1) (fun x => (h1 o o x).2.1) (fun x => (h1 o o x).2.2.1) (fun x y z => (h1 x y z).2.2.2.1) (fun x y => (h1 o x y).2.2.2.2.1)
    (fun x => (h1 o o x).2.2.2.2.2.1) (fun x n => by_contra fun q => (h1 o o x).2.2.2.2.2.2.1 ⟨n, q⟩) (h1 o o o).2.2.2.2.2.2.2.1
    (fun x y z => (h1 x y z).2.2.2.2.2.2.2.2.1) ⟨_, _, (h1 o o o).2.2.2.2.2.2.2.2.2⟩
  refine ⟨⟨K, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, ofl_100 fun v n => ?_, fraction_ring_char_zero (fun n => M.ap (a := .n) (b := .n) (c := .k) (fun a _ : ℕ => (a : ℂ)) (sum_sq_norm_inner_matrix_mul_vec_eq M n) (sum_sq_norm_inner_matrix_mul_vec_eq M n))
    (h2 o e₀ (sum_sq_norm_inner_matrix_mul_vec_eq M 0)).1 fun n => ?_⟩, fun v m => co m v⟩
  · obtain ⟨e, he⟩ := co (n + 1) v
    obtain ⟨x, hx⟩ := not_forall_not.1 (h2 o e (sum_sq_norm_inner_matrix_mul_vec_eq M n)).2.2.2.2.2.2
    have : ∀ n, exi_107 (eigenvalue_valuation_eq_of_integral_left_mul M e) x n = eigenvalue_valuation_eq_of_integral_left_mul M (M.ap (a := .e) (b := .k) (c := .e) (fun (e : E) (x : ℂ) => exi_107 e x) e x) n := fun n => by
      induction n with
      | zero => exact Eq.symm (h2 x e (sum_sq_norm_inner_matrix_mul_vec_eq M 0)).2.2.2.2.1
      | succ n ih =>
        rw [exi_107, ih, eigenvalue_valuation_eq_of_integral_left_mul.eq_1 M _ (n + 1), exists_injective_matrix_extension]
        exact Eq.symm (h2 x e (sum_sq_norm_inner_matrix_mul_vec_eq M n)).2.2.2.2.2.1
    refine ⟨eigenvalue_valuation_eq_of_integral_left_mul M e, x, he, ?_⟩
    rw [this, eigenvalue_valuation_eq_of_integral_left_mul, exists_injective_matrix_extension]
    exact hx
  · simp only [exists_injective_matrix_extension]
    exact (h2 o e₀ (sum_sq_norm_inner_matrix_mul_vec_eq M n)).2.1
end estimate_le_of_index_le.NaturalPowers
