import P.ExistsUniformTraceBound_M14079

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily
open Filter
def bounded_predicate_family (P : ℕ → Prop) : BoundedCoefficientFamily := ⟨fun R => ∀ c ≥ R, P c, fun h l c m => h c (l.trans m)⟩
def is_polynomial_map {α : Type} (b f : α → ℝ) : BoundedCoefficientFamily := ⟨fun R => ∀ x, 2 ≤ b x → |f x| ≤ b x ^ R, fun h l x m =>
  (h x m).trans (pow_le_pow_right₀ (one_le_two.trans m) l)⟩
def power_growth_estimate_of_le_pow (X : ℕ) : ℝ := X + 2
def ModularBranchData {α : Type} (b : α → ℝ) (f : α → ℕ) : BoundedCoefficientFamily := is_polynomial_map b fun x => f x
variable [Sc] {S : BoundedCoefficientFamily} {i j n : ℕ} {P Q : ℕ → Prop} {α : Type} {b f g : α → ℝ} {u v : α → ℕ}
theorem exists_eventual_integral_matrix (h : ∀ᶠ c in atTop, P c) : determinant_product_equations (bounded_predicate_family P) 0 WeightedIrreducibilityBounds P := .reindex_bounded_family h.exists fun R s => ⟨R, le_refl R, s R le_rfl⟩
theorem uniform_threshold_of_eventually (h : ∀ᶠ c in atTop, P c) : determinant_product_equations (bounded_predicate_family P) 0 WeightedIrreducibilityBounds fun a => ∀ c ≥ a, P c := .reindex_bounded_family (eventually_atTop.1 h) fun R s => ⟨R, le_refl R, s⟩
theorem eventually_norm_sub_fderiv_le_second_variable {P : ℕ → ℕ → Prop} (h : ∀ e, ∀ᶠ c in atTop, P e c) (n : ℕ) : determinant_product_equations (bounded_predicate_family fun c => ∀ e ≤ n, P e c) 0 WeightedIrreducibilityBounds fun c => ∀ e ≤ n, P e c :=
  exists_eventual_integral_matrix ((eventually_all_finite (Set.finite_le_nat n)).2 fun e _ => h e)
theorem annihilation_scalar_extension (h : ∃ c, P c) : determinant_product_equations (bounded_predicate_family P) 0 WeightedIrreducibilityBounds P := .reindex_bounded_family h fun R s => ⟨R, le_refl R, s R le_rfl⟩
namespace has_normalized_inverse_data
instance inverse_data_conjunction [has_normalized_inverse_data S (bounded_predicate_family P) i] [has_normalized_inverse_data S (bounded_predicate_family Q) j] : has_normalized_inverse_data S (bounded_predicate_family fun c => P c ∧ Q c) (Nat.add i j) :=
  eval_inclusion_eq_comp_map (T := (bounded_predicate_family P).eve_100 (bounded_predicate_family Q)) fun _ h c m => ⟨h.1 c m, h.2 c m⟩
instance normalized_inverse_degree_bound [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] : has_normalized_inverse_data S (bounded_predicate_family fun c => n ≤ c) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds n) fun _ h _ m => le_trans h m
instance inverse_data_strict_bound [has_normalized_inverse_data S (WeightedIrreducibilityBounds n.succ) i] : has_normalized_inverse_data S (bounded_predicate_family fun c => n < c) i := normalized_inverse_degree_bound
instance inverse_data_bounded_forall {P : ℕ → ℕ → Prop} [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] [y : ∀ e, has_normalized_inverse_data (S.eve_100 (WeightedIrreducibilityBounds e)) (bounded_predicate_family (P e)) j] :
    has_normalized_inverse_data S (bounded_predicate_family fun c => ∀ e ≤ n, P e c) (Nat.add j i) := ⟨fun R h c m e l =>
  (y e).le _ ⟨S.mono h (le_expanded_bound_of_level_le i R), le_trans l (x.le R h)⟩ c ((iterate_add_2 j i R).ge.trans m)⟩
instance inverse_data_absolute_growth {f : ℝ → ℝ} [has_normalized_inverse_data S (is_polynomial_map (· + 2) f) i] : has_normalized_inverse_data S (bounded_predicate_family fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) i :=
  eval_inclusion_eq_comp_map (T := is_polynomial_map (· + 2) f) fun _ h _ m x l => (is_polynomial_map (· + 2) f).mono h m x (le_add_of_nonneg_left l)
instance normalized_inverse_growth_bound {u : ℕ → ℕ} [has_normalized_inverse_data S (ModularBranchData (↑) u) i] : has_normalized_inverse_data S (bounded_predicate_family fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i :=
  eval_inclusion_eq_comp_map (T := ModularBranchData (↑) u) fun _ h _ m X l => by
    exact_mod_cast (le_abs_self (u X : ℝ)).trans ((ModularBranchData (↑) u).mono h m X (by exact_mod_cast l))
instance inverse_data_natural_growth {u : ℕ → ℕ} [has_normalized_inverse_data S (ModularBranchData power_growth_estimate_of_le_pow u) i] : has_normalized_inverse_data S (bounded_predicate_family fun c => ∀ X, u X ≤ (X + 2) ^ c) i :=
  eval_inclusion_eq_comp_map (T := ModularBranchData power_growth_estimate_of_le_pow u) fun _ h _ m X => by
    have := (le_abs_self (u X : ℝ)).trans ((ModularBranchData power_growth_estimate_of_le_pow u).mono h m X (le_add_of_nonneg_left X.cast_nonneg))
    rw [power_growth_estimate_of_le_pow] at this; exact_mod_cast this
theorem normalized_inverse_of_polynomial_bound (h : ∀ x, 2 ≤ b x → |f x| ≤ b x) : has_normalized_inverse_data S (is_polynomial_map b f) 2 :=
  eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (1 : ℕ)) fun _ l => (is_polynomial_map b f).mono (R := 1) (fun x m => (h x m).trans (pow_one _).ge) l
instance normalized_inverse_polynomial_add_1 [has_normalized_inverse_data S (is_polynomial_map b f) i] [has_normalized_inverse_data S (is_polynomial_map b g) j] : has_normalized_inverse_data S (is_polynomial_map b fun x => f x + g x) (Nat.add 1 (Nat.add i j)) :=
  valuation_sum_mul_le_1 (T := is_polynomial_map b f) (U := is_polynomial_map b g) fun R h h' => (is_polynomial_map b _).mono (fun x m => (abs_add_le _ _).trans (by
    rw [pow_succ]; nlinarith [h x m, h' x m, (abs_nonneg _).trans (h x m)])) (exists_uniform_valuation_bound_of_is_algebraic R).2.2
instance normalized_inverse_polynomial_mul_1 [has_normalized_inverse_data S (is_polynomial_map b f) i] [has_normalized_inverse_data S (is_polynomial_map b g) j] : has_normalized_inverse_data S (is_polynomial_map b fun x => f x * g x) (Nat.add 1 (Nat.add i j)) :=
  valuation_sum_mul_le_1 (T := is_polynomial_map b f) (U := is_polynomial_map b g) fun R h h' => (is_polynomial_map b _).mono (fun x m => (abs_mul _ _).trans_le (by
    rw [pow_add]; exact mul_le_mul (h x m) (h' x m) (abs_nonneg _) ((abs_nonneg _).trans (h x m)))) (exists_uniform_valuation_bound_of_is_algebraic R).1
instance normalized_inverse_polynomial_pow [has_normalized_inverse_data S (is_polynomial_map b f) i] [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) j] : has_normalized_inverse_data S (is_polynomial_map b fun x => f x ^ n) (Nat.add 1 (Nat.add i j)) :=
  valuation_sum_mul_le_1 (T := is_polynomial_map b f) (U := WeightedIrreducibilityBounds n) fun R h h' => (is_polynomial_map b _).mono (fun x m => (abs_pow _ _).trans_le (by
    rw [pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (h x m) n)) ((Nat.mul_le_mul_left R h').trans (exists_uniform_valuation_bound_of_is_algebraic R).2.1)
instance inverse_data_polynomial_branch [h : has_normalized_inverse_data S (ModularBranchData b u) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => u x) i := h
instance inverse_data_shifted_identity : has_normalized_inverse_data S (is_polynomial_map (· + 2) fun x : ℝ => x) 2 := normalized_inverse_of_polynomial_bound fun x m => by rw [abs_of_nonneg (by linarith)]; linarith
instance normalized_inverse_const {a : ℝ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds a) i] : has_normalized_inverse_data S (is_polynomial_map b fun _ => a) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds a) fun R h x m =>
  le_trans h (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two m R))
theorem normalized_inverse_modular_branch [h : has_normalized_inverse_data S (is_polynomial_map b f) i] (e : ∀ x, (u x : ℝ) = f x) : has_normalized_inverse_data S (ModularBranchData b u) i := (congrArg (fun f => has_normalized_inverse_data S (is_polynomial_map b f) i) (funext e)).mpr h
theorem branch_normalized_inverse [has_normalized_inverse_data S (ModularBranchData b v) i] (e : ∀ x, u x ≤ v x) : has_normalized_inverse_data S (ModularBranchData b u) i := eval_inclusion_eq_comp_map (T := ModularBranchData b v) fun _ h x m =>
  le_trans (by simpa using e x) (h x m)
instance normalized_inverse_branch_add_1 [has_normalized_inverse_data S (ModularBranchData b u) i] [has_normalized_inverse_data S (ModularBranchData b v) j] : has_normalized_inverse_data S (ModularBranchData b fun x => u x + v x) (Nat.add 1 (Nat.add i j)) :=
  normalized_inverse_modular_branch (h := normalized_inverse_polynomial_add_1) fun _ => Nat.cast_add _ _
instance normalized_inverse_branch_mul_1 [has_normalized_inverse_data S (ModularBranchData b u) i] [has_normalized_inverse_data S (ModularBranchData b v) j] : has_normalized_inverse_data S (ModularBranchData b fun x => u x * v x) (Nat.add 1 (Nat.add i j)) :=
  normalized_inverse_modular_branch (h := normalized_inverse_polynomial_mul_1) fun _ => Nat.cast_mul _ _
instance normalized_inverse_branch_pow [has_normalized_inverse_data S (ModularBranchData b u) i] [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) j] : has_normalized_inverse_data S (ModularBranchData b fun x => u x ^ n) (Nat.add 1 (Nat.add i j)) :=
  normalized_inverse_modular_branch (h := normalized_inverse_polynomial_pow) fun _ => Nat.cast_pow _ _
instance inverse_data_branch_sub [has_normalized_inverse_data S (ModularBranchData b u) i] : has_normalized_inverse_data S (ModularBranchData b fun x => u x - v x) i := branch_normalized_inverse fun _ => Nat.sub_le _ _
instance inverse_data_branch_div [has_normalized_inverse_data S (ModularBranchData b u) i] : has_normalized_inverse_data S (ModularBranchData b fun x => u x / v x) i := branch_normalized_inverse fun _ => Nat.div_le_self _ _
instance inverse_data_branch_max [has_normalized_inverse_data S (ModularBranchData b fun x => u x + v x) i] : has_normalized_inverse_data S (ModularBranchData b fun x => max (u x) (v x)) i :=
  branch_normalized_inverse (v := fun x => u x + v x) fun _ => max_le le_self_add le_add_self
instance normalized_inverse_identity : has_normalized_inverse_data S (ModularBranchData (↑) fun X : ℕ => X) 2 := normalized_inverse_of_polynomial_bound fun X _ => (Nat.abs_cast X).le
instance inverse_data_natural_identity : has_normalized_inverse_data S (ModularBranchData power_growth_estimate_of_le_pow fun X : ℕ => X) 2 := normalized_inverse_of_polynomial_bound fun X _ => (Nat.abs_cast X).trans_le (le_add_of_nonneg_right zero_le_two)
instance normalized_inverse_modular_branch_1 [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] : has_normalized_inverse_data S (ModularBranchData b fun _ => n) i := normalized_inverse_const
instance inverse_data_power_growth {f : ℝ → ℝ} [has_normalized_inverse_data S (is_polynomial_map (fun x => x) f) i] : has_normalized_inverse_data S (bounded_predicate_family fun c => ∀ x : ℝ, 2 ≤ x → f x ≤ x ^ c) i :=
  eval_inclusion_eq_comp_map (T := is_polynomial_map (fun x => x) f) fun _ h _ m x l => (le_abs_self _).trans ((is_polynomial_map (fun x => x) f).mono h m x l)
instance inverse_data_identity : has_normalized_inverse_data S (is_polynomial_map (fun x => x) fun x : ℝ => x) 2 := normalized_inverse_of_polynomial_bound fun x m => (abs_of_nonneg (zero_le_two.trans m)).le
theorem normalized_inverse_congr [h : has_normalized_inverse_data S (is_polynomial_map b g) i] (e : ∀ x, f x = g x) : has_normalized_inverse_data S (is_polynomial_map b f) i := funext e ▸ h
instance inverse_data_neg [has_normalized_inverse_data S (is_polynomial_map b f) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => -f x) i := eval_inclusion_eq_comp_map (T := is_polynomial_map b f) fun _ h x m => (abs_neg _).trans_le (h x m)
instance inverse_data_sub [has_normalized_inverse_data S (is_polynomial_map b fun x => f x + -g x) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => f x - g x) i := normalized_inverse_congr fun _ => sub_eq_add_neg _ _
section
open Polynomial
variable {p q : ℝ[X]} {r s : ℕ[X]} {a : ℝ}
instance [has_normalized_inverse_data S (is_polynomial_map b fun x => p.eval (f x) + q.eval (f x)) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => (p + q).eval (f x)) i := normalized_inverse_congr fun _ => eval_add
instance [has_normalized_inverse_data S (is_polynomial_map b fun x => p.eval (f x) * q.eval (f x)) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => (p * q).eval (f x)) i := normalized_inverse_congr fun _ => eval_mul
instance [has_normalized_inverse_data S (is_polynomial_map b fun x => p.eval (f x) ^ n) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => (p ^ n).eval (f x)) i := normalized_inverse_congr fun _ => eval_pow _
instance [has_normalized_inverse_data S (is_polynomial_map b f) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => X.eval (f x)) i := normalized_inverse_congr fun _ => eval_X
instance [has_normalized_inverse_data S (WeightedIrreducibilityBounds a) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => (C a).eval (f x)) i := normalized_inverse_congr (h := normalized_inverse_const) fun _ => eval_C
instance : has_normalized_inverse_data S (is_polynomial_map b fun x => (1 : ℝ[X]).eval (f x)) 2 := normalized_inverse_congr (h := normalized_inverse_const) fun _ => eval_one
instance [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => (n : ℝ[X]).eval (f x)) i := normalized_inverse_congr (h := normalized_inverse_const) fun _ => eval_natCast
instance [n.AtLeastTwo] [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] : has_normalized_inverse_data S (is_polynomial_map b fun x => (OfNat.ofNat n : ℝ[X]).eval (f x)) i :=
  normalized_inverse_congr (g := fun _ => n) (h := normalized_inverse_const) fun _ => eval_natCast
instance [has_normalized_inverse_data S (ModularBranchData b fun x => r.eval (u x) + s.eval (u x)) i] : has_normalized_inverse_data S (ModularBranchData b fun x => (r + s).eval (u x)) i := branch_normalized_inverse fun _ => eval_add.le
instance [has_normalized_inverse_data S (ModularBranchData b fun x => r.eval (u x) * s.eval (u x)) i] : has_normalized_inverse_data S (ModularBranchData b fun x => (r * s).eval (u x)) i := branch_normalized_inverse fun _ => eval_mul.le
instance [has_normalized_inverse_data S (ModularBranchData b fun x => r.eval (u x) ^ n) i] : has_normalized_inverse_data S (ModularBranchData b fun x => (r ^ n).eval (u x)) i := branch_normalized_inverse fun _ => (eval_pow _).le
instance [has_normalized_inverse_data S (ModularBranchData b u) i] : has_normalized_inverse_data S (ModularBranchData b fun x => X.eval (u x)) i := branch_normalized_inverse fun _ => eval_X.le
instance [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] : has_normalized_inverse_data S (ModularBranchData b fun x => (C n).eval (u x)) i := branch_normalized_inverse (v := fun _ => n) fun _ => eval_C.le
instance : has_normalized_inverse_data S (ModularBranchData b fun x => (1 : ℕ[X]).eval (u x)) 2 := branch_normalized_inverse (v := fun _ => 1) fun _ => eval_one.le
instance [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] : has_normalized_inverse_data S (ModularBranchData b fun x => (n : ℕ[X]).eval (u x)) i := branch_normalized_inverse (v := fun _ => n) fun _ => eval_natCast.le
instance [n.AtLeastTwo] [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] : has_normalized_inverse_data S (ModularBranchData b fun x => (OfNat.ofNat n : ℕ[X]).eval (u x)) i :=
  branch_normalized_inverse (v := fun _ => n) fun _ => eval_natCast.le
end
instance iterated_finite_family_bound {g : ℕ → ℕ} {a : ℕ} [has_normalized_inverse_data S (ModularBranchData power_growth_estimate_of_le_pow g) i] [has_normalized_inverse_data S (WeightedIrreducibilityBounds (max n a)) j] :
    has_normalized_inverse_data S (WeightedIrreducibilityBounds (g^[n] a)) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  up (T := .reindex_bounded_family fun M => g^[n] a ≤ (M + 2) ^ (M + 2)) (fun _ ⟨_, l, h⟩ => le_trans h (by gcongr; omega)) (x := valuation_sum_mul_le_1 (T := ModularBranchData power_growth_estimate_of_le_pow g)
    (U := WeightedIrreducibilityBounds (max n a)) fun R h h' => ⟨_, le_rfl, by
      have k : ∀ m, g^[m] a + 2 ≤ (R + 2) ^ (R + 2) ^ m := fun m => by
        induction m with
        | zero => simpa using le_of_max_le_right h'
        | succ m k =>
          have : g (g^[m] a) ≤ (g^[m] a + 2) ^ R := by
            have := (le_abs_self (g _ : ℝ)).trans (h (g^[m] a) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
            rw [power_growth_estimate_of_le_pow] at this; exact_mod_cast this
          rw [Function.iterate_succ_apply', pow_succ _ m, pow_mul]
          refine le_trans ?_ (Nat.pow_le_pow_left k _)
          rw [pow_add]
          have := Nat.mul_le_mul_left ((g^[m] a + 2) ^ R) (Nat.pow_le_pow_left (Nat.le_add_left 2 (g^[m] a)) 2)
          have := Nat.one_le_pow R (g^[m] a + 2) (Nat.succ_pos _)
          omega
      exact le_self_add.trans ((k n).trans (add_two_pow_le_pow (by have := (exists_uniform_valuation_bound_of_is_algebraic R).2.2; omega) (add_two_pow_le_pow le_rfl (le_of_max_le_left h'))))⟩)
end has_normalized_inverse_data
def Int_100 (f : ℕ → ℕ) : Prop := determinant_product_equations (bounded_predicate_family fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c) 0 WeightedIrreducibilityBounds fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c
def projections_preserve_neg_eigenspace (f : ℕ → ℕ) : Prop := determinant_product_equations (bounded_predicate_family fun c => ∀ X, f X ≤ (X + 2) ^ c) 0 WeightedIrreducibilityBounds fun c => ∀ X, f X ≤ (X + 2) ^ c
namespace Int_100
variable {u v : ℕ → ℕ}
theorem const (n : ℕ) : Int_100 fun _ => n := annihilation_scalar_extension ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem analytic_at_matrix_of : Int_100 fun X => X := annihilation_scalar_extension ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul (h : Int_100 u) (h' : Int_100 v) : Int_100 fun X => u X * v X := let ⟨c, a⟩ := h.padic_complex_valuation_partial_deriv; let ⟨d, b⟩ := h'.padic_complex_valuation_partial_deriv
  annihilation_scalar_extension ⟨c + d, fun X l => pow_add X c d ▸ Nat.mul_le_mul (a X l) (b X l)⟩
theorem pow (n : ℕ) (h : Int_100 u) : Int_100 fun X => u X ^ n := let ⟨c, a⟩ := h.padic_complex_valuation_partial_deriv
  annihilation_scalar_extension ⟨c * n, fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (a X l) n⟩
theorem add (h : Int_100 u) (h' : Int_100 v) : Int_100 fun X => u X + v X := let ⟨c, a⟩ := h.padic_complex_valuation_partial_deriv; let ⟨d, b⟩ := h'.padic_complex_valuation_partial_deriv
  annihilation_scalar_extension ⟨c + d + 1, fun X l => by
    have a := (a X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have b := (b X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [pow_succ]; nlinarith⟩
end Int_100

end PolynomialMethods.FiniteVariableFamily
