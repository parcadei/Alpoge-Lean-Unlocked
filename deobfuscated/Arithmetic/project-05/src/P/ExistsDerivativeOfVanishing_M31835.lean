module

public import P.DyadicValuationEq_M62067

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
open Moc_101
variable {A B : Type} (F : Flat) {R : ℝ}

def endomorphism_base_change (Y : FiniteVariableFamily) : Moc_101 Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, wei_121 := Y.wei_121 }

def extend_valuation_transfer (e : Moc_101 A) (Y : FiniteVariableFamily) : Moc_101 A := (e.mul (endomorphism_base_change Y)).exi_108 (·, ())

theorem norm_sum_coprod (e : Moc_101 A) (Y : FiniteVariableFamily) (z) :
    (extend_valuation_transfer e Y).norm_sum_le_homogeneous_card z = e.norm_sum_le_homogeneous_card (fun l => z (.inl l)) + Y.norm_sum_le_homogeneous_card fun v => z (.inr v) := product_family_value e (endomorphism_base_change Y) z

theorem extend_valuation_transfer_up (e : Moc_101 A) (Y : FiniteVariableFamily) (c : ℝ) : (extend_valuation_transfer e Y).up c = extend_valuation_transfer (e.up c) Y :=
  congrArg (fun w => { extend_valuation_transfer e Y with wei_121 := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem extend_mul_right_related (e : Moc_101 A) (Y : FiniteVariableFamily) (f : Moc_101 B) : ((extend_valuation_transfer e Y).mul f).labelled_configuration_relation (extend_valuation_transfer (e.mul f) Y) := by
  refine labelled_configuration_relation.transfer_of_product_factorization (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((product_family_value ..).trans ((congrArg (· + _) (norm_sum_coprod ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((norm_sum_coprod ..).trans (congrArg (· + _) (product_family_value ..)))

theorem extend_mul_left_related (f : Moc_101 B) (e : Moc_101 A) (Y : FiniteVariableFamily) : (f.mul (extend_valuation_transfer e Y)).labelled_configuration_relation (extend_valuation_transfer (f.mul e) Y) := by
  refine labelled_configuration_relation.transfer_of_product_factorization (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((product_family_value ..).trans ((congrArg (_ + ·) (norm_sum_coprod ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((norm_sum_coprod ..).trans (congrArg (· + _) (product_family_value ..)))

theorem extend_valuation_transfer_congr {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') (Y : FiniteVariableFamily) : (extend_valuation_transfer e Y).labelled_configuration_relation (extend_valuation_transfer e' Y) :=
  (h.mul (labelled_configuration_relation.exists_root_reflection_matrix _)).exi_108 _

theorem shift_mul_matrix_relation (s : ℝ) (t : Moc_101 B) (Y : FiniteVariableFamily) (u : Moc_101 A) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s (extend_valuation_transfer t Y) u k).labelled_configuration_relation ((matrix_relation_of_modular_compatibility s t u k).mul (Y.shift !₂[0, s])) := by
  refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((sum_transfer_norm_eq_add ..).trans ((congrArg (· + _) (norm_sum_coprod ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((FiniteFamilies_4.product_family_value ..).trans (congrArg (· + _) (sum_transfer_norm_eq_add ..)))

theorem transfer_kernel_eq_indicator (ω : A) (z) : (finite_family_of_curried_bounds A).T ω z = exists_bounded_eliminant_of_invariant_family (z () = ω) := (ite_eq_indicator_mul 1).trans (mul_one _)

theorem curried_family_norm_eq_zero (z) : (finite_family_of_curried_bounds A).norm_sum_le_homogeneous_card z = 0 := (add_zero _).trans sum_const_zero

theorem tensor_identity_apply (s : ℝ) (τ : Moc_101 A) (z) : (matrix_relation_of_modular_compatibility s τ (finite_family_of_curried_bounds A) fun β α => exists_bounded_eliminant_of_invariant_family (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (sum_indicator_mul_eq β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (transfer_kernel_eq_indicator ..)).trans (mul_comm ..)).trans (sum_indicator_mul_eq ..)

theorem tensor_identity_compatibility (s : ℝ) (τ : Moc_101 A) :
    (τ.shift !₂[0, s]).Loc (extend_valuation_transfer (finite_family_of_curried_bounds A) (matrix_relation_of_modular_compatibility s τ (finite_family_of_curried_bounds A) fun β α => exists_bounded_eliminant_of_invariant_family (β = α))) := by
  refine Loc.transfer_of_finite_expansion (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => exists_bounded_eliminant_of_invariant_family ((x' (.inr (.inr ())) : A) = x' (.inl ())) * exists_bounded_eliminant_of_invariant_family ((fun l => x' (.inr (.inl l))) = x))
    (block_function_mul_mem (block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (block_kernel_compatible_forall (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (transfer_kernel_eq_indicator ω fun l => x (.inl l)) (tensor_identity_apply s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (sum_indicator_eq (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((indicator_and ..).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (sum_indicator_eq (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg exists_bounded_eliminant_of_invariant_family (propext Prod.ext_iff)).trans (indicator_and ..))
  · obtain rfl : p.2 = x := indicator_ne_zero_iff.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((norm_sum_coprod ..).trans ((congrArg₂ (· + ·) (curried_family_norm_eq_zero _) (sum_transfer_norm_eq_add ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (curried_family_norm_eq_zero _)).trans (add_zero _))

theorem trace_bound_shift_mul (s s' : ℝ) (t u : Moc_101 A) :
    (exi_114 (s + s') t u).labelled_configuration_relation ((exi_114 s (finite_family_of_curried_bounds A) u).mul ((exi_114 s' t (finite_family_of_curried_bounds A)).shift !₂[0, s])) := by
  have h₁ (k) : matrix_relation_of_modular_compatibility (s + s') t u k = matrix_relation_of_modular_compatibility s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (matrix_relation_of_modular_compatibility s t u k).reweight_variable_family y (matrix_relation_of_modular_compatibility s t u k).wt (matrix_relation_of_modular_compatibility s t u k).wei_121) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : FiniteVariableFamily) (c c' : ℝ) (p : double_block_equiv) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with wei_121 := w }) (add_add_add_comm ..)
  rw [dyadic_valuation_eq, dyadic_valuation_eq, dyadic_valuation_eq, h₁, h₂, add_mul, neg_add]
  exact ((pair_step_of_loc (tensor_identity_compatibility s' t) (Loc.exists_root_reflection_matrix u) _).prime_degree_bounds_map_cast_int_matrix.trans (shift_mul_matrix_relation ..)).up _

theorem exists_derivative_of_vanishing (τ : Moc_101 A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : FiniteVariableFamily, Y.T ≠ 0 ∧ Y.is_analytic_over_of_involution_preserving F = τ.local_exponent_sum_sub_correction F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.labelled_configuration_relation (extend_valuation_transfer (finite_family_of_curried_bounds A) Y) := by
  have h0 : (!₂[0, 0] : double_block_equiv) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (matrix_relation_of_modular_compatibility 0 τ (finite_family_of_curried_bounds A) fun β α => exists_bounded_eliminant_of_invariant_family (β = α)).T = 0
  ·
    have h_le_4907 (ω x) : τ.T ω x = 0 := (tensor_identity_apply 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover Unit τ.d).up (τ.local_exponent_sum_sub_correction F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.prime_degree_bounds_map_cast_int_matrix ⟨_, constant_mem_block_submonoid 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [FiniteVariableFamily.linear_forms_up, FiniteVariableFamily.support_integral_log_card]
    · simp [h_le_4907]
  · have e := tensor_identity_compatibility 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [Moc_101.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.prime_degree_bounds_map_cast_int_matrix fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [Moc_101.local_exponent_sum_sub_correction, dyadic_valuation_eq, FiniteVariableFamily.linear_forms_up, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
