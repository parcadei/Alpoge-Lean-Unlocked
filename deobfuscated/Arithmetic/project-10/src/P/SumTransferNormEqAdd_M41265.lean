module

public import P.ExistsMapOfAevalEqZeroIff_M00860

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem FiniteVariableFamily.up_apply (a : FiniteVariableFamily) (c : ℝ) (x) : (a.up c).norm_sum_le_homogeneous_card x = a.norm_sum_le_homogeneous_card x + c := (add_assoc _ _ _).symm

theorem FiniteVariableFamily.labelled_configuration_relation.up {a b : FiniteVariableFamily} (h : a.labelled_configuration_relation b) (c : ℝ) : (a.up c).labelled_configuration_relation (b.up c) :=
  Relation.ReflTransGen.lift (FiniteVariableFamily.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.up_apply c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.up_apply c x').symm)⟩) _ _ h

theorem FiniteVariableFamily.exponent_reweight_eq (G : ℝ) (a : FiniteVariableFamily) (wt : ∀ v, a.X v → ℝ) (wei_121 : ℝ) (h : ∀ x, (a.reweight_variable_family a.y wt wei_121).norm_sum_le_homogeneous_card x = a.norm_sum_le_homogeneous_card x) :
    (a.reweight_variable_family a.y wt wei_121).ex F G = a.ex F G :=
  FiniteVariableFamily.expectation_eq_of_mutual_relation F G
    (FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem FiniteVariableFamily.ex_shift_eq (G : ℝ) (a : FiniteVariableFamily) (c : double_block_equiv) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.shift_preserves_linear_forms F h c)).trans
      (ite_eq_right h).symm)

theorem FiniteVariableFamily.ex_transpose_of_compatible {F F' : Flat} (h : flat_compatible F F') (G : ℝ) (a : FiniteVariableFamily) : a.ex F' G = a.flat_condition_transpose.ex F G := by
  rw [FiniteVariableFamily.ex, FiniteVariableFamily.linear_forms_transpose_eq h]
  rfl

theorem FiniteVariableFamily.ex_eq_zero_of_parameter_zero (G : ℝ) {a : FiniteVariableFamily} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def Moc_101.shift (e : Moc_101 A) (p : double_block_equiv) : Moc_101 A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem Moc_101.Loc.shift {e e' : Moc_101 A} (h : e.Loc e') (p : double_block_equiv) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, local_coordinate_map_compatibility hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem sum_transfer_norm_eq_add (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (z) :
    (matrix_relation_of_modular_compatibility s t u k).norm_sum_le_homogeneous_card z = t.norm_sum_le_homogeneous_card (fun l => z (.inl l)) + u.norm_sum_le_homogeneous_card fun l => z (.inr l) := Moc_101.product_family_value t u z

private theorem shift_mul_evaluation_eq (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (z) :
    (matrix_relation_of_modular_compatibility s t u k).T z = (((t.shift !₂[0, s]).mul u).polynomial_expression_bound_map_of_monomials fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem pair_step_of_loc {s : ℝ} {t t' : Moc_101 B} {u u' : Moc_101 A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s t u k).SiegelGeneratorStep (matrix_relation_of_modular_compatibility s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').polynomial_expression_bound_map_of_monomials fun _ : Unit => Function.uncurry k
  exact FiniteVariableFamily.siegel_step_of_norm_le hK (fun x => (shift_mul_evaluation_eq s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (shift_mul_evaluation_eq s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((shift_mul_evaluation_eq s t' u' k x').symm.trans_ne h₀)

theorem modular_configuration_relation {s : ℝ} {t t' : Moc_101 B} {u u' : Moc_101 A} (h : t.labelled_configuration_relation t') (h' : u.labelled_configuration_relation u') (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s t u k).labelled_configuration_relation (matrix_relation_of_modular_compatibility s t' u' k) :=
  FiniteVariableFamily.labelled_configuration_relation.trans (Relation.ReflTransGen.lift (matrix_relation_of_modular_compatibility s · u k)
      (fun _ _ h => pair_step_of_loc (Moc_101.generator_step_iff.1 h).2 (Moc_101.Loc.exists_root_reflection_matrix u) k) _ _ h)
    (Relation.ReflTransGen.lift (matrix_relation_of_modular_compatibility s t' · k)
      (fun _ _ h => pair_step_of_loc (Moc_101.Loc.exists_root_reflection_matrix t') (Moc_101.generator_step_iff.1 h).2 k) _ _ h')

theorem transfer_matrix_comparison (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    matrix_relation_of_modular_compatibility s (t.exi_108 φ) (u.exi_108 ψ) k' = matrix_relation_of_modular_compatibility s t u k := by
  refine congrArg (matrix_relation_of_modular_compatibility s t u k).restrict_ultrascale (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem transfer_identity_kernel (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) :
    matrix_relation_of_modular_compatibility s t u k = matrix_relation_of_modular_compatibility s t (u.polynomial_expression_bound_map_of_monomials k) fun β β' => exists_bounded_eliminant_of_invariant_family (β = β') := by
  refine congrArg (matrix_relation_of_modular_compatibility s t u k).restrict_ultrascale (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_indicator_mul_eq β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem siegel_step_of_modular_compatibility {s : ℝ} (t : Moc_101 B) {u : Moc_101 A} {u' : Moc_101 A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.polynomial_expression_bound_map_of_monomials k).Loc (u'.polynomial_expression_bound_map_of_monomials k')) : (matrix_relation_of_modular_compatibility s t u k).SiegelGeneratorStep (matrix_relation_of_modular_compatibility s t u' k') := by
  rw [transfer_identity_kernel s t u, transfer_identity_kernel s t u']
  exact pair_step_of_loc (Moc_101.Loc.exists_root_reflection_matrix t) h _

theorem matrix_relation_shift_add (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (c c' : ℝ) :
    matrix_relation_of_modular_compatibility s (t.up c) (u.up c') k = (matrix_relation_of_modular_compatibility s t u k).up (c + c') :=
  congrArg ((matrix_relation_of_modular_compatibility s t u k).reweight_variable_family (matrix_relation_of_modular_compatibility s t u k).y (matrix_relation_of_modular_compatibility s t u k).wt) (add_add_add_comm ..)

theorem matrix_relation_scalar_compatible (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (c : ℚ) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s t u fun β α => c * k β α).labelled_configuration_relation (matrix_relation_of_modular_compatibility s t u k) := by
  refine (siegel_step_of_modular_compatibility t (Moc_101.Loc.block_function_transfer (e := u.polynomial_expression_bound_map_of_monomials fun β α => c * k β α) (e' := u.polynomial_expression_bound_map_of_monomials k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (constant_mem_block_submonoid c) (fun β x => ?_) fun _ _ _ => le_rfl)).prime_degree_bounds_map_cast_int_matrix
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem shifted_relation_transpose (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (p q : double_block_equiv)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((matrix_relation_of_modular_compatibility s t u k).shift p).labelled_configuration_relation ((matrix_relation_of_modular_compatibility (-s) u t fun α β => k β α).shift q) := by
  refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((sum_transfer_norm_eq_add s t u k z).trans (Eq.symm ((sum_transfer_norm_eq_add (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem matrix_pairing_swap (G s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s t u k).ex F G = (matrix_relation_of_modular_compatibility (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : double_block_equiv) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : double_block_equiv) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := shifted_relation_transpose (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← FiniteVariableFamily.ex_shift_eq F G _ 0, FiniteVariableFamily.expectation_eq_of_mutual_relation F G (shifted_relation_transpose s t u k _ _ h h') h₂, FiniteVariableFamily.ex_shift_eq]

theorem transpose_neg_scale (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s t u k).flat_condition_transpose = matrix_relation_of_modular_compatibility (-s) t.flat_condition_transpose u.flat_condition_transpose k := by
  refine congrArg (fun y => (matrix_relation_of_modular_compatibility s t u k).reweight_variable_family y (matrix_relation_of_modular_compatibility s t u k).wt (matrix_relation_of_modular_compatibility s t u k).wei_121) (funext ?_)
  rintro (l | l)
  · change dual_block (t.d l + !₂[0, s]) = dual_block (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [dual_block, add_comm]
  · rfl

end Ari_102.FiniteConfigurations
