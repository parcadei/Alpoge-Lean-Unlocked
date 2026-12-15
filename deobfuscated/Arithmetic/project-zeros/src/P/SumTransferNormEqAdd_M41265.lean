module

public import P.ExistsMapOfAevalEqZeroIff_M00860

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem FiniteVariableFamily.up_apply (a : FiniteVariableFamily) (c : ℝ) (x) : (a.up c).norm_sum_le_homogeneous_card x = a.norm_sum_le_homogeneous_card x + c := by
  exact (add_assoc _ _ _).symm

theorem FiniteVariableFamily.labelled_configuration_relation.up {a b : FiniteVariableFamily} (h : a.labelled_configuration_relation b) (c : ℝ) : (a.up c).labelled_configuration_relation (b.up c) :=
  Relation.ReflTransGen.lift (fun a : FiniteVariableFamily => a.up c)
    (fun _ _ ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h0 hz => by
      rw [FiniteVariableFamily.up_apply, FiniteVariableFamily.up_apply]; linarith [hw x x' h0 hz]⟩) _ _ h

theorem FiniteVariableFamily.exponent_reweight_eq (G : ℝ) (a : FiniteVariableFamily) (wt : ∀ v, a.X v → ℝ) (wei_121 : ℝ)
    (h : ∀ x, (a.reweight_variable_family a.y wt wei_121).norm_sum_le_homogeneous_card x = a.norm_sum_le_homogeneous_card x) : (a.reweight_variable_family a.y wt wei_121).ex F G = a.ex F G :=
  expectation_eq_of_mutual_relation F G
    (labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [reweight_variable_family])
      fun x _ => (h x).le)
    (labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [reweight_variable_family])
      fun x _ => (h x).ge)

theorem FiniteVariableFamily.ex_shift_eq (G : ℝ) (a : FiniteVariableFamily) (c : double_block_equiv) : (a.shift c).ex F G = a.ex F G := by
  show (if a.T = 0 then _ else _) = _; unfold ex; split_ifs with h; rfl; rw [shift_preserves_linear_forms F a h]

theorem FiniteVariableFamily.ex_transpose_of_compatible {F F' : Flat} (h : flat_compatible F F') (G : ℝ) (a : FiniteVariableFamily) :
    a.ex F' G = a.flat_condition_transpose.ex F G := by
  unfold ex; show _ = if a.T = 0 then _ else _; split_ifs; rfl; rw [linear_forms_transpose_eq h a]

theorem FiniteVariableFamily.ex_eq_zero_of_parameter_zero (G : ℝ) {a : FiniteVariableFamily} (h : a.T = 0) : a.ex F G = 0 :=
  ex_eq_zero_of_scale_eq_zero F G h

def Moc_101.shift (e : Moc_101 A) (p : double_block_equiv) : Moc_101 A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem Moc_101.Loc.shift {e e' : Moc_101 A} (h : e.Loc e') (p : double_block_equiv) : (e.shift p).Loc (e'.shift p) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  exact ⟨K, local_coordinate_map_compatibility hK (· + p) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT, hw⟩

theorem sum_transfer_norm_eq_add (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (z) :
    (matrix_relation_of_modular_compatibility s t u k).norm_sum_le_homogeneous_card z = t.norm_sum_le_homogeneous_card (fun l => z (.inl l)) + u.norm_sum_le_homogeneous_card fun l => z (.inr l) :=
  Moc_101.product_family_value t u z

private theorem shift_mul_evaluation_eq (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (z) :
    (matrix_relation_of_modular_compatibility s t u k).T z =
      (((t.shift !₂[0, s]).mul u).polynomial_expression_bound_map_of_monomials fun _ : Unit => Function.uncurry k).T () z := by
  simp only [matrix_relation_of_modular_compatibility, Moc_101.polynomial_expression_bound_map_of_monomials, Moc_101.mul, Moc_101.shift, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    mul_assoc]

theorem pair_step_of_loc {s : ℝ} {t t' : Moc_101 B} {u u' : Moc_101 A} (h : t.Loc t') (h' : u.Loc u')
    (k : B → A → ℚ) : (matrix_relation_of_modular_compatibility s t u k).SiegelGeneratorStep (matrix_relation_of_modular_compatibility s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').polynomial_expression_bound_map_of_monomials fun _ : Unit => Function.uncurry k
  exact FiniteVariableFamily.siegel_step_of_norm_le hK (fun x => by simp only [shift_mul_evaluation_eq]; exact hT () x)
    fun x x' h0 => hw () x x' (by simpa only [shift_mul_evaluation_eq] using h0)

theorem modular_configuration_relation {s : ℝ} {t t' : Moc_101 B} {u u' : Moc_101 A} (h : t.labelled_configuration_relation t') (h' : u.labelled_configuration_relation u')
    (k : B → A → ℚ) : (matrix_relation_of_modular_compatibility s t u k).labelled_configuration_relation (matrix_relation_of_modular_compatibility s t' u' k) :=
  (Relation.ReflTransGen.lift (matrix_relation_of_modular_compatibility s · u k)
    (fun _ _ hs => pair_step_of_loc (Moc_101.generator_step_iff.1 hs).2 (.exists_root_reflection_matrix u) k) _ _ h).trans
  (Relation.ReflTransGen.lift (matrix_relation_of_modular_compatibility s t' · k)
    (fun _ _ hs => pair_step_of_loc (.exists_root_reflection_matrix t') (Moc_101.generator_step_iff.1 hs).2 k) _ _ h')

theorem transfer_matrix_comparison (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (φ : B' → B) (ψ : A' → A)
    {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    matrix_relation_of_modular_compatibility s (t.exi_108 φ) (u.exi_108 ψ) k' = matrix_relation_of_modular_compatibility s t u k := by
  show (matrix_relation_of_modular_compatibility s t u k).restrict_ultrascale _ = (matrix_relation_of_modular_compatibility s t u k).restrict_ultrascale (matrix_relation_of_modular_compatibility s t u k).T
  congr 1; funext z
  simpa only [matrix_relation_of_modular_compatibility, Moc_101.exi_108, mul_assoc] using
    h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem transfer_identity_kernel (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) :
    matrix_relation_of_modular_compatibility s t u k = matrix_relation_of_modular_compatibility s t (u.polynomial_expression_bound_map_of_monomials k) fun β β' => exists_bounded_eliminant_of_invariant_family (β = β') := by
  show (matrix_relation_of_modular_compatibility s t u k).restrict_ultrascale (matrix_relation_of_modular_compatibility s t u k).T = (matrix_relation_of_modular_compatibility s t u k).restrict_ultrascale _
  congr 1; funext z
  simp only [matrix_relation_of_modular_compatibility, Moc_101.polynomial_expression_bound_map_of_monomials, mul_assoc, sum_indicator_mul_eq]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem siegel_step_of_modular_compatibility {s : ℝ} (t : Moc_101 B) {u : Moc_101 A} {u' : Moc_101 A'} {k : B → A → ℚ}
    {k' : B → A' → ℚ} (h : (u.polynomial_expression_bound_map_of_monomials k).Loc (u'.polynomial_expression_bound_map_of_monomials k')) : (matrix_relation_of_modular_compatibility s t u k).SiegelGeneratorStep (matrix_relation_of_modular_compatibility s t u' k') := by
  rw [transfer_identity_kernel s t u k, transfer_identity_kernel s t u' k']; exact pair_step_of_loc (.exists_root_reflection_matrix t) h _

theorem matrix_relation_shift_add (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (c c' : ℝ) :
    matrix_relation_of_modular_compatibility s (t.up c) (u.up c') k = (matrix_relation_of_modular_compatibility s t u k).up (c + c') := by
  simp only [matrix_relation_of_modular_compatibility, Moc_101.up, FiniteVariableFamily.up]; congr 1; ring

theorem matrix_relation_scalar_compatible (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (c : ℚ) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s t u fun β α => c * k β α).labelled_configuration_relation (matrix_relation_of_modular_compatibility s t u k) :=
  FiniteVariableFamily.SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix <| siegel_step_of_modular_compatibility t <| Moc_101.Loc.block_function_transfer id (fun l _ _ hx => hx l rfl) (fun _ => c)
    (constant_mem_block_submonoid c) (fun _ _ => by simp only [Moc_101.polynomial_expression_bound_map_of_monomials, Finset.mul_sum, mul_assoc, id])
    fun _ _ _ => le_rfl

private theorem shifted_relation_transpose (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (p q : double_block_equiv)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((matrix_relation_of_modular_compatibility s t u k).shift p).labelled_configuration_relation ((matrix_relation_of_modular_compatibility (-s) u t fun α β => k β α).shift q) := by
  refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization Sum.swap (fun v => ?_) (fun _ _ => 1)
    (fun | .inl _, x => x | .inr _, x => x) (fun z => ?_) fun z _ => ?_
  · rcases v with l | l
    · simp [FiniteVariableFamily.shift, FiniteVariableFamily.reweight_variable_family, matrix_relation_of_modular_compatibility, h', add_assoc]
    · simp [FiniteVariableFamily.shift, FiniteVariableFamily.reweight_variable_family, matrix_relation_of_modular_compatibility, ← h, add_assoc]
  · rw [prod_const_one, one_mul]; dsimp only [FiniteVariableFamily.shift, FiniteVariableFamily.reweight_variable_family, matrix_relation_of_modular_compatibility, Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine le_of_eq (Eq.trans ?_ (sum_transfer_norm_eq_add (-s) u t (fun α β => k β α) _).symm)
    exact (sum_transfer_norm_eq_add s t u k z).trans (add_comm _ _)

theorem matrix_pairing_swap (G s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s t u k).ex F G = (matrix_relation_of_modular_compatibility (-s) u t fun α β => k β α).ex F G := by
  have h₁ := shifted_relation_transpose s t u k 0 !₂[0, s] (by simp) (by ext i; fin_cases i <;> simp)
  have h₂ := shifted_relation_transpose (-s) u t (fun α β => k β α) !₂[0, s] 0
    (by ext i; fin_cases i <;> simp) (by simp)
  rw [neg_neg] at h₂
  rw [← FiniteVariableFamily.ex_shift_eq F G (matrix_relation_of_modular_compatibility s t u k) 0,
    ← FiniteVariableFamily.ex_shift_eq F G (matrix_relation_of_modular_compatibility (-s) u t fun α β => k β α) !₂[0, s]]
  exact FiniteVariableFamily.expectation_eq_of_mutual_relation F G h₁ h₂

theorem transpose_neg_scale (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s t u k).flat_condition_transpose = matrix_relation_of_modular_compatibility (-s) t.flat_condition_transpose u.flat_condition_transpose k := by
  simp only [FiniteVariableFamily.flat_condition_transpose, FiniteVariableFamily.reweight_variable_family, matrix_relation_of_modular_compatibility, Moc_101.flat_condition_transpose]; congr 1; funext v
  rcases v with l | l <;> simp [dual_block]
  ext i; fin_cases i <;> simp [add_comm]

end Ari_102.FiniteConfigurations
