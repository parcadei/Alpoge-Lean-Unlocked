module

public import P.ExistsBoundAfterMatrixMap_M03255
public import P.HomogeneousGradientEstimate_M92030
public import P.MatrixGroupDataComparison_M81776

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem tensor_product_transform_eq (t : Moc_101 B) (u : Moc_101 A) (t' : Moc_101 B') (u' : Moc_101 A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (matrix_relation_of_modular_compatibility s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem tensor_sum_eval_interleaved (t : Moc_101 B) (u : Moc_101 A) (t' : Moc_101 B') (u' : Moc_101 A') (K) (z) :
    (matrix_relation_of_modular_compatibility s (t.mul t') (u.mul u') K).norm_sum_le_homogeneous_card z =
      (t.norm_sum_le_homogeneous_card (fun l => z (.inl (.inl l))) + u.norm_sum_le_homogeneous_card fun l => z (.inr (.inl l))) +
        (t'.norm_sum_le_homogeneous_card (fun l => z (.inl (.inr l))) + u'.norm_sum_le_homogeneous_card fun l => z (.inr (.inr l))) :=
  (sum_transfer_norm_eq_add ..).trans ((congrArg₂ (· + ·) (Moc_101.product_family_value ..) (Moc_101.product_family_value ..)).trans (add_add_add_comm ..))

private theorem tensor_sum_eval_grouped (t : Moc_101 B) (u : Moc_101 A) (t' : Moc_101 B') (u' : Moc_101 A') (k k') (z) :
    ((matrix_relation_of_modular_compatibility s t u k).mul (matrix_relation_of_modular_compatibility s t' u' k')).norm_sum_le_homogeneous_card z =
      (t.norm_sum_le_homogeneous_card (fun l => z (.inl (.inl l))) + u.norm_sum_le_homogeneous_card fun l => z (.inl (.inr l))) +
        (t'.norm_sum_le_homogeneous_card (fun l => z (.inr (.inl l))) + u'.norm_sum_le_homogeneous_card fun l => z (.inr (.inr l))) :=
  (FiniteFamilies_4.product_family_value ..).trans (congrArg₂ (· + ·) (sum_transfer_norm_eq_add ..) (sum_transfer_norm_eq_add ..))

theorem matrix_relation_ex_mul (t : Moc_101 B) (u : Moc_101 A) (t' : Moc_101 B') (u' : Moc_101 A') (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (matrix_relation_of_modular_compatibility s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (matrix_relation_of_modular_compatibility s t u k).ex F G * (matrix_relation_of_modular_compatibility s t' u' k').ex F G := by
  rw [← FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero]
  refine FiniteVariableFamily.expectation_eq_of_mutual_relation F G ?_ ?_
  · refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact tensor_product_transform_eq s t u t' u' k k' z
    · rw [tensor_sum_eval_interleaved, tensor_sum_eval_grouped]
      rfl
  · refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((tensor_product_transform_eq ..).trans rfl)
    · rw [tensor_sum_eval_interleaved, tensor_sum_eval_grouped]
      rfl

theorem exp_neg_log_card_prod [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem trace_pairing_empty [IsEmpty A] (t u : Moc_101 A) : (exi_114 s t u).ex F G = 0 :=
  FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun _ => Fintype.sum_empty _)

theorem dyadic_valuation_eq (t u : Moc_101 A) :
    exi_114 s t u = (matrix_relation_of_modular_compatibility s t u fun β α => exists_bounded_eliminant_of_invariant_family (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem block_matrix_transfer_1 {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ) :
    homogeneous_zero_of_linear_tests s b a m = (matrix_relation_of_modular_compatibility s (Moc_101.eval_sum_elim_eq_algebra_map_mul b) (Moc_101.eval_sum_elim_eq_algebra_map_mul a) fun β α => exists_bounded_eliminant_of_invariant_family (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (matrix_relation_of_modular_compatibility s (Moc_101.eval_sum_elim_eq_algebra_map_mul b) (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k).up _) (funext₂ fun _ _ => ite_eq_indicator_mul _)

theorem trace_factor_mul (t u : Moc_101 A) (t' u' : Moc_101 B) :
    (exi_114 s (t.mul t') (u.mul u')).ex F G = (exi_114 s t u).ex F G * (exi_114 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [trace_pairing_empty, trace_pairing_empty, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [trace_pairing_empty, trace_pairing_empty F s G t', mul_zero]
  simp only [dyadic_valuation_eq, FiniteVariableFamily.ex_up_eq_int_cast, exp_neg_log_card_prod, Prod.ext_iff, indicator_and]
  rw [matrix_relation_ex_mul F s G t u t' u' (fun β α => exists_bounded_eliminant_of_invariant_family (β = α)) fun β α => exists_bounded_eliminant_of_invariant_family (β = α), mul_mul_mul_comm]

theorem exists_linear_projection_onto_coordinates (Y : P → FiniteVariableFamily) : (FiniteFamilies_4.wei_100 Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [FiniteVariableFamily.ex_eq_exp_of_ne_zero F G (FiniteFamilies_4.product_coordinate_ne_zero h), FiniteVariableFamily.ex_eq_exp_of_ne_zero F G (h _), FiniteFamilies_4.linear_forms_sum F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (not_not.1 hp))]
    exact FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, Moc_101 (ℬ p)) (u : ∀ p, Moc_101 (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem indexed_pairing_transform_eq (z) : (matrix_relation_of_modular_compatibility s (Moc_101.wei_100 t) (Moc_101.wei_100 u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem norm_sum_sigma_distrib (K) (z) : (matrix_relation_of_modular_compatibility s (Moc_101.wei_100 t) (Moc_101.wei_100 u) K).norm_sum_le_homogeneous_card z =
    ∑ p, ((t p).norm_sum_le_homogeneous_card (fun l => z (.inl ⟨p, l⟩)) + (u p).norm_sum_le_homogeneous_card fun l => z (.inr ⟨p, l⟩)) :=
  (sum_transfer_norm_eq_add ..).trans ((congrArg₂ (· + ·) (Moc_101.product_norm_sum ..) (Moc_101.product_norm_sum ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem norm_sum_sigma_sum (z) : (FiniteFamilies_4.wei_100 fun p => matrix_relation_of_modular_compatibility s (t p) (u p) (k p)).norm_sum_le_homogeneous_card z =
    ∑ p, ((t p).norm_sum_le_homogeneous_card (fun l => z ⟨p, .inl l⟩) + (u p).norm_sum_le_homogeneous_card fun l => z ⟨p, .inr l⟩) :=
  (FiniteFamilies_4.product_norm_sum ..).trans (sum_congr rfl fun _ _ => sum_transfer_norm_eq_add ..)

theorem matrix_relation_ex_pi : (matrix_relation_of_modular_compatibility s (Moc_101.wei_100 t) (Moc_101.wei_100 u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (matrix_relation_of_modular_compatibility s (t p) (u p) (k p)).ex F G := by
  rw [← exists_linear_projection_onto_coordinates]
  refine FiniteVariableFamily.expectation_eq_of_mutual_relation F G ?_ ?_
  · refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact indexed_pairing_transform_eq s t u k z
    · rw [norm_sum_sigma_distrib, norm_sum_sigma_sum]
      rfl
  · refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((indexed_pairing_transform_eq ..).trans rfl)
    · rw [norm_sum_sigma_distrib, norm_sum_sigma_sum]
      rfl

theorem exp_neg_log_card_pi (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem trace_bound_product_formula (t u : ∀ p, Moc_101 (𝒜 p)) :
    (exi_114 s (Moc_101.wei_100 t) (Moc_101.wei_100 u)).ex F G = ∏ p, (exi_114 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [dyadic_valuation_eq, FiniteVariableFamily.ex_up_eq_int_cast, exp_neg_log_card_pi s G h, funext_iff, forall_indicator_eq_prod, prod_mul_distrib]
    rw [matrix_relation_ex_pi F s G t u fun _ β α => exists_bounded_eliminant_of_invariant_family (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [trace_pairing_empty, prod_eq_zero (mem_univ p) (trace_pairing_empty ..)]

end Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
