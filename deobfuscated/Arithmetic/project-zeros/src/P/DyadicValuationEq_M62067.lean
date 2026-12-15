module

public import P.ExistsBoundAfterMatrixMap_M03255
public import P.HomogeneousGradientEstimate_M92030
public import P.MatrixGroupDataComparison_M81776

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P]
  (F : Flat) (s G : ℝ)

private theorem tensor_product_transform_eq (t : Moc_101 B) (u : Moc_101 A) (t' : Moc_101 B') (u' : Moc_101 A')
    (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (matrix_relation_of_modular_compatibility s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) *
          u'.T α fun l => z (.inr (.inr l)) := by
  simp only [matrix_relation_of_modular_compatibility, Moc_101.mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem matrix_relation_ex_mul (t : Moc_101 B) (u : Moc_101 A) (t' : Moc_101 B') (u' : Moc_101 A') (k : B → A → ℚ)
    (k' : B' → A' → ℚ) :
    (matrix_relation_of_modular_compatibility s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (matrix_relation_of_modular_compatibility s t u k).ex F G * (matrix_relation_of_modular_compatibility s t' u' k').ex F G := by
  rw [← FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero F]
  refine FiniteVariableFamily.expectation_eq_of_mutual_relation F G ?_ ?_ <;>
    refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr))
      (by rintro ((_ | _) | (_ | _)) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with (_ | _) | (_ | _) <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact tensor_product_transform_eq ..
    | exact Eq.symm (tensor_product_transform_eq s t u t' u' k k' _)
    | (erw [FiniteFamilies_4.product_family_value, sum_transfer_norm_eq_add, sum_transfer_norm_eq_add, sum_transfer_norm_eq_add, Moc_101.product_family_value, Moc_101.product_family_value]
       exact add_add_add_comm ..)

theorem exp_neg_log_card_prod [Nonempty A] [Nonempty B] :
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) *
      Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [← Real.exp_add, Fintype.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  congr 1
  ring

theorem trace_pairing_empty [IsEmpty A] (t u : Moc_101 A) : (exi_114 s t u).ex F G = 0 :=
  FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun _ => Fintype.sum_empty _)

theorem dyadic_valuation_eq (t u : Moc_101 A) :
    exi_114 s t u = (matrix_relation_of_modular_compatibility s t u fun β α => exists_bounded_eliminant_of_invariant_family (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem block_matrix_transfer_1 {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Moc_101 A) (a : ι → Moc_101 A)
    (m : Matrix κ ι ℚ) :
    homogeneous_zero_of_linear_tests s b a m = (matrix_relation_of_modular_compatibility s (Moc_101.eval_sum_elim_eq_algebra_map_mul b) (Moc_101.eval_sum_elim_eq_algebra_map_mul a) fun β α => exists_bounded_eliminant_of_invariant_family (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (matrix_relation_of_modular_compatibility s (Moc_101.eval_sum_elim_eq_algebra_map_mul b) (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k).up (-(s * Real.log (Fintype.card A))))
    (funext fun _ => funext fun _ => ite_eq_indicator_mul _)

theorem trace_factor_mul (t u : Moc_101 A) (t' u' : Moc_101 B) :
    (exi_114 s (t.mul t') (u.mul u')).ex F G = (exi_114 s t u).ex F G * (exi_114 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [trace_pairing_empty F s G, trace_pairing_empty F s G t u, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [trace_pairing_empty F s G, trace_pairing_empty F s G t' u', mul_zero]
  have hk : (fun β α : A × B => exists_bounded_eliminant_of_invariant_family (β = α)) = fun β α => exists_bounded_eliminant_of_invariant_family (β.1 = α.1) * exists_bounded_eliminant_of_invariant_family (β.2 = α.2) :=
    funext fun _ => funext fun _ => (congrArg exists_bounded_eliminant_of_invariant_family (propext Prod.ext_iff)).trans (indicator_and _ _)
  rw [dyadic_valuation_eq, dyadic_valuation_eq, dyadic_valuation_eq, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, hk,
    matrix_relation_ex_mul F s G t u t' u' (fun β α => exists_bounded_eliminant_of_invariant_family (β = α)) fun β α => exists_bounded_eliminant_of_invariant_family (β = α), exp_neg_log_card_prod]
  ring

theorem exists_linear_projection_onto_coordinates (Y : P → FiniteVariableFamily) : (FiniteFamilies_4.wei_100 Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · rw [FiniteVariableFamily.ex_eq_exp_of_ne_zero F G (FiniteFamilies_4.product_coordinate_ne_zero h), FiniteFamilies_4.linear_forms_sum F Y h,
      Finset.sum_div, Real.exp_sum]
    exact prod_congr rfl fun p _ => (FiniteVariableFamily.ex_eq_exp_of_ne_zero F G (h p)).symm
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    rw [FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun hp _)),
      prod_eq_zero (mem_univ p) (FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G hp)]

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, Moc_101 (ℬ p)) (u : ∀ p, Moc_101 (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem indexed_pairing_transform_eq (z) :
    (matrix_relation_of_modular_compatibility s (Moc_101.wei_100 t) (Moc_101.wei_100 u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) *
      (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  simp only [matrix_relation_of_modular_compatibility, Moc_101.wei_100]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]

private theorem norm_sum_sigma_distrib (K) (z) : (matrix_relation_of_modular_compatibility s (Moc_101.wei_100 t) (Moc_101.wei_100 u) K).norm_sum_le_homogeneous_card z =
    ∑ p, ((t p).norm_sum_le_homogeneous_card (fun l => z (.inl ⟨p, l⟩)) + (u p).norm_sum_le_homogeneous_card fun l => z (.inr ⟨p, l⟩)) :=
  (sum_transfer_norm_eq_add ..).trans <|
    (congrArg₂ (· + ·) (Moc_101.product_norm_sum ..) (Moc_101.product_norm_sum ..)).trans sum_add_distrib.symm

private theorem norm_sum_sigma_sum (z) : (FiniteFamilies_4.wei_100 fun p => matrix_relation_of_modular_compatibility s (t p) (u p) (k p)).norm_sum_le_homogeneous_card z =
    ∑ p, ((t p).norm_sum_le_homogeneous_card (fun l => z ⟨p, .inl l⟩) + (u p).norm_sum_le_homogeneous_card fun l => z ⟨p, .inr l⟩) :=
  (FiniteFamilies_4.product_norm_sum ..).trans (sum_congr rfl fun _ _ => sum_transfer_norm_eq_add ..)

theorem matrix_relation_ex_pi : (matrix_relation_of_modular_compatibility s (Moc_101.wei_100 t) (Moc_101.wei_100 u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (matrix_relation_of_modular_compatibility s (t p) (u p) (k p)).ex F G := by
  rw [← exists_linear_projection_onto_coordinates]
  refine FiniteVariableFamily.expectation_eq_of_mutual_relation F G
    (FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (fun v => v.2.map (Sigma.mk v.1) (Sigma.mk v.1) :
        (Σ p, (t p).L ⊕ (u p).L) → (Σ p, (t p).L) ⊕ (Σ p, (u p).L))
      (by rintro ⟨_, _ | _⟩ <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _ | _⟩ <;> exact x) (fun z => ?_) fun z _ => le_of_eq ?_)
    (FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (Sum.elim (fun v => ⟨v.1, .inl v.2⟩) fun v => ⟨v.1, .inr v.2⟩ :
        (Σ p, (t p).L) ⊕ (Σ p, (u p).L) → Σ p, (t p).L ⊕ (u p).L)
      (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_)
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact indexed_pairing_transform_eq ..
    | exact Eq.symm (indexed_pairing_transform_eq s t u k _)
    | (simp only [norm_sum_sigma_distrib, norm_sum_sigma_sum] <;> rfl)

theorem exp_neg_log_card_pi (h : ∀ p, Nonempty (𝒜 p)) :
    Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod,
    Real.log_prod fun p _ => Nat.cast_ne_zero.2 (@Fintype.card_ne_zero _ _ (h p)),
    ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem trace_bound_product_formula (t u : ∀ p, Moc_101 (𝒜 p)) :
    (exi_114 s (Moc_101.wei_100 t) (Moc_101.wei_100 u)).ex F G = ∏ p, (exi_114 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · have hk : (fun β α : (∀ p, 𝒜 p) => exists_bounded_eliminant_of_invariant_family (β = α)) = fun β α => ∏ p, exists_bounded_eliminant_of_invariant_family (β p = α p) :=
      funext fun _ => funext fun _ => (congrArg exists_bounded_eliminant_of_invariant_family (propext funext_iff)).trans (forall_indicator_eq_prod _)
    rw [dyadic_valuation_eq, FiniteVariableFamily.ex_up_eq_int_cast, hk, matrix_relation_ex_pi F s G t u fun p β α => exists_bounded_eliminant_of_invariant_family (β = α),
      exp_neg_log_card_pi s G h, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [dyadic_valuation_eq, FiniteVariableFamily.ex_up_eq_int_cast]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have : IsEmpty (𝒜 p) := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := isEmpty_pi.2 ⟨p, this⟩
    rw [trace_pairing_empty F s G,
      prod_eq_zero (mem_univ p) (trace_pairing_empty F s G (t p) (u p))]

end Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
