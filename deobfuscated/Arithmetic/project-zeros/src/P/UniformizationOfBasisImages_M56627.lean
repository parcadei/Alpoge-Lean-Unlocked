module

public import P.MarkedResidueTransform_M22682
public import P.ExistsIterateCloseToConstant_M47972
public import P.LocalComponentLifting_M51577
public import P.IndependentShiftEstimate_M23879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Pair

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem finite_union_le_sum {ι : Type} (s : Finset ι) (B : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i ∈ s, B i o) ≤ ∑ i ∈ s, thi_100 (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    exact le_of_eq (FiniteMeasureModels.measure_eq_zero_of_forall_not fun _ h => h)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ResidueSums.measure_le_add_of_cover (B := B a) (C := fun o => ∃ i ∈ s, B i o) ?_).trans (add_le_add le_rfl ih)
    intro o h1 h2 h3
    obtain ⟨i, hi, hb⟩ := h3
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1 hb
    · exact h2 ⟨i, hi, hb⟩

theorem residue_value_ne_base {m : ℕ} [NeZero m] (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A : characteristic_locus → ∀ α, ZMod (Q α))
    (h_loc_12507 : siegel_uniformization_1 (exi_114 X A)) (E : characteristic_locus → Φ × Fin (r + 1) → ZMod m) (hE : siegel_uniformization_1 E) {t : ℝ}
    (h_loc_16937 : ∀ α, thi_100 (fun o => E o α ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o' => X o' α) o) ≤ t) :
    ∃ E₁ : characteristic_locus → Φ × Fin (r + 1) → ZMod m, siegel_uniformization_1 (exi_114 E₁ A) ∧
      (∀ α, thi_100 (fun o => E₁ o α ≠ E o α) ≤ 2 * Fintype.card (Φ × Fin (r + 1)) * t) ∧
      ∀ α, thi_100 (fun o => E₁ o α ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o' => X o' α) o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
  classical
  obtain ⟨-, hA, h_arg_4935⟩ := uniform_pair_iff.1 h_loc_12507
  set V : characteristic_locus → Φ × Fin (r + 1) → ZMod m := fun o α => derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o' => X o' α) o with h_arg_13208
  have hV : observable_relation V X := fun ω ω' h => by
    funext α
    simp only [h_arg_13208, derivation_residue_set, exists_uniform_adjoint_residual_bound, h]
  obtain ⟨E₁, h_loc_9427, hind, hpr⟩ := ModularMeasure_3.exists_independent_uniform_coupling h_arg_4935 hV hE
  have h_loc_14311 : Indep E₁ A := ResidueSums.indep_of_observable_left hind (FiniteMeasureModels.observable_relation_prime_power_zero_one E₁ X)
  have hunion : thi_100 (fun o => E o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
    calc thi_100 (fun o => E o ≠ V o) ≤ thi_100 (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ V o α) :=
          ResidueSums.event_functional_mono fun o h => by
            by_contra hc
            push Not at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), thi_100 (fun o => E o α ≠ V o α) := finite_union_le_sum _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), t := Finset.sum_le_sum fun α _ => h_loc_16937 α
      _ = Fintype.card (Φ × Fin (r + 1)) * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : thi_100 (fun o => E₁ o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := hpr.trans hunion
  refine ⟨E₁, uniform_pair_iff.2 ⟨h_loc_9427, hA, h_loc_14311⟩, fun α => ?_, fun α => ?_⟩
  · refine (ResidueSums.measure_le_add_of_cover (B := fun o => E₁ o ≠ V o) (C := fun o => E o ≠ V o) ?_).trans ?_
    · intro o hb hc ha
      push Not at hb hc
      exact ha (by rw [hb, hc])
    · linarith
  · refine le_trans (ResidueSums.event_functional_mono (B := fun o => E₁ o ≠ V o) fun o h h' => h ?_) h1
    rw [h']

private theorem det_elementary_matrix_1 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (scalar_step_matrix r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [scalar_step_matrix]
  · intro i j hij
    simp [scalar_step_matrix, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]

private theorem power_series_lift_injective {R : Type*} [CommRing R] {r : ℕ} (s : R) :
    Function.Injective (exists_unique_power_series_lift (r := r) s) := by
  intro x y h
  have hu : IsUnit (scalar_step_matrix r s).det := by rw [det_elementary_matrix_1]; exact isUnit_one
  have h' := congrArg (fun z => ((scalar_step_matrix r s)⁻¹).mulVec z) h
  simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h'
  exact h'

omit [Fintype Φ] [DecidableEq Φ] in
private theorem marked_fiber_transform_injective {m : ℕ} (v : marked_geometric_fiber) :
    Function.Injective (marked_residue_transform (Φ := Φ) (r := r) (m := m) v) := by
  intro x y h
  funext p
  cases v with
  | none =>
    have h1 := congrFun h (p.1, Fin.rev p.2)
    simpa [marked_residue_transform] using h1
  | some u =>
    have hφ : (fun l => x (p.1, l)) = fun l => y (p.1, l) := by
      apply power_series_lift_injective (u : ZMod m)
      funext i
      exact congrFun h (p.1, i)
    exact congrFun hφ p.2

private def swap_index_equiv (m : ℕ) [NeZero m] (v : marked_geometric_fiber) :
    (Φ × Fin (r + 1) → ZMod m) ≃ (Φ × Fin (r + 1) → ZMod m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (marked_fiber_transform_injective v))

theorem uniformization_of_basis_images {m : ℕ} [NeZero m] (v : marked_geometric_fiber) {Γ : Type} [Fintype Γ]
    {E₁ : characteristic_locus → Φ × Fin (r + 1) → ZMod m} {Z : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E₁ Z)) :
    siegel_uniformization_1 (exi_114 (fun o => marked_residue_transform v (E₁ o)) Z) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h ((swap_index_equiv (Φ := Φ) (r := r) m v).prodCongr (Equiv.refl Γ))

private def complement_index_equiv (m : ℕ) :
    ((Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α))) ≃ (∀ α : Φ × Fin (r + 1), ZMod m × ZMod (Q α)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem siegel_uniformization_trace_family {m : ℕ} [NeZero m] {F : characteristic_locus → Φ × Fin (r + 1) → ZMod m} {A : characteristic_locus → ∀ α, ZMod (Q α)}
    (h : siegel_uniformization_1 (exi_114 F A)) :
    joint_observable_condition (fun α => exi_114 (fun o => F o α) (fun o => A o α)) ∧
      ∀ α, siegel_uniformization_1 (exi_114 (fun o => F o α) (fun o => A o α)) := by
  have hu := FiniteMeasureModels.siegel_uniformization_comp_equiv h (complement_index_equiv (Q := Q) m)
  have h2 := (joint_iff_marginals_and_independence (E := fun α o => (F o α, A o α))).1 hu
  exact ⟨h2.2, h2.1⟩

omit [Fintype Φ] [DecidableEq Φ] in
private theorem fiber_transform_congr {m : ℕ} (v : marked_geometric_fiber) {e e' : Φ × Fin (r + 1) → ZMod m} (α : Φ × Fin (r + 1))
    (h : ∀ l, e (α.1, l) = e' (α.1, l)) : marked_residue_transform v e α = marked_residue_transform v e' α := by
  cases v with
  | none => exact h _
  | some u =>
    show exists_unique_power_series_lift (u : ZMod m) (fun l => e (α.1, l)) α.2 = exists_unique_power_series_lift (u : ZMod m) (fun l => e' (α.1, l)) α.2
    congr 1
    funext l
    exact h l

private theorem power_series_lift_int_cast {m : ℕ} (u : ℤ) (x : Fin (r + 1) → ℤ) (i : Fin (r + 1)) :
    ((exists_unique_power_series_lift u x i : ℤ) : ZMod m) = exists_unique_power_series_lift (u : ZMod m) (fun l => (x l : ZMod m)) i := by
  simp only [exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix]
  push_cast
  rfl

omit [Fintype Φ] [DecidableEq Φ] in
private theorem fiber_transform_mod_cast {m : ℕ} (v : marked_geometric_fiber) (x : Φ × Fin (r + 1) → ℤ) (α : Φ × Fin (r + 1)) :
    marked_residue_transform v (fun β => (x β : ZMod m)) α = ((fiber_weight_transform v x α : ℤ) : ZMod m) := by
  cases v with
  | none => rfl
  | some u => exact (power_series_lift_int_cast u (fun l => x (α.1, l)) α.2).symm

private theorem choose_mul_two_pow_le_three_pow (l i : ℕ) : l.choose i * 2 ^ (l - i) ≤ 3 ^ l := by
  rcases le_or_gt i l with h | h
  · have e := add_pow (2 : ℕ) 1 l
    rw [show (2 : ℕ) + 1 = 3 by norm_num] at e
    rw [e]
    have hk : l - i ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Nat.zero_le _) hk)
    rw [one_pow, mul_one, Nat.choose_symm h, mul_comm, Nat.cast_id]
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    exact Nat.zero_le _

omit [Fintype Φ] [DecidableEq Φ] in
private theorem abs_fiber_weight_transform_le (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2) {q₀ : ℝ}
    (x : Φ × Fin (r + 1) → ℤ) (hx0 : ∀ β, 0 ≤ x β) (hx : ∀ β, (x β : ℝ) ≤ q₀) (α : Φ × Fin (r + 1)) :
    |(fiber_weight_transform v x α : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := by
  have hq₀ : 0 ≤ q₀ := le_trans (by exact_mod_cast hx0 α) (hx α)
  have h3 : (1 : ℝ) ≤ (r + 1) * 3 ^ r := by
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  cases v with
  | none =>
    show |((x (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ _
    rw [abs_of_nonneg (by exact_mod_cast hx0 _)]
    nlinarith [hx (α.1, Fin.rev α.2)]
  | some u =>
    have hu := wed_100 u rfl
    show |((exists_unique_power_series_lift u (fun l => x (α.1, l)) α.2 : ℤ) : ℝ)| ≤ _
    simp only [exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_loc_5629 : ∀ l : Fin (r + 1),
        |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)| ≤ 3 ^ r * q₀ := by
      intro l
      have hul : |(u : ℝ)| ≤ 2 := by exact_mod_cast hu
      have hc : (((l : ℕ).choose α.2 : ℕ) : ℝ) * 2 ^ ((l : ℕ) - α.2) ≤ 3 ^ r := by
        have h1 : (((l : ℕ).choose α.2 * 2 ^ ((l : ℕ) - α.2) : ℕ) : ℝ) ≤ ((3 ^ (l : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast choose_mul_two_pow_le_three_pow _ _
        push_cast at h1
        exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((l : ℕ).choose α.2 : ℕ) : ℝ)), abs_pow,
        abs_of_nonneg (by exact_mod_cast hx0 _ : (0 : ℝ) ≤ (x (α.1, l) : ℝ))]
      have hp : |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 2 ^ ((l : ℕ) - α.2) := pow_le_pow_left₀ (abs_nonneg _) hul _
      have hcp : (((l : ℕ).choose α.2 : ℕ) : ℝ) * |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 3 ^ r :=
        le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hc
      exact mul_le_mul hcp (hx _) (by exact_mod_cast hx0 _) (by positivity)
    calc ∑ l : Fin (r + 1), |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)|
        ≤ ∑ _l : Fin (r + 1), 3 ^ r * q₀ := Finset.sum_le_sum fun l _ => h_loc_5629 l
      _ = (r + 1) * 3 ^ r * q₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem marked_fiber_residue_bound {m : ℕ} [NeZero m] (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A : characteristic_locus → ∀ α, ZMod (Q α)) (h_loc_12507 : siegel_uniformization_1 (exi_114 X A))
    (E₁ : characteristic_locus → Φ × Fin (r + 1) → ZMod m) {s q₀ : ℝ} (hq₀ : ∀ β, (Q' β : ℝ) ≤ q₀)
    (hs : ∀ β, thi_100 (fun o => E₁ o β ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o' => X o' β) o) ≤ s) (α : Φ × Fin (r + 1)) :
    thi_100 (fun o => marked_residue_transform v (E₁ o) α + derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o' => A o' α) o ≠
             derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o' => residue_translate (A o') (fiber_weight_transform v (lift (X o'))) α) o) ≤
      (r + 1) * s + (r + 1) * 3 ^ r * q₀ / Q α := by
  classical
  obtain ⟨-, hA, h_arg_4935⟩ := uniform_pair_iff.1 h_loc_12507
  have h_le_2083 : siegel_uniformization_1 fun o => A o α := ((joint_iff_marginals_and_independence (E := fun β o => A o β)).1 hA).1 α
  set d : characteristic_locus → ℤ := fun o => fiber_weight_transform v (lift (X o)) α with hd
  have hI : Indep (fun o => A o α) d :=
    Indep.mono h_arg_4935.symm (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [hd, h])
  have hb : ∀ o, |(d o : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := fun o =>
    abs_fiber_weight_transform_le v wed_100 (lift (X o)) (fun β => Int.natCast_nonneg _) (fun β => by
      have h1 : ((X o β).val : ℝ) < Q' β := by exact_mod_cast ZMod.val_lt (X o β)
      simp only [lift, Int.cast_natCast]
      linarith [hq₀ β]) α
  have hw := Ari_102.PrimeLocalAnalysis.measure_lift_add_error_le h_le_2083 hI hb
  have hrows : thi_100 (fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o' => X o' (α.1, l)) o) ≤ (r + 1) * s := by
    refine (finite_union_le_sum _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => hs (α.1, l)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  refine (ResidueSums.measure_le_add_of_cover (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o' => X o' (α.1, l)) o)
    (C := fun o => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (fun o => A o α) d) o ≠ exists_uniform_adjoint_residual_bound (fun o => A o α) o + d o) ?_).trans
    (add_le_add hrows ?_)
  · intro o hB hC eva_108
    apply eva_108
    push Not at hB hC
    have e1 : marked_residue_transform v (E₁ o) α = ((d o : ℤ) : ZMod m) := by
      rw [fiber_transform_congr v α (e' := fun β => (lift (X o) β : ZMod m)) fun l => hB l (Finset.mem_univ _)]
      exact fiber_transform_mod_cast v _ α
    rw [e1]
    change (d o : ZMod m) + ((exists_uniform_adjoint_residual_bound (fun o => A o α) o : ℤ) : ZMod m) = ((exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (fun o => A o α) d) o : ℤ) : ZMod m)
    rw [hC]
    push_cast
    ring
  · simpa [mul_div_assoc] using hw

end ExtendedRiemannHypothesis_1.Pair
