module

public import P.PadicPointProximity_M70871
public import P.EntropyAndLogCardBounds_M77563
public import P.RealLinearOfComplexMatrix_M91282

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_coordinate_coupling {σ : Type} [Fintype σ] [DecidableEq σ] {D : Type} [Fintype D] [DecidableEq D]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {m : ℕ} [NeZero m]
    {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)} {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q' α)} (hU : siegel_uniformization_1 (exi_114 Z X'))
    (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ scale_eq_1 : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (scale_eq_1 α)) (_ : ∀ α, DecidableEq (scale_eq_1 α)) (_ : ∀ α, Nonempty (scale_eq_1 α))
      (dec : (α : σ) → mem_of_coordinate_extension D m × Θ α → mem_of_coordinate_extension D (q α)) (exists_weight_space_decomposition : (α : σ) → mem_of_coordinate_extension D m × scale_eq_1 α → mem_of_coordinate_extension D (q' α))
      (F F' : characteristic_locus → σ → mem_of_coordinate_extension D m) (Q : characteristic_locus → (α : σ) → Θ α) (Q' : characteristic_locus → (α : σ) → scale_eq_1 α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (exists_weight_space_decomposition α)) ∧
        (∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        (∀ α e θ j, (((exists_weight_space_decomposition α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q')) ∧
        (∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ Fintype.card D * (m : ℝ) / q α) ∧
        (∀ α, thi_100 (fun o => X' o α ≠ exists_weight_space_decomposition α (F' o α, Q' o α)) ≤ Fintype.card D * (m : ℝ) / q' α) := by
  classical
  let quadratic_form_eq_neg_trace : σ × D → ℕ := fun k => q k.1
  let h_loc_4265 : σ × D → ℕ := fun k => q' k.1
  have : ∀ k, NeZero (quadratic_form_eq_neg_trace k) := fun k => inferInstanceAs (NeZero (q k.1))
  have : ∀ k, NeZero (h_loc_4265 k) := fun k => inferInstanceAs (NeZero (q' k.1))
  let valuation_scalar : characteristic_locus → (k : σ × D) → ZMod (quadratic_form_eq_neg_trace k) := fun o k => Z o k.1 k.2
  let prepend_coordinate_pair : characteristic_locus → (k : σ × D) → ZMod (h_loc_4265 k) := fun o k => X' o k.1 k.2
  let e : (((α : σ) → mem_of_coordinate_extension D (q α)) × ((α : σ) → mem_of_coordinate_extension D (q' α))) ≃
      (((k : σ × D) → ZMod (quadratic_form_eq_neg_trace k)) × ((k : σ × D) → ZMod (h_loc_4265 k))) :=
    { toFun := fun x => (fun k => x.1 k.1 k.2, fun k => x.2 k.1 k.2)
      invFun := fun y => (fun α j => y.1 (α, j), fun α j => y.2 (α, j))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUf : siegel_uniformization_1 (exi_114 valuation_scalar prepend_coordinate_pair) := by
    convert FiniteMeasureModels.siegel_uniformization_comp_equiv hU e using 1
  obtain ⟨LocalEvaluationField, h_arg_1833, ApproximateQuadraticForm, h_arg_526, h_loc_3372, h_loc_4560, h_loc_16121⟩ :=
    MatrixSplittingConditions.exists_residue_quotient_decomposition (σ := σ × D) (q := quadratic_form_eq_neg_trace) (q' := h_loc_4265) hUf (m := m) (fun k => hm k.1) (fun k => hm' k.1)
  have hlt : ∀ {N : ℕ} (a : ZMod m) (t : Fin (N / m)), a.val + m * (t : ℕ) < N := by
    intro N a t
    have ha : a.val < m := ZMod.val_lt a
    have ht : (t : ℕ) + 1 ≤ N / m := t.isLt
    have h1 : m * ((t : ℕ) + 1) ≤ m * (N / m) := Nat.mul_le_mul_left m ht
    have h2 : m * (N / m) ≤ N := Nat.mul_div_le N m
    nlinarith
  let bounded_polynomial_projection : ∀ {N : ℕ}, mem_of_coordinate_extension D m × (D → Fin (N / m)) → mem_of_coordinate_extension D N :=
    fun p j => (((p.1 j).val + m * (p.2 j : ℕ) : ℕ) : ZMod _)
  have com_102 : ∀ {N : ℕ} (p : mem_of_coordinate_extension D m × (D → Fin (N / m))) (j : D),
      (bounded_polynomial_projection p j).val = (p.1 j).val + m * (p.2 j : ℕ) := by
    intro N p j
    exact ZMod.val_cast_of_lt (hlt (p.1 j) (p.2 j))
  have h_loc_10644 : ∀ {N : ℕ} (p : mem_of_coordinate_extension D m × (D → Fin (N / m))) (j : D),
      (((bounded_polynomial_projection p j).val : ℕ) : ZMod m) = p.1 j := by
    intro N p j
    rw [com_102]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hinj : ∀ {N : ℕ}, Function.Injective (bounded_polynomial_projection (N := N)) := by
    intro N p p' h
    have hj : ∀ j, (p.1 j).val + m * (p.2 j : ℕ) = (p'.1 j).val + m * (p'.2 j : ℕ) := by
      intro j
      rw [← com_102 p j, ← com_102 p' j, h]
    have hm0 : 0 < m := NeZero.pos m
    have orbit_height : ∀ j, (p.1 j).val = (p'.1 j).val := by
      intro j
      have h1 := congrArg (· % m) (hj j)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
      exact h1
    have height_ratio_le : ∀ j, (p.2 j : ℕ) = (p'.2 j : ℕ) := by
      intro j
      have h1 := hj j
      rw [orbit_height j] at h1
      exact Nat.eq_of_mul_eq_mul_left hm0 (by omega)
    exact Prod.ext (funext fun j => ZMod.val_injective _ (orbit_height j)) (funext fun j => Fin.ext (height_ratio_le j))
  have hpos : ∀ {N : ℕ}, m ≤ N → Nonempty (Fin (N / m)) := fun {N} h =>
    ⟨⟨0, Nat.div_pos h (NeZero.pos m)⟩⟩
  have hex : ∀ (A : D → characteristic_locus → Prop), thi_100 (fun o => ∃ j, A j o) ≤ ∑ j, thi_100 (A j) := by
    intro A
    have hs : {o | ∃ j, A j o} = ⋃ j ∈ (Finset.univ : Finset D), {o | A j o} := by ext; simp
    show IntegralFieldRealization.real {o | ∃ j, A j o} ≤ ∑ j, IntegralFieldRealization.real {o | A j o}
    rw [hs]
    exact measureReal_biUnion_finset_le _ _
  have h_loc_18213 : ∀ {N : ℕ} [NeZero N] (z : mem_of_coordinate_extension D N) (p : mem_of_coordinate_extension D m × (D → Fin (N / m))),
      z ≠ bounded_polynomial_projection p → ∃ j, ((z j).val : ℤ) ≠ ((p.1 j).val : ℤ) + (m : ℤ) * ((p.2 j : ℕ) : ℤ) := by
    intro N _ z p eva_108
    by_contra hc
    push Not at hc
    apply eva_108
    funext j
    have h1 : (z j).val = (bounded_polynomial_projection p j).val := by
      rw [com_102]
      exact_mod_cast hc j
    exact ZMod.val_injective _ h1
  have hsum : ∀ (N : ℕ) (r : D → ℝ), (∀ j, r j ≤ (m : ℝ) / N) →
      ∑ j, r j ≤ Fintype.card D * (m : ℝ) / N := by
    intro N r hr
    calc ∑ j, r j ≤ ∑ _j : D, (m : ℝ) / N := Finset.sum_le_sum fun j _ => hr j
      _ = Fintype.card D * (m : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  let e2 : (((σ × D → ZMod m) × ((k : σ × D) → Fin (quadratic_form_eq_neg_trace k / m))) ×
        ((σ × D → ZMod m) × ((k : σ × D) → Fin (h_loc_4265 k / m)))) ≃
      (((σ → mem_of_coordinate_extension D m) × ((α : σ) → D → Fin (q α / m))) ×
        ((σ → mem_of_coordinate_extension D m) × ((α : σ) → D → Fin (q' α / m)))) :=
    { toFun := fun x => ((fun α j => x.1.1 (α, j), fun α j => x.1.2 (α, j)),
        (fun α j => x.2.1 (α, j), fun α j => x.2.2 (α, j)))
      invFun := fun y => ((fun k => y.1.1 k.1 k.2, fun k => y.1.2 k.1 k.2),
        (fun k => y.2.1 k.1 k.2, fun k => y.2.2 k.1 k.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α => D → Fin (q α / m), fun α => D → Fin (q' α / m), fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm α)).some⟩, fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm' α)).some⟩, fun α => bounded_polynomial_projection, fun α => bounded_polynomial_projection,
    fun o α j => LocalEvaluationField o (α, j), fun o α j => h_arg_1833 o (α, j), fun o α j => ApproximateQuadraticForm o (α, j),
    fun o α j => h_arg_526 o (α, j), fun α => hinj, fun α => hinj, fun α e θ j => h_loc_10644 (e, θ) j,
    fun α e θ j => h_loc_10644 (e, θ) j, ?_, fun α => ?_, fun α => ?_⟩
  · convert FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372 e2 using 1
  · refine (measureReal_mono fun o ho => h_loc_18213 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact h_loc_4560 (α, j)
  · refine (measureReal_mono fun o ho => h_loc_18213 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact h_loc_16121 (α, j)

theorem galois_power_basis_bound (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) {q : ℕ} (x : mem_of_coordinate_extension w.D q)
    (e : mem_of_coordinate_extension w.D ((P : ℕ) ^ n)) (hx : ∀ j, (((x j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (τ' : L ≃ₐ[ℚ] L) :
    w.pow_100 P n (τ' • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x) =
      real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (fun τ'' => (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ''))
        e τ' := by
  have hrd : ∀ a, w.pow_100 P n a = w.prime_power_reduction P hP n a := fun a => by rw [FlatUltrafilterModel.pow_100, dite_cond_eq_true (eq_true hP)]; rfl
  rw [hrd]
  simp only [real_linear_of_complex_matrix, com_125.Field.exists_uniform_adjoint_residual_bound, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
    Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm τ' (((x j).val : ℤ)), map_zsmul, zsmul_eq_mul, Int.cast_natCast, hx j]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
