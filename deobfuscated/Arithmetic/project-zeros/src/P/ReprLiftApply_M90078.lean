module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ExistsLtwoCoordinate_M84511

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem finite_union_le_sum {κ : Type} [Fintype κ] (A : κ → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset κ), {o | A i o} := by ext; simp
  unfold thi_100
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem repr_lift_apply {D : Type} [Fintype D] [DecidableEq D] {O : Type} [CommRing O]
    (b : Module.Basis D ℤ O) {n : ℕ} (x : mem_of_coordinate_extension D n) (j : D) : b.repr (com_125.Field.exists_uniform_adjoint_residual_bound b x) j = ((x j).val : ℤ) := by
  unfold com_125.Field.exists_uniform_adjoint_residual_bound
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem residue_specialization_apply_1 (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  classical
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod]
  rw [repr_lift_apply]

private theorem valuation_derivation_change_le (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem 1) {m r a b : ℕ} (ha : E.RelativeDifferentialPointData m r a) (hb : E.RelativeDifferentialPointData m r b)
    (ha0 : 0 < a) (analytic_polynomial_condition_of_special_linear : 0 < b) :
    (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b)) ≤ E.sc.τ / 32 := by
  obtain ⟨⟨⟨-, h_mem_1684⟩, -, -, h_loc_22088, hlo, -⟩, -⟩ := E.log_terms_le_fractional_powers
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT := E.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith
  have h_le_1699 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ pol_110 (by omega)) h_loc_22088
  have h_mem_2083 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hlo
  have h_le_1780 : 0 < E.sc.lo := by nlinarith
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := h_mem_1684
  have h_loc_11658 := E.five_le_of_matrix_bound
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by unfold BlowupSequenceOpenCover.P; omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans E.pow_le
  have h_le_5802 : E.Z ≤ E.sc.T := by simpa using hZT
  have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    unfold BlowupSequenceOpenCover.Υ
    push_cast
    exact this
  have h_loc_7122 : 0 < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) h_le_468
  have hq : ∀ c : ℕ, E.RelativeDifferentialPointData m r c → 0 < c → ((E.P ^ r : ℕ) : ℝ) / c ≤ 1 / E.sc.lo ^ 4 := by
    intro c hc hc0
    have h1 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ c := by exact_mod_cast hc.2.1
    have h_le_6229 : (0 : ℝ) < c := by exact_mod_cast hc0
    rw [div_le_div_iff₀ h_le_6229 (by positivity)]
    have h4 : E.sc.lo ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (E.P ^ r)]
  have hsplit : ((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b) =
      ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b := by
    have : (0 : ℝ) < a := by exact_mod_cast ha0
    have : (0 : ℝ) < b := by exact_mod_cast analytic_polynomial_condition_of_special_linear
    field_simp
    ring
  rw [hsplit]
  have h2 : ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b ≤ 2 / E.sc.lo ^ 4 := by
    have e2 : 2 / E.sc.lo ^ 4 = 1 / E.sc.lo ^ 4 + 1 / E.sc.lo ^ 4 := by ring
    linarith [hq a ha ha0, hq b hb analytic_polynomial_condition_of_special_linear]
  have hdn : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h3 : (Fintype.card E.w.D : ℝ) * (2 / E.sc.lo ^ 4) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have h_lt_43 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by positivity) h_mem_2083 4
    have h_loc_15369 : 1 ≤ E.sc.τ * E.g.β := by
      have := mul_le_mul_of_nonneg_right hτ h_ne_zero_1056.le
      rwa [inv_mul_cancel₀ h_ne_zero_1056.ne'] at this
    have h_le_83 : (64 : ℝ) ≤ E.sc.T ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3)
    have integral_base_eq : 64 * E.sc.T ≤ E.sc.T ^ 4 := by
      calc 64 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T := mul_le_mul_of_nonneg_right h_le_83 (by linarith)
        _ = E.sc.T ^ 4 := by ring
    have h_le_7790 : 1 ≤ E.g.β ^ 3 := one_le_pow₀ (by linarith)
    have h_le_4907 : 0 < E.sc.τ := by
      have := E.sc.tau_pos; exact this
    have shifted_commutator_sandwich_eq_zero : E.sc.τ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.sc.lo ^ 4 := mul_le_mul_of_nonneg_left h_lt_43 h_le_4907.le
    have mul_106 : E.sc.τ * (E.g.β * E.sc.T) ^ 4 = (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : E.sc.T ^ 4 ≤ (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by
      have h5 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) h_le_7790
      have abv_100 := mul_le_mul h_loc_15369 h5 (by positivity) (by positivity)
      simpa using abv_100
    linarith [hd, h_le_5802, integral_base_eq]
  exact (mul_le_mul_of_nonneg_left h2 hdn).trans h3

theorem relative_differential_family_bound_1 : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)), (∀ z, E.RelativeDifferentialPointData m r (q z)) →
      (∀ z, E.RelativeDifferentialPointData m r (q' z)) → E.coordinate_extension_condition X →
      ∃ X' : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q' z), E.coordinate_extension_condition X' ∧
        ∀ z, thi_100 (fun o => E.exists_residue_specialization r (X z) o ≠ E.exists_residue_specialization r (X' z) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q q' _ _ X hq hq' hX => ?_⟩
  classical
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  choose φ hφ using fun z => ResidueSet_1.exists_ltwo_coordinate (q z) (q' z) (E.P ^ r)
  obtain ⟨W, h_le_4685, h_integrable_60⟩ := exists_independent_subset_rank_bound ((z : ι) → mem_of_coordinate_extension E.w.D (q' z)) hX.1
  have h_loc_7251 : siegel_uniformization_1 (exi_114 W fun o z => X z o) := uniform_pair_iff.2 ⟨h_le_4685, hX, h_integrable_60⟩
  let G : ((z : ι) → mem_of_coordinate_extension E.w.D (q' z)) × ((z : ι) → mem_of_coordinate_extension E.w.D (q z)) ≃
      ((z : ι) → mem_of_coordinate_extension E.w.D (q' z)) × ((z : ι) → mem_of_coordinate_extension E.w.D (q z)) :=
    { toFun := fun p => (fun z j => (φ z (p.2 z j, p.1 z j)).1, fun z j => (φ z (p.2 z j, p.1 z j)).2)
      invFun := fun p => (fun z j => ((φ z).symm (p.1 z j, p.2 z j)).2,
        fun z j => ((φ z).symm (p.1 z j, p.2 z j)).1)
      left_inv := fun p => by ext z j <;> simp
      right_inv := fun p => by ext z j <;> simp }
  have hG := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251 G
  let X' : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q' z) := fun z o j => (φ z (X z o j, W o z j)).1
  refine ⟨X', FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o => (G (W o, fun z => X z o)).2) hG, fun z => ?_⟩
  let H : ((z : ι) → mem_of_coordinate_extension E.w.D (q' z)) × ((z : ι) → mem_of_coordinate_extension E.w.D (q z)) ≃
      ((z : ι) → E.w.D → ZMod (q z) × ZMod (q' z)) :=
    { toFun := fun p z j => (p.2 z j, p.1 z j)
      invFun := fun f => (fun z j => (f z j).2, fun z j => (f z j).1)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251 H
  have h2 := ((joint_iff_marginals_and_independence (E := fun z o => H (exi_114 W (fun o z => X z o) o) z)).1 h1).1 z
  have h_loc_18213 : ∀ j, siegel_uniformization_1 (fun o => (X z o j, W o z j)) := fun j =>
    ((joint_iff_marginals_and_independence (E := fun j o => (X z o j, W o z j))).1 h2).1 j
  have hres : ∀ o, E.exists_residue_specialization r (X z) o ≠ E.exists_residue_specialization r (X' z) o → ∃ j,
      (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro o h
    by_contra hc
    push Not at hc
    apply h
    funext j
    rw [residue_specialization_apply_1, residue_specialization_apply_1, hc j]
  have hj : ∀ j, thi_100 (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) ≤
      ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) := by
    intro j
    have he : thi_100 (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) =
        complex_function_condition_2.thi_100 (fun p : ZMod (q z) × ZMod (q' z) =>
          (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))) :=
      FiniteMeasureModels.uniform_event_pullback_eq (h_loc_18213 j) (fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r)))
    rw [he]
    unfold complex_function_condition_2.thi_100
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have hc := hφ z
    have tan_101 : (0 : ℝ) < (q z : ℝ) * q' z := by
      have := NeZero.pos (q z); have := NeZero.pos (q' z); positivity
    rw [Nat.cast_mul, div_le_div_iff_of_pos_right tan_101]
    have hc' : (((Finset.univ.filter fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))).card : ℕ) : ℝ) ≤
        ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) := by exact_mod_cast hc
    convert hc' using 3
    ext p
    simp
  have hfin := valuation_derivation_change_le E hE (hq z) (hq' z) (NeZero.pos _) (NeZero.pos _)
  calc thi_100 (fun o => E.exists_residue_specialization r (X z) o ≠ E.exists_residue_specialization r (X' z) o)
      ≤ thi_100 (fun o => ∃ j, (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        measureReal_mono fun o ho => hres o ho
    _ ≤ ∑ j, thi_100 (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        finite_union_le_sum _
    _ ≤ ∑ _j : E.w.D, ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.sc.τ / 32 := hfin

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity_1

end
