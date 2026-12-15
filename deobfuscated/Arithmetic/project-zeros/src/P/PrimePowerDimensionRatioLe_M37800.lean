module

public import P.SmallRangeSequence_M22798
public import P.GeneratedAlgebraFamilyComparison_M71056
public import P.ShiftedResidueCoordinateEstimate_M31614
public import P.LargeModulusCoordinateBound_M78862
public import P.PrimePowerSumEqSumComponents_M87564
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.MapFinsetSum_M10057

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticPolynomialData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_arg_2759
open Ari_102.Pri_101
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ}

theorem prime_power_coordinate_estimate {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, nonnegative_function_family_bound n (a α)) {ϱ : ℝ≥0} (h1 : ∀ α, ∀ μ ∈ ima_100 p, a α 0 μ ≤ ϱ) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : characteristic_locus → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
    (hi : Indep E Z) :
    Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ ϱ • witt_lift_matrix_condition W Z =
      Cone.homogeneous_mem_span_of_degree_gt S n a E ⊞₂ ϱ • witt_lift_matrix_condition W Z := by
  classical
  obtain ⟨hle_121, hi'⟩ := hi.finite_polynomial_system_estimate hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := independent_shift_identity (Cone.equivariant_of_nonnegative_bounds S ha).eqv (Cone.family_le_scaled_matrix S ha h1) hle_121 hi' fun d α => κ α d
  have h_loc_18213 : ∀ α, siegel_uniformization_1 fun ω => E ω α := fun α =>
    hE.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have h_loc_6740 : Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.homogeneous_mem_span_of_degree_gt S n a E :=
    finset_sum_character_congr_1 fun α _ => Cone.filtration_increments_scale_invariant S (ha α) (u α) (h_loc_18213 α)
  rw [h_loc_6740] at key
  exact key

end h_arg_2759

theorem uniformized_coordinate_measure_bound (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {q : ν → ℕ} [∀ α, NeZero (q α)] (h_loc_3991 : ∀ α, (P : ℕ) ^ n ≤ q α)
    {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)} (hX : siegel_uniformization_1 fun o α => X α o) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ}
    (int_109 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {ε₀ : ℝ}
    (hε₀ : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q α ≤ ε₀) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n ε₀ E (fun α => w.conjugate_integer_family 1 (X α)) ∧ Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  obtain ⟨F, indexed_auxiliary_polynomial_1, h_loc_3372, h_loc_10636, hpr⟩ := residue_uniformization_estimate (σ := ν) (m := m) (fun _ => w.is_transcendence_basis_sum_elim 1)
    (q := q) (X := X) hX int_109 hXZ h_loc_3991
  let e2 : ((α : ν) → mem_of_coordinate_extension w.D m × (w.D → Fin (q α / m))) ≃
      (ν → mem_of_coordinate_extension w.D m) × ((α : ν) → (w.D → Fin (q α / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have dimension_eq_1 := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372 e2
  have hF : siegel_uniformization_1 fun o (u : ν) => F u o :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o (u : ν) => indexed_auxiliary_polynomial_1 u o) dimension_eq_1
  let coordinate_polynomials_1 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1) := w.reduction_comp_galois hP n
  refine ⟨fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert uniformization_of_basis_residues (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 hb hF
  · have hrd : ∀ a, w.pow_100 P n a = w.prime_power_reduction P hP n a := fun a => by rw [FlatUltrafilterModel.pow_100, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.pow_100 P n (τ' • a) = coordinate_polynomials_1 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X α o) =
        exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F α o) + (m : ℤ) • ∑ j, ((indexed_auxiliary_polynomial_1 α o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j →
        real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F α o) τ' = w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X α) o) := by
      intro o ho
      rw [hg, FlatUltrafilterModel.conjugate_integer_family, ho, map_add, map_zsmul, map_adjoint_residual_eq_sum]
      simp only [real_linear_of_complex_matrix, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc thi_100 (fun o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F α o) τ' ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X α) o))
        ≤ thi_100 (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X α o) ≠
            exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F α o) + (m : ℤ) • ∑ j, ((indexed_auxiliary_polynomial_1 α o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q α := hpr α
      _ ≤ ε₀ := hε₀ α
  · refine Indep.mono h_loc_10636 (fun ω ω' h => ?_) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

theorem finite_family_nonnegative_estimate (w : FlatUltrafilterModel L) {P : Nat.Primes} (hSp : P ∈ w.GermExpressionBound) (h7 : 7 ≤ (P : ℕ)) (n : ℕ)
    [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν] [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, nonnegative_function_family_bound n (A i)) {ϱ : ℝ≥0} (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → characteristic_locus → 𝓞 L} {Δ : Type}
    [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z) (ε : ν → 𝓞 L) (hfix : ∀ α (σ : L ≃ₐ[ℚ] L), σ • ε α = ε α)
    (u : ν → (ZMod ((P : ℕ) ^ n))ˣ) (hu : ∀ α, (u α : ZMod ((P : ℕ) ^ n)) = w.pow_100 P n (ε α))
    (infinite_place_bounds_1 : ν → Δ → 𝓞 L) {τ₀ τ₁ : ℝ} (E₀ : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (h_loc_16118 : w.prime_power_approximation_1 P n τ₀ E₀ V) (h_subset_72 : Indep (fun t i => E₀ i t) Z)
    (hV : ∀ α, thi_100 (fun o => V' α o ≠ ε α * V α o + infinite_place_bounds_1 α (Z o)) ≤ τ₁) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_approximation_1 P n (τ₀ + τ₁) E V' ∧
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (A i) (E i)) ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z =
        (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (A i) (E₀ i)) ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨h_loc_22855, h_le_6567⟩ := h_loc_16118
  set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n) := fun i c => w.pow_100 P n (i.2 • infinite_place_bounds_1 i.1 c) with hκ'
  set U : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ := fun i => u i.1 with hU
  set E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n) :=
    fun i o => (U i : ZMod ((P : ℕ) ^ n)) * E₀ i o + κ' i (Z o) with hE
  have hs₁ := Indep.finite_polynomial_system_estimate h_loc_22855 h_subset_72 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (U i)
  have hs₂ := Indep.finite_polynomial_system_estimate hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
  have h_loc_12803 : siegel_uniformization_1 (fun o i => E i o) := hs₂.1
  refine ⟨E, ⟨h_loc_12803, fun α σ => ?_⟩, ?_⟩
  · have hb := Ari_102.PrimeLocalAnalysis.ModularMeasure_3.measure_le_add_of_cover (h_le_6567 α σ) (hV α) (A := fun o =>
      E (α, σ) o ≠ w.pow_100 P n (σ • V' α o)) (fun o h₁ h₂ => by
        simp only [not_not, ne_eq] at h₁ h₂ ⊢
        rw [h₂, smul_add, smul_mul', hfix, map_add, w.reduce_matrix_mul_1 hSp, ← hu, ← h₁]
        try rfl)
    linarith
  · have key := prime_power_coordinate_estimate (w.sys P h7) hs (fun i μ _ => h1 i μ) U κ' h_loc_22855 h_subset_72
    have commutator_of_weight_vector := congrArg (w.core P).exi_102 key
    erw [(w.core P).map_pair_add, (w.core P).map_pair_add, (w.core P).map_nnreal_smul,
      (w.core P).map_valuation_matrix_of_loc int_109] at commutator_of_weight_vector
    simp only [Cone.homogeneous_mem_span_of_degree_gt, com_125.map_finset_sum_2] at commutator_of_weight_vector
    simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
    exact commutator_of_weight_vector

theorem prime_power_dimension_ratio_le (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m q : ℕ} {a : galois_weight_type L}
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * ((P : ℕ) ^ m : ℕ) / q ≤ 7 / 8 * sc.τ ∧ (P : ℕ) ^ m ≤ q := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_1684⟩, hW⟩, -, -, extension_size_le⟩, -, -⟩ := ha
  obtain ⟨-, -, h_loc_22088, h_le_6179, -⟩ := hW
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hT := sc.hundred_le_thirtieth_power
  have hτ := sc.tau_pos
  have hc1 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have h_loc_3732 : w.extension_set_of_finset ^ 2 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_lt_1297 : 2 * w.extension_set_of_finset ≤ sc.T + 1 := by nlinarith [sq_nonneg (w.extension_set_of_finset - 1)]
  have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := hme_102.trans h_loc_22088
  have h_lt_1188 : 0 < g.β := by linarith
  have h_loc_8098 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_loc_8098 (by omega)).trans h_le_6179
  have h_le_25 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left h_mem_1684 h_lt_1188.le
    rwa [mul_inv_cancel₀ h_lt_1188.ne'] at this
  obtain ⟨-, h_loc_19448⟩ := sc.exists_computable_growth_exponent P hP
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have h_loc_542 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_loc_19448 m
  have h_le_7649 : 0 ≤ sc.Y ^ m := (pow_nonneg hP0 m).trans h_loc_542
  have h_le_6392 : sc.Y ^ m * sc.lo ≤ q := hq.1
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.2.one_lt.le)
  have h_loc_24559 : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right h_le_7649 (by linarith)
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    push_cast
    have s1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m :=
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
            mul_le_mul_of_nonneg_left h_loc_542 (by linarith)
        _ ≤ (7 / 8 * sc.T) * sc.Y ^ m := mul_le_mul_of_nonneg_right (by linarith) h_le_7649
    have s2 : (7 / 8 * sc.T) * sc.Y ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) h_le_7649) h_le_25
    have mul_vec_eq_zero_of_det_ne_zero : 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) ≤ 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo h_le_7649) (by linarith)
    have determinant_product_equations_of_pos : 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) ≤ 7 / 8 * sc.τ * q :=
      mul_le_mul_of_nonneg_left h_le_6392 (by linarith)
    have e1 : (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) = 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    linarith
  · have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this

theorem bounded_family_smul_estimate (w : FlatUltrafilterModel L) {sd : RationalUltrascale} (hc : w.extension_set_of_finset ≤ sd.T) (combine_arithmetic_bounds : w.GeneratedFunctionAlgebra sd.ω) {ν : Type} [Fintype ν]
    [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, nonnegative_function_family_bound sd.n (A i)) {ϱ : ℝ≥0}
    (h_loc_1054 : ϱ ≤ 1) (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → characteristic_locus → 𝓞 L} {x x' : w.W.M.F}
    (hx' : w.galois_approximation_condition sd A V' x') (hx : w.galois_approximation_condition sd A V x) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ}
    (int_109 : Loc Z) (hH : H Z ≤ sd.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sd.lo ∧ ε i = k) (infinite_place_bounds_1 : ν → Δ → 𝓞 L)
    (hV : ∀ i, thi_100 (fun o => V' i o ≠ ε i * V i o + infinite_place_bounds_1 i (Z o)) ≤ sd.τ / 8)
    (hE : ∀ P ∈ sd.ω.S, ∃ E₀ : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sd.n),
      w.prime_power_approximation_1 P sd.n (7 / 8 * sd.τ) E₀ V ∧ Indep (fun t i => E₀ i t) Z) :
    dist (x' ⊞₂ ϱ • witt_lift_matrix_condition w.W Z) (x ⊞₂ ϱ • witt_lift_matrix_condition w.W Z) ≤ sd.e * sd.T ^ 2 := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ := sd.tau_pos
  have key := generated_algebra_family_comparison hc combine_arithmetic_bounds hx' hx int_109 int_109 hH hH h_loc_1054 h_loc_1054 (η := 0) fun P hP => by
    have hSp : P ∈ w.GermExpressionBound := combine_arithmetic_bounds hP
    have h7 : 7 ≤ (P : ℕ) := sd.ω.seven_le_mem P hP
    have h_le_62 : sd.lo ≤ (P : ℝ) := (sd.exists_computable_growth_exponent P hP).1
    obtain ⟨E₀, h_loc_16118, h_loc_12773⟩ := hE P hP
    have hunit : ∀ i, ∃ u : (ZMod ((P : ℕ) ^ sd.n))ˣ, (u : ZMod ((P : ℕ) ^ sd.n)) = w.pow_100 P sd.n (ε i) ∧
        ∀ σ : L ≃ₐ[ℚ] L, σ • ε i = ε i := by
      intro i
      rcases hε i with h | h | ⟨k, matrix_comparison_of_local_data, h_arg_11022, h⟩ <;> rw [h]
      · exact ⟨1, (w.exists_derivative_multiple_lt_degree hSp _).symm, fun σ => by
          first | simp | exact map_one (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ)⟩
      · refine ⟨-1, ?_, fun σ => by simp⟩
        rw [map_neg, w.exists_derivative_multiple_lt_degree hSp]
        simp
      · have ultrafilter_prime_weight : k < (P : ℕ) := by exact_mod_cast h_arg_11022.trans_le h_le_62
        have hcop : Nat.Coprime k ((P     : ℕ) ^ sd.n) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
            ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt matrix_comparison_of_local_data ultrafilter_prime_weight)))
        refine ⟨ZMod.unitOfCoprime k hcop, by rw [ZMod.coe_unitOfCoprime, w.residue_map_nat_cast hSp], fun σ => ?_⟩
        first
          | (rw [← nsmul_one, smul_comm,  smul_one])
          | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) k
    choose u hu hfix using hunit
    obtain ⟨E, h_loc_13119, hcone⟩ := finite_family_nonnegative_estimate w hSp h7 sd.n hs h1 int_109 ε hfix u hu infinite_place_bounds_1 E₀ h_loc_16118 h_loc_12773 hV
    refine ⟨E, E₀, ⟨h_loc_13119.1, fun α σ => (h_loc_13119.2 α σ).trans (by linarith)⟩,
      ⟨h_loc_16118.1, fun α σ => (h_loc_16118.2 α σ).trans (by linarith)⟩, ?_⟩
    rw [w.residue_error_eq_restriction hSp int_109]
    exact ((congrArg (fun y => dist y _) hcone).trans (dist_self _)).le
  linarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticPolynomialData
