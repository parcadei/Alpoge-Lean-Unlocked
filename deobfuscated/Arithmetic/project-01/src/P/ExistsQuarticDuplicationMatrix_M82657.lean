import P.PolynomialExpressionBoundMapOfMonomial_M22286
import P.ExistsComputableThetaLevel_M91928
import P.ExistsPeriodIsogenyData_M38716
import P.ExistsLocalUniformCrt_M81176
import P.TrdegOfIndependentCoordinatePolynomial_M63759

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.FiniteMatrixFamily_1
open Matrix is_dependent_over_set ComplexArithmetic.K PlaneCurveParametrizationData int_106 PairedCoreHypotheses finite_place_sum finite_place_sum.ControlledFiberMap Module
open SiegelGeometry (power_series_order_ideal)
variable {K M : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g l h : ℕ} {X : Ab M e ε (Fin g)}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {α : Type} [Fintype α] [DecidableEq α] {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
  {v : (Fin g → ℂ) →+ BoundedCoefficientFamily A e} {t : (α → ℚ) →+ PairedCoreHypotheses.TranslatedThresholdFamily A}

variable (P j v t) in
structure ComplexPeriodPresentation : Prop where
  lin : P * j.map Complex.ofReal = Complex.I • P
  inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ)
  ker : ∀ z, v z = 0 → ∃ m : α → ℤ, z = P *ᵥ fun i => (m i : ℂ)
  tor : ∀ q, WittCoordinateLift.map A e rfl (t q) = v (P *ᵥ fun i => (q i : ℂ))
  exp : ∀ U (s : Fin g → _) (u : _ →+ BoundedCoefficientFamily A e), AbelianUniformizationCondition (U := U) s u → ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z)
  card : Fintype.card α = g + g

omit [DecidableEq α] in
theorem exists_monomial_series_hom (b : TorsionUniformization_1 A X π) (y : ComplexPeriodPresentation P j v t) : ∃ (T : auxiliary_index_type (Fin g) ≃ₗ[ℚ] (α → ℚ)) (N : Matrix _ _ ℂ),
    ∀ a, π a = t (T a) ∧ (P *ᵥ fun i => (T a i : ℂ)) = N *ᵥ eve_101 X.Ω (chain_of_injective_reindexing a) := by
  obtain ⟨j', tr, hπ⟩ := b.ana_103
  obtain ⟨U, s, u, N, x, -, hj⟩ := tr.exp
  obtain ⟨T₀, h₀⟩ := y.exp U s u x
  have w : ∀ a, v ((T₀ * N) *ᵥ eve_101 X.Ω (chain_of_injective_reindexing a)) = WittCoordinateLift.map A e rfl (π a) := fun a => by
    rw [hπ, hj, h₀, mulVec_mulVec]
  have key : ∀ a, ∃ q : α → ℚ, (P *ᵥ fun i => (q i : ℂ)) = (T₀ * N) *ᵥ eve_101 X.Ω (chain_of_injective_reindexing a) := fun a => by
    obtain ⟨d, d0, hd⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨m, m0, hm⟩ := b.ker.2
    obtain ⟨z, hz⟩ := y.ker ((m * d) • (T₀ * N) *ᵥ eve_101 X.Ω (chain_of_injective_reindexing a)) (by
      rw [map_nsmul, w, ← map_nsmul, ← map_nsmul, mul_smul, hm _ hd, map_zero])
    have n : ((m * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero m0 d0)
    refine ⟨fun i => z i / (m * d : ℕ), smul_right_injective _ n ?_⟩
    beta_reduce
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hz, ← mulVec_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, mul_div_cancel₀ _ n]
  choose T hT using key
  have add : ∀ a a', T (a + a') = T a + T a' := fun a a' => by
    have : (fun i => (T (a + a') i : ℝ)) = fun i => ((T a + T a') i : ℝ) := y.inj (by
      simp only [Complex.ofReal_ratCast, Pi.add_apply, Rat.cast_add, Complex.ofReal_add]
      rw [hT, ← Pi.add_def, mulVec_add, hT, hT, ← mulVec_add]
      congr 1
      ext i
      simp [eve_101, chain_of_injective_reindexing, ComplexArithmetic.K.complex_of_rooted_direction_system, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      ring)
    exact funext fun i => Rat.cast_injective (congrFun this i)
  let T' := (AddMonoidHom.mk' T add).toRatLinearMap
  have p : ∀ a, π a = t (T' a) := fun a => point_map_injective A e rfl (by rw [← w, y.tor]; exact congrArg v (hT a).symm)
  refine ⟨T'.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun a o => ?_) (by simp [y.card]), _,
    fun a => ⟨p a, hT a⟩⟩
  obtain ⟨a, rfl⟩ := co.surjective a
  rw [co.map_eq_zero_iff]
  ext i
  by_contra n
  have : (2 * a i)⁻¹ • co a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := b.ker.1 (by rw [AddMonoidHom.mem_ker, p, map_smul, o, smul_zero, map_zero])
  rw [← map_smul, integral_representation_iff_exists_int_coeff] at this
  obtain ⟨m, hm⟩ := this
  exact mat_110 n _ (congrFun hm i)

theorem exists_quartic_duplication_matrix [NumberField K] [NumberField M] (int_matrix_to_rat : multivariate_polynomial_condition_3) {W : SiegelGeometry.WittCoordinateLift h} {φ : Fin 8 → auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin g)}
    (z : PeriodIsogenyData X π W φ l) {k : SiegelGeometry.finite_place_chordal_distance_properties.Equ_100} (L : DerivationEmbeddingInvariance (TorsionPoints_1.ThetaLevelHypotheses k) α) (y : ComplexPeriodPresentation P L.j v t) (hh : h = 4 * Fintype.card α)
    (γ : TorsionPoints_1.ThetaLevelHypotheses k → compatible_group_actions K) (hγ : ∀ σ x, e ((γ σ).1 x) = σ.1 (e x)) (affine_lie_morphism_of_torsion_fixed : ∀ σ, AffineLieMorphism ε π φ (γ σ))
    (law : ∀ σ (N : ℕ+) (m m' : α → ℤ), γ σ • t (fun i => m i / N) = t (fun i => m' i / N) →
      pow_100 N (L.ρ σ) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)) : CompatibleLevelCorrespondences k L := by
  obtain ⟨T, N₀, hT⟩ := exists_monomial_series_hom z.definable_vector_combination y
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, lw⟩ := z.exists_computable_theta_level
  let ψ (i : Fin 8) := LinearMap.toMatrix' (T.toLinearMap ∘ₗ φ i ∘ₗ co.toLinearMap)
  obtain ⟨D, padic_field_derivation, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport⟩ := finite_scale_index.ClosedProjectiveEmbedding.exists_nat_smul_matrix (of fun (p : Fin 8 × α) k => ψ p.1 p.2 k)
  obtain ⟨B, hB⟩ := sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport.ex
  have D' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 padic_field_derivation.ne'
  obtain ⟨f, hf⟩ : ∃ f : Fin 8 → Matrix α (power_series_order_ideal h) ℤ, ∀ i x, local_parameter ℚ (f i) *ᵥ x = T (φ i (co ((D : ℚ) • x))) :=
    ⟨fun i => of fun a k => B (i, a) k, fun i x => by
      have : local_parameter ℚ (of fun a k => B (i, a) k) = (D : ℚ) • ψ i := by ext a k; exact congrFun (congrFun hB (i, a)) k
      rw [this, smul_mulVec, ← mulVec_smul, LinearMap.toMatrix'_mulVec]; rfl⟩
  clear hB sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport
  obtain ⟨S, hS⟩ : ∃ S : Matrix (power_series_order_ideal g) α ℚ, ∀ i x, co ((S * local_parameter ℚ (f i)) *ᵥ x) = φ i (co x) :=
    ⟨LinearMap.toMatrix' ((D : ℚ)⁻¹ • (co.symm.toLinearMap ∘ₗ T.symm.toLinearMap)), fun i x => by
      rw [← mulVec_mulVec, hf, LinearMap.toMatrix'_mulVec]
      simp [smul_smul, D']⟩
  refine ⟨h, W, Sᵀ * J (Fin g) ℚ * S, f, hh, z.sg, ?_, ?_, fun i => ?_, fun σ => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · exact sum_100 fun x x' => by simpa only [← pairing_co_eq_neg_symplectic, hS] using z.iso.sum (co x) (co x')
  · obtain ⟨N, hN⟩ := z.iso.lin i
    exact polynomial_expression_bound_map_of_monomials z.sg y.lin y.inj (N := N₀ * N) (D := D) fun x => by rw [hf, (hT _).2, hN, complex_coordinates_eq_matrix_mul, mulVec_mulVec _ N₀]
  choose! U hU using lw _ (affine_lie_morphism_of_torsion_fixed σ)
  obtain ⟨u, mk, hu⟩ := sum_abs_log_finite_places_le dyadic_quadratic_valuation_bound (hγ σ) U (fun N n => (hU N n).1) fun N N' n d a m => z.low _ fun i => by
    rw [map_sub, map_sub, ← (hU N (ne_zero_of_dvd_ne_zero n d)).2 a m, ← (hU N' n).2 a (PolynomialSystems.up d m), sub_self]
  obtain ⟨V, hV⟩ := lift int_matrix_to_rat mk
  refine ⟨V, ⟨u, mk, hV⟩, fun i => matrix_relation_of_modular_compatibility hV fun N x => law σ N _ _ ?_⟩
  have := (hU N N.2.ne').2 _ (scaled_rational_vector_mem dvd_rfl N.2.ne' (D • x)) i
  have s : ∀ x : power_series_order_ideal h → ℤ, π (φ i (co fun k => ((D • x) k : ℚ) / (N : ℕ))) = t fun k => (f i *ᵥ x) k / N := fun x => by
    have : (fun k => ((D • x) k : ℚ) / (N : ℕ)) = (D : ℚ) • fun k => (x k : ℚ) / (N : ℕ) := by
      ext k; simp [mul_div_assoc]
    rw [(hT _).1, this, ← hf, ← cast_mul_vec_div_1]
  rw [← hu N N.2.ne', ← cast_mul_vec_div_1, mulVec_smul] at this
  exact ((congrArg (γ σ • ·) (s x)).symm.trans this).trans (s _)

theorem field [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : PairedCoreHypotheses.dim A = g) : ∃ k : SiegelGeometry.finite_place_chordal_distance_properties.Equ_100, FiniteDimensional ℚ k ∧
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * 16 * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
      ∀ γ : compatible_group_actions K, (∀ x, e x ∈ k → γ.1 x = x) → finite_place_sum.ControlledFiberMap.ThetaLevelHypotheses A ε γ := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, log_106, -⟩ := IdealMatrices.exi_133 (K := K) (by norm_num) one
  have h_loc_9582 : 8 ≠ 0 := by norm_num
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector A h_loc_9582
  obtain ⟨K₂, _, le₂, logarithmic_constant_1, h_loc_16716⟩ := IdealMatrices.torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily A)).comp (int_106.exists_residue_specialization le₁)) fin (d ▸ (is_dependent_over_set.encard_ge_of_short_vector _ A _ h_loc_9582).2.le)
    ((indexed_polynomial_row.exists_finite_fixing_set_of_finite fin).imp fun S k γ => k (int_106.exists_residue_specialization le₁ γ))
  have q := (K₂.equivMap e.toRatAlgHom).toLinearEquiv
  refine ⟨K₂.map e.toRatAlgHom, q.finiteDimensional, ?_, fun x => ⟨x, le₂ (le₁ x.2), rfl⟩, fun γ f => ?_⟩
  · rw [← q.finrank_eq, mul_assoc, mul_comm 16]
    exact logarithmic_constant_1.trans (Nat.mul_le_mul_left _ log_106)
  have f' : ∀ x ∈ K₂, γ.1 x = x := fun x m => f x ⟨x, m, rfl⟩
  exact ⟨(h_loc_16716 ⟨γ.1, fun x m => f' x (le₂ m)⟩).1 f', f' _ (le₂ hζ)⟩

end TorsionPoints_1.P.FiniteMatrixFamily_1
