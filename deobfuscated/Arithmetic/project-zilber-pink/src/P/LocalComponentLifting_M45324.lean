import P.AnalyticGrowthOfLocalBounds_M27638

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses ValuativeRankOneBounds)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n N : ℕ} {c c' : WeightedAutomorphyFactor μ n} {A A' F : Type} [CommRing A] [CommRing A'] [CommRing F]
  {P : BoundedMatrixComparison A N n} {P' : BoundedMatrixComparison A' N n} {𝓔 h_arg_10157 : Matrix (Fin N) (Fin D.n) μ.M}

theorem map_matrix_intertwining_1 {φ : A →+* μ.M} (re : Real c P φ 𝓔) {α : transform_compatible D.n ℚ} (h : D.Hom D α) (u : IsUnit (intermediate_field_of_polynomial_hypotheses α).det) {π} (p : μ.ring_lift_compatible α π) :
    Real (pull c u p) P ((π : μ.M →+* μ.M).comp φ) (𝓔.map π * (intermediate_field_of_polynomial_hypotheses α).map (algebraMap ℂ μ.M)) := by
  obtain ⟨Y, e⟩ := exists_right_inverse_of_full_rank re.lie.1
  have l : ∀ x, (intermediate_field_of_polynomial_hypotheses α).map (algebraMap ℂ μ.M) * ad D.L μ.M x = ad D.L μ.M ((intermediate_field_of_polynomial_hypotheses α).map (algebraMap ℂ μ.M) *ᵥ x) *
      (intermediate_field_of_polynomial_hypotheses α).map (algebraMap ℂ μ.M) := by
    have := matrix_relation_combine_map h.1 ((algebraMap ℂ μ.M).comp (Rat.castHom ℂ))
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this
  refine ⟨fun b => ⟨congrArg π (re.co b).1, fun a => (congrArg π ((re.co b).2.1 a)).trans (transport_derivation_apply_2 _ _).symm, ?_, ?_⟩,
    rank_eq_rows_of_right_inverse (X := (intermediate_field_of_polynomial_hypotheses α)⁻¹.map (algebraMap ℂ μ.M) * Y.map π) ?_, fun x => ?_⟩
  · rw [mapped_row_mul_matrix, ← (re.co b).2.2.1, ← vecMul_vecMul]
    exact congrArg (· ᵥ* _) (funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm)
  · refine (auxiliary_minor_mul (((pull c u p).δ b).restrictScalars ℤ) _ _).trans ?_
    rw [show ((intermediate_field_of_polynomial_hypotheses α).map (algebraMap ℂ μ.M)).map (((pull c u p).δ b).restrictScalars ℤ) = 0 from Matrix.ext fun _ _ =>
      ((pull c u p).δ b).map_algebraMap _, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc]
    exact congrArg (· * _) ((Matrix.ext fun _ _ => transport_derivation_apply_2 _ _ : _ = (𝓔.map (c.δ b)).map π).trans
      ((congrArg (·.map π) (re.co b).2.2.2).trans Matrix.map_mul))
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Y.map π), ← Matrix.map_mul, mul_nonsing_inv _ u,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  · have := matrix_relation_combine_map re.lie.2 (π : μ.M →+* μ.M) ((intermediate_field_of_polynomial_hypotheses α).map (algebraMap ℂ μ.M) *ᵥ x)
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    rw [Matrix.mul_assoc, l, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact congrArg (· * _) this

theorem coordinate_derivation_chain_rule (j : Fin n) (r : complex_coordinate_condition D.n μ.M) : c'.δ j ∘ r = ∑ i, c'.δ j (c.t i) • c.δ i ∘ r :=
  funext fun k => by rw [Finset.sum_apply]; exact coordinate_change_expansion c c' j _
theorem differentiable_germ_estimate (b : Fin n) : c'.row [] b = ∑ i, c.δ i (c'.t b) • c.row [] i :=
  funext fun k => by rw [Finset.sum_apply]; exact (c.ch _ _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
variable {ψ : F →+* μ.M} {φ : A →+* F} {φ' : A' →+* F}
theorem exists_matrix_factor_over_range (h_loc_15063 : P'.AffineRelationSystem) (re : Real c P (ψ.comp φ) 𝓔) (real_part_valuation : Real c' P' (ψ.comp φ') h_arg_10157)
    (s : ∀ i f, c.δ i (ψ f) ∈ ψ.range) (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e : transform_compatible N F, h_arg_10157 = e.map ψ * 𝓔 := by
  let U : AddSubmonoid (complex_coordinate_condition D.n μ.M) := ⟨⟨{r | ∃ e : complex_coordinate_condition N F, r = (ψ ∘ e) ᵥ* 𝓔}, by
    rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', (add_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_add ψ _ _).symm))⟩⟩,
    0, (zero_vecMul _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_zero ψ).symm))⟩
  have cont_diff_at_smul_fderiv_apply : ∀ a ∈ ψ.range, ∀ r ∈ U, a • r ∈ U := by
    rintro _ ⟨a, rfl⟩ _ ⟨e, rfl⟩
    exact ⟨a • e, (smul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_mul ψ _ _).symm))⟩
  choose e he using basis_vector_mem_of_rows_mem h_loc_15063 real_part_valuation U (fun a => cont_diff_at_smul_fderiv_apply _ ⟨_, rfl⟩) fun w b => by
    induction w with
    | nil => exact differentiable_germ_estimate (c := c) b ▸ U.sum_mem fun i _ => cont_diff_at_smul_fderiv_apply _ ((real_part_valuation.co b).1 ▸ s i _) _ ⟨φ ∘ P.l i, (re.co i).2.2.1.symm⟩
    | cons j w ih =>
      refine (congrArg (· ∈ U) (coordinate_derivation_chain_rule (c := c) j _)).mpr (U.sum_mem fun i _ => cont_diff_at_smul_fderiv_apply _ ((re.co i).1 ▸ s' j _) _ ?_)
      obtain ⟨e, he⟩ := ih
      choose f hf using fun k => s i (e k)
      refine (congrArg (· ∈ U) ((congrArg (c.δ i ∘ ·) he).trans (derivation_vec_mul ((c.δ i).restrictScalars ℤ) _ 𝓔))).mpr
        (U.add_mem ⟨f, congrArg (· ᵥ* 𝓔) (funext hf).symm⟩ ⟨e ᵥ* (P.Γ i).map φ, (congrArg _ (re.co i).2.2.2).trans ?_⟩)
      exact (vecMul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun k => (ψ.map_vecMul _ _ k).symm))
  exact ⟨of e, Matrix.ext fun i => congrFun (he i)⟩

theorem derivation_compatibility_of_realizations (weighted_projectors_mul_inverse : finite_scale_index.N.zilber_pink_height_bound_13) (tendsto_diagonal_of_uniform : dedekind_ideal_property) (inj : Function.Injective ψ) (ok : P.AffineRelationSystem) (h_loc_15063 : P'.AffineRelationSystem) (re : Real c P (ψ.comp φ) 𝓔)
    (real_part_valuation : Real c' P' (ψ.comp φ') h_arg_10157) {d : Fin n → Derivation ℤ F F} (s : ∀ i f, ψ (d i f) = c.δ i (ψ f))
    (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e, P.DifferentialLieComparison φ P' φ' d e ∧ h_arg_10157 = e.map ψ * 𝓔 := by
  obtain ⟨e, he⟩ := exists_matrix_factor_over_range h_loc_15063 re real_part_valuation (fun i f => ⟨_, s i f⟩) s'
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := exists_matrix_factor_over_range ok real_part_valuation re s' fun i f => ⟨_, s i f⟩
  obtain ⟨Y, hY⟩ := exists_right_inverse_of_full_rank re.lie.1
  obtain ⟨Y', hY'⟩ := exists_right_inverse_of_full_rank real_part_valuation.lie.1
  have t : ∀ i b, ψ (d i (φ' (P'.t b))) = c.δ i (c'.t b) := fun i b => (s i _).trans (congrArg _ (real_part_valuation.co b).1)
  have am : ∀ x, (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := map_matrix_relation_combine ψ _
  have am' : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := map_matrix_relation_combine ψ _
  have specialize_coefficients : ∀ x, h_arg_10157 *ᵥ Y *ᵥ (ψ ∘ x) = ψ ∘ (e *ᵥ x) := fun x => by
    rw [mulVec_mulVec, he, Matrix.mul_assoc, hY, mul_one, map_matrix_mul_vec_1]
  have m768693 : ∀ {ι κ : Type} {S T : Matrix ι κ F}, S.map ψ = T.map ψ → S = T := fun h => map_injective inj h
  refine ⟨e, ⟨fun i => ⟨fun a => inj ((s i _).trans ((re.co i).2.1 a).symm), fun a => inj ?_⟩, ⟨.of_mul_eq_one e'
    (m768693 (analytic_growth_of_local_bounds hY' ?_)), fun x => m768693 (analytic_growth_of_local_bounds hY ?_)⟩, inj.comp_left ?_, fun i => m768693 (analytic_growth_of_local_bounds hY ?_),
    m768693 (analytic_growth_of_local_bounds hY (Matrix.ext fun b => congrFun ?_))⟩, he⟩
  · rw [s, coordinate_change_expansion c' c, map_sum]
    exact sum_congr rfl fun j _ => ((map_mul _ _ _).trans (congrArg₂ _ (t i j) ((real_part_valuation.co j).2.1 a))).symm
  · rw [Matrix.map_mul, Matrix.mul_assoc, ← lie_bracket_eq_zero_of_ne, ← he, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · have := re.lie.2 (Y *ᵥ (ψ ∘ x))
    rw [mulVec_mulVec, hY, one_mulVec] at this
    rw [Matrix.map_mul, Matrix.map_mul, am, am', Matrix.mul_assoc, Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, ← he, real_part_valuation.lie.2, specialize_coefficients]
  · obtain ⟨a0, a1⟩ := exists_dual_row_relations ok re hY
    obtain ⟨exi_122, evr_100⟩ := exists_dual_row_relations h_loc_15063 real_part_valuation hY'
    have := mul_vec_eq_of_row_eq h_loc_15063 real_part_valuation ((bounded_algebraic_integer_of_matrix_bounds c' weighted_projectors_mul_inverse tendsto_diagonal_of_uniform exi_122 evr_100).2.2 (Y *ᵥ (ψ.comp φ ∘ P.h) - Y' *ᵥ (ψ.comp φ' ∘ P'.h)) fun u b l => by
      rw [dotProduct_sub]
      match u, l with
      | [], _ =>
        rw [exi_122, differentiable_germ_estimate (c := c) b]
        simp only [sum_dotProduct, smul_dotProduct, a0, smul_zero, sum_const_zero, sub_zero]
      | [i], _ =>
        have q : ∀ j, c.δ j ∘ c'.row [] b = ∑ a, (c.δ a (c'.t b) • c.row [j] a + c.δ j (c.δ a (c'.t b)) • c.row [] a) := fun j =>
          funext fun k => by
            rw [differentiable_germ_estimate (c := c) b, Function.comp_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
            exact sum_congr rfl fun a _ => ((c.δ j).leibniz _ _).trans (congrArg _ (mul_comm _ _))
        rw [evr_100, show c'.row [i] b = _ from coordinate_derivation_chain_rule (c := c) i (c'.row [] b)]
        simp only [q, sum_dotProduct, smul_dotProduct, add_dotProduct, a0, a1, smul_eq_mul, mul_zero, add_zero, mul_ite, mul_neg,
          mul_one, sum_ite_eq, mem_univ, if_true, sum_neg_distrib, ← coordinate_change_expansion c c', c'.dt]
        split_ifs <;> simp)
    rw [mulVec_mulVec, real_part_valuation.lie.2, ← mulVec_mulVec, mulVec_sub h_arg_10157, mulVec_mulVec _ h_arg_10157 Y', hY', one_mulVec,
      show h_arg_10157 *ᵥ Y *ᵥ (ψ.comp φ ∘ P.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) from specialize_coefficients (φ ∘ P.h)] at this
    have q : ψ ∘ (e *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) - ψ.comp φ' ∘ P'.h := funext fun i => map_sub ψ _ _
    beta_reduce
    rw [map_matrix_mul_vec_1, am', q]
    exact this
  · have a := auxiliary_minor_mul ((c.δ i).restrictScalars ℤ) (e.map ψ) 𝓔
    rw [← he, show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (re.co i).2.2.2] at a
    rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he,
      show (e.map (d i)).map ψ = (e.map ψ).map ((c.δ i).restrictScalars ℤ) from Matrix.ext fun _ _ => s i _,
      show (P'.estimate_of_single_depth_weight φ' (d i)).map ψ = ∑ j, c.δ i (c'.t j) • (P'.Γ j).map (ψ.comp φ') from Matrix.ext fun _ _ => by
        simp [BoundedMatrixComparison.estimate_of_single_depth_weight, Matrix.sum_apply, t], Matrix.sum_mul]
    simp only [Matrix.smul_mul, fun j => (real_part_valuation.co j).2.2.2.symm]
    exact a.symm.trans (Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact coordinate_change_expansion c' c i _)
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he]
    exact (real_part_valuation.co b).2.2.1.trans ((differentiable_germ_estimate (c := c) b).trans ((sum_congr rfl fun i _ =>
      congrArg₂ _ (t i b).symm (re.co i).2.2.1.symm).trans (vecMul_eq_sum _ _).symm))

theorem surjective_of_integral_lie_realization {T : CompatibleLevelOperators} (va : prime_field_principle) {g : T.G} {π} (p : Int_100 g π) : Function.Surjective π := fun f =>
  let ⟨π', q, _⟩ := (va T).2.1 g⁻¹
  ⟨π' f, T.φ.injective (by
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective T.R (T.φ f)
    rw [p, q, ← e, map_div₀, map_div₀, ext_apply_inclusion, ext_apply_inclusion, ext_apply_inclusion, ext_apply_inclusion]
    simp [← AlgEquiv.mul_apply, ← map_mul])⟩

theorem global_bound_of_local_estimates_1 (weighted_projectors_mul_inverse : finite_scale_index.N.zilber_pink_height_bound_13) (va : prime_field_principle) (tendsto_diagonal_of_uniform : dedekind_ideal_property) : differential_lie_comparison_factorization :=
    fun T D o m K μ ψ N n a a' c c' A A' P P' 𝓔 h_arg_10157 g π π' _ ok h_loc_15063 _ _ s re real_part_valuation p p' e => by
  obtain ⟨_, -, h, -⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  have := map_matrix_intertwining_1 real_part_valuation h (is_unit_det_action g) p'
  rw [show RingHom.comp _ _ = ψ.comp (π.comp A'.subtype) from RingHom.ext fun f => (e f).symm] at this
  exact derivation_compatibility_of_realizations weighted_projectors_mul_inverse tendsto_diagonal_of_uniform ψ.injective ok h_loc_15063 re this (fun i f => (s i f).1) fun i => (surjective_of_integral_lie_realization va p).forall.2 fun f =>
    ⟨π (a'.d i f), by rw [e, e, (s i f).2]; exact (transport_derivation_apply_2 _ _).symm⟩

theorem real_comp_embedding {φ : A' →+* μ.M} {ι : A →+* A'} {𝒬} (up : P.bounded_lattice_pairs_of_mem ι 𝒬 P') (re : Real c P' φ 𝓔) : Real c P (φ.comp ι) 𝓔 :=
  let ⟨_, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, _, h_loc_20248⟩ := up
  ⟨fun b => ⟨(congrArg φ (h_loc_20248 b).1).symm.trans (re.co b).1, fun a => (congrArg φ ((h_loc_20248 b).2.2 a)).symm.trans ((re.co b).2.1 _),
    (mem_subfield_of_algebraic_sequence ▸ (re.co b).2.2.1 :), ((h_loc_20248 b).2.1 ▸ (re.co b).2.2.2 :)⟩, re.lie.1, fun x => (re.lie.2 x).trans (by
      simp only [BoundedMatrixComparison.ad, triple_sub_one_mul_eq_zero]; rfl)⟩
theorem map_mul_eq_of_rows {φ : A →+* μ.M} (ok : P.AffineRelationSystem) (re : Real c P φ 𝓔) {π : μ.M →+* μ.M} {G : transform_compatible D.n μ.M} (fx : ∀ f, π (φ f) = φ f)
    (h : ∀ w b, (π ∘ c.row w b) ᵥ* G = c.row w b) : 𝓔.map π * G = 𝓔 := Matrix.ext fun i => congrFun (basis_vector_mem_of_rows_mem ok re
  ⟨⟨{r | (π ∘ r) ᵥ* G = r}, fun {r r'} (a : _ = _) (b : _ = _) => show _ = _ by
    rw [show π ∘ (r + r') = π ∘ r + π ∘ r' from funext fun _ => map_add π _ _, add_vecMul, a, b]⟩, show _ = _ by
      rw [show π ∘ (0 : complex_coordinate_condition D.n μ.M) = 0 from funext fun _ => map_zero π, zero_vecMul]⟩ (fun f r (a : _ = _) => show _ = _ by
        rw [show π ∘ (φ f • r) = φ f • π ∘ r from funext fun _ => by simp [fx], smul_vecMul, a]) h i)
theorem integral_extension_map_1 {s : ValuativeRankOneBounds} {P : BoundedMatrixComparison A s.N n} {ε : A →+* A'} {g} (h : rational_matrix_algebra_extension_condition P ε g) (σ : A' →+* F) : rational_matrix_algebra_extension_condition P (σ.comp ε) (g.map σ) :=
  ⟨h.1.map σ.mapMatrix, fun x => by
    have := matrix_relation_combine_map h.2.1 σ x
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this, by
    have := congrArg (·.map σ) h.2.2
    simp only [Matrix.map_mul, BoundedMatrixComparison.ad, map_matrix_relation_combine, parabolic_matrix_map] at this
    exact this⟩

theorem local_component_lifting (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (va : prime_field_principle) (derivative_transformed_section : intermediate_field_boundedness) (tendsto_diagonal_of_uniform : dedekind_ideal_property) (nn : differential_integrality_property) (fr : weighted_irreducibility_automorphism_condition) : continuous_analytic_bound_1 :=
    fun D s l H ν 𝒬 E₀ sh finite_closure_of_mul_sub_mul T o m K μ ψ a c x L P 𝓔 transcendence_basis_specialization_step weierstrass_invariants_and_torsion_mem affine_relation_system_and hL ok re => by
  have r := weierstrass_invariants_and_torsion_mem x affine_relation_system_and
  have hy := r.1
  obtain ⟨⟨h_arg_4665, exists_uniform_adjoint_residual_bound⟩, ⟨𝒟, ite_101⟩, -⟩ := sh.inv
  replace exists_uniform_adjoint_residual_bound := fun g => (exists_uniform_adjoint_residual_bound ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h_arg_4665.factorial_ne_zero)⟩ g).1
  obtain ⟨X, hX⟩ := exists_right_inverse_of_full_rank finite_closure_of_mul_sub_mul.2.1.1
  obtain ⟨S, hS⟩ := derivative_transformed_section _ _ L P ∅ ok
  have pt : ∀ y, c.EquivariantDomainMap y → (∀ f : S, ψ f.1 ∈ μ.O y) → IsUnit (𝓔 * X.map (algebraMap ℂ μ.M)).det ∧ ∀ Q ∈ 𝒬, ∀ j, ∃ z,
      IntegralMatrixHypotheses μ y ((exists_subst_hom_preserving_constant (Int.castRingHom _) (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ Q).coeff j) z ∧ (D.complex_matrix_function_condition y → IsAlgebraic ℚ z) := fun y r h => by
    obtain ⟨η, e⟩ := (μ.hom y r.1).1
    let B := (μ.O y).toSubring.comap (ψ.comp L.subtype)
    obtain ⟨P₁, h_arg_8164, up⟩ := hS B B.subtype Subtype.val_injective (fun f p => ⟨⟨f, h ⟨f, p⟩⟩, rfl⟩) fun i f =>
      ⟨⟨_, (congrArg (· ∈ μ.O y) ((re.co i).2.1 f)).mpr ((r.2 i).2 _ f.2)⟩, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε : B →+* ℂ, ∀ f, μ.val y (ψ f.1) = ε f :=
      ⟨η.toRingHom.comp (((ψ.comp L.subtype).comp B.subtype).codRestrict (μ.O y) fun f => f.2), fun f => (e ⟨_, f.2⟩).symm⟩
    obtain ⟨p, ⟨g, k, m, gi, q⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh finite_closure_of_mul_sub_mul K μ c B P₁ _ 𝓔 y ε h_arg_8164 (real_comp_embedding up re) r fun f => ⟨f.2, hε f⟩
    have q' : g * (𝓔.map (μ.val y) * X) = k := by rw [← Matrix.mul_assoc, q, Matrix.mul_assoc, hX, mul_one]
    have d := right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne (q' ▸ ((isUnit_iff_isUnit_det _).1 ((exists_uniform_adjoint_residual_bound k).1 m).1.1).ne_zero))
    obtain ⟨u, w⟩ := (is_complex_matrix_lift.mul r.1 (S' := 𝓔.map (μ.val y)) (fun i j => ⟨p i j, rfl⟩) (.const r.1 X)).exi_104 r.1 d
    obtain ⟨W, tez_100, twm_100⟩ := lift r.1 w e
    refine ⟨u, fun Q a j => ⟨(exists_subst_hom_preserving_constant (Int.castRingHom ℂ) g Q).coeff j, ?_, fun cm => ?_⟩⟩
    · rw [← mul_nonsing_inv_cancel_right _ g d.isUnit, q', subst_mul_3, ((exists_uniform_adjoint_residual_bound k).1 m).2 Q a, subst_map, ← tez_100, ← twm_100,
        RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
        RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← substitution_comp_1, ← substitution_comp_1, MvPolynomial.coeff_map,
        MvPolynomial.coeff_map]
      exact ⟨Subtype.property _, (e _).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge r.1
    have matrix_reduction_of_auxiliary_bounds : Countable Alg_100.toSubfield :=
      ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ Alg_100) => mem_algebraicClosure_iff.1 a).to_subtype
    have b : _ ∈ algebraicClosure Alg_100 ℂ := mem_algebraicClosure_iff.2 ((a2 _ matrix_reduction_of_auxiliary_bounds).2.1 ((exists_subst_hom_preserving_constant (Int.castRingHom ℂ) g Q).coeff j)
      ((𝒟.finite_toSet.image fun δ => (exists_subst_hom_preserving_constant (Int.castRingHom ℂ) (intermediate_field_of_polynomial_hypotheses δ * g) Q).coeff j).countable.mono (by
        rintro _ ⟨σ, f, rfl⟩
        have g' := integral_extension_map_1 gi σ.toRingHom
        rw [show σ.toRingHom.comp ε = ε from RingHom.ext fun b => f _ (mem_algebraicClosure_iff.2
          (transcendence_basis_specialization_step.cm x cm _ _ ((transcendence_basis_specialization_step.val _ _ _).2 ⟨b.2, hε b⟩)))] at g'
        have u := (isUnit_iff_isUnit_det _).1 gi.1
        obtain ⟨δ, p, k, m, t⟩ := ite_101 (g.map σ.toRingHom * g⁻¹) ⟨g'.1.mul (isUnit_nonsing_inv_iff.2 gi.1), fun z => by
          obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 gi.1 z
          refine gi.1.mul_right_cancel ?_
          rw [← sh.exists_uniformization_lattice.1, mul_assoc _ _ g, ← gi.2.1, mulVec_mulVec, mul_assoc _ _ g, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
            g'.2.1]⟩
        refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin s.N) ℂ => x.coeff j) ?_)
          (MvPolynomial.coeff_map σ.toRingHom (exists_subst_hom_preserving_constant (Int.castRingHom ℂ) g Q) j)⟩
        rw [substitution_comp_1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom ℂ), ← nonsing_inv_mul_cancel_right _ (g.map _) u, t,
          mul_assoc, subst_mul_3 _ k, ((exists_uniform_adjoint_residual_bound k).1 m).2 Q a, subst_map])))
    rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at b
    obtain ⟨z, b⟩ := b
    exact b ▸ mem_algebraicClosure_iff.1 z.2
  have lm := image_mem_local_ring transcendence_basis_specialization_step hL
  obtain ⟨u, p0⟩ := pt _ r fun f => lm f
  have nb := ((eventually_equivariant_domain_map_1 r).and (eventually_mem_finite_family hy fun f : S => lm f)).mono fun y h => (pt y h.1 h.2).2
  have mixed_anticommutator_eq_scaled_delta := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have w : (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) := by
    refine (congrArg _ (ext_of_mulVec_single fun j => ?_)).trans (Matrix.nonsing_inv_mul_cancel_left _ _ u)
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← mulVec_mulVec]
    refine mul_vec_eq_of_row_eq ok re fun w b => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (Eq.trans (congrArg _ (funext fun i => ?_))
      ((tendsto_diagonal_of_uniform D K μ _ c).1 (Pi.single j 1 - (X * E₀) *ᵥ Pi.single j 1) ((finite_closure_of_mul_sub_mul.2.1.2.2.1 _).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hX, Matrix.one_mul, sub_self])) w b)))
    simp only [mulVec_single_one, Function.comp_apply, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite (algebraMap ℂ μ.M),
      map_one, map_zero]
    rfl
  generalize (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = W at p0 nb mixed_anticommutator_eq_scaled_delta w
  suffices ∀ Q ∈ 𝒬, ∃ τ, MvPolynomial.map (ψ.comp L.subtype) τ = exists_subst_hom_preserving_constant (Int.castRingHom _) W Q by
    choose! τ h using this
    exact ⟨τ, fun Q a => by rw [← subst_map, h Q a, ← subst_mul_3, w]⟩
  refine fun Q q => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => ?_
  obtain ⟨j, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
  obtain ⟨k, z, g, f, li, ⟨i, symmetric_shear_conjugation⟩, h⟩ := exists_dual_tangent_expansion transcendence_basis_specialization_step hL (fun _ : Unit => (exists_subst_hom_preserving_constant (Int.castRingHom _) W Q).coeff j) fun _ =>
    ⟨(p0 Q q j).choose_spec.1.1, fun γ p π t => (MvPolynomial.coeff_map (π : μ.M →+* μ.M) (exists_subst_hom_preserving_constant (Int.castRingHom _) W Q) j).symm.trans
      (congrArg (fun x : MvPolynomial (Fin s.N) μ.M => x.coeff j) (by
      have fx := fun f : L => lift_fixes_value transcendence_basis_specialization_step va p t ((hL _).1 f.2).choose_spec
      obtain ⟨β, evr_100, blm_100⟩ := transcendence_basis_specialization_step.norm_kronecker_eq_mul γ p
      have e : 𝓔.map (π : μ.M →+* μ.M) * (intermediate_field_of_polynomial_hypotheses (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := map_mul_eq_of_rows ok re fx
        (row_vec_mul_eq (is_unit_det_action γ) t fun b => (re.co b).1 ▸ fx _)
      have e' : W.map (π : μ.M →+* μ.M) * 𝓔 = (E₀ * analytic_on_complex_ball.local_parameter D β).map (algebraMap ℂ μ.M) := by
        rw [← e, ← Matrix.mul_assoc, ← Matrix.map_mul, w, blm_100, Matrix.map_mul]
        exact congrArg₂ _ (Matrix.ext fun _ _ => π.commutes _) (Matrix.ext fun _ _ => congrArg (algebraMap ℂ μ.M) (Rat.cast_intCast _))
      have n := congrArg (MvPolynomial.map (algebraMap ℂ μ.M)) (nn D s l H ν 𝒬 E₀ sh finite_closure_of_mul_sub_mul β evr_100 Q q)
      rw [substitution_comp_1, substitution_comp_1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← e', ← w] at n
      rw [substitution_comp_1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← mul_one (W.map _), ← mixed_anticommutator_eq_scaled_delta, ← Matrix.mul_assoc, subst_mul_3, n,
        ← subst_mul_3, Matrix.mul_assoc, mixed_anticommutator_eq_scaled_delta, mul_one]))⟩
  replace nb := nb.mono fun y h => h Q q j
  generalize (exists_subst_hom_preserving_constant (Int.castRingHom _) W Q).coeff j = t at h nb
  have e : t * ψ (g i) + -ψ (f i ()) = 0 := ((μ.hom _ hy).2.2.2 _ (add_mem (mul_mem (nb.self_of_nhdsWithin hy).choose_spec.1.1
    (lm _)) (neg_mem (lm _)))).2.2.2.2.1 (vanishing_of_torsion_vanishing polynomial_continuity_condition_holds_1 (by
      filter_upwards [nb, eventually_mem_finite_family hy fun i => lm (g i), eventually_mem_finite_family hy fun i => lm (f i ()), self_mem_nhdsWithin] with y ⟨v, t1, t2⟩ p p' m
      have ev := fun i => (t1.mul m ⟨p i, rfl⟩).add m (IntegralMatrixHypotheses.exi_106 m ⟨p' i, rfl⟩)
      refine ⟨bounded_weighted_family_estimate K.toHomogeneousConePresentation m ((μ.hom y m).2.2.2 _ (ev i).1).2.2.2.1, fun cm => (ev i).2.trans ?_⟩
      obtain ⟨x, rfl⟩ := o.im.1.ge m
      have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => mem_algebraicClosure_iff.2 (transcendence_basis_specialization_step.cm x cm g _ ((transcendence_basis_specialization_step.val _ _ _).2 ⟨p, rfl⟩))
      refine congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨_, add_mem (mul_mem
        (mem_algebraicClosure_iff.2 (t2 cm)) (al _ (p i))) (neg_mem (al _ (p' i)))⟩) ((sum_congr rfl fun i _ => mul_comm _ _).trans
          ((IntegralMatrixHypotheses.pol_100 m (fun i => (ev i).smul m (z i)) univ).2.symm.trans ?_)) i)
      simp only [smul_add, smul_neg, sum_add_distrib, sum_neg_distrib, ← mul_smul_comm, ← mul_sum, h (), add_neg_cancel]
      exact (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion m).2))
  exact ⟨f i () * ⟨_, paired_eigenvalues_mul_eq_one transcendence_basis_specialization_step hL va _ symmetric_shear_conjugation⟩, ((map_mul ψ _ _).trans (congrArg _ (map_inv₀ ψ _))).trans
    (by rw [← add_neg_eq_zero.1 e, mul_inv_cancel_right₀ fun z : ψ (g i) = 0 => symmetric_shear_conjugation (by rw [z]; exact (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy).2)])⟩

end finite_scale_index.valuation_matrix_subring.P
