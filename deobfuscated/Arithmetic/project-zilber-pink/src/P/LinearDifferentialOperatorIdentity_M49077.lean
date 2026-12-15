import P.FiniteRelationWitnesses_M72331

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C.J
open Matrix finite_scale_index finite_scale_index.valuation_matrix_subring
open K (ScaleDominates coordinate_row_pairing product_coordinate_model_of_automorphic_norm o097893)
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is Alg_100)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)
open M (smul_mixed_monomial_inl integer_exponent_data GeneralPosition_1 GermExpressionBound lowering_eq_inv_smul_raising)
variable {F : ℕ → ℕ} (H : IrreducibleChartCriterion F) {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {K : analytic_matrix_data.ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {ψ : T.F →+* μ.M} (transcendence_basis_specialization_step : ValuationPreservingRealization μ o m ψ)
  {n N R : ℕ} {a : ConvexCoordinateChart m n} {c : valuation_matrix_subring.WeightedAutomorphyFactor μ n} (hc : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) {x ξ : T.X} {ε : T.F →+* ℂ}
  {g : T.G} {π : T.F →+* T.F} {π' : μ.M ≃ₐ[ℂ] μ.M} (pl : μ.ring_lift_compatible (o.mat g) π') (h_arg_1863 : ∀ f, ψ (π f) = π' (ψ f))
  {κ : BoundedLatticePairs n → BoundedLatticePairs n → T.F} {j : Matrix (BoundedLatticePairs n) (Fin N) T.F} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} {I : FiniteRelationWitnesses (BoundedLatticePairs n) n N}
variable (I w b) in
def fin_200 : Prop := (I.mem_succ_of_bounded_iteration = fun i u u' => det_scaled_evaluations_eq_smul u' = i :: det_scaled_evaluations_eq_smul u ∧ u'.2 = u.2) ∧ (I.z = fun b => (fun _ => none, b)) ∧
  ∀ k, det_scaled_evaluations_eq_smul (I.β k) = w k ∧ (I.β k).2 = b k
theorem exists_matrix_index_of_short_words (h : ∀ i, (w i).length ≤ 2) (b : Fin N → Fin n) : ∃ I, fin_200 w b I := by
  choose β h1 h2 using fun k => exists_lattice_encoding_of_length_le_three (w k) (Nat.le_succ_of_le (h k)) (b k)
  choose coefficient_array h3 h4 using fun l k => exists_lattice_encoding_of_length_le_three (l :: w k) (Nat.succ_le_succ (h k)) (b k)
  exact ⟨⟨_, _, β, coefficient_array, fun l k => show det_scaled_evaluations_eq_smul (coefficient_array l k) = l :: det_scaled_evaluations_eq_smul (β k) ∧ (coefficient_array l k).2 = (β k).2 by rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩⟩,
    rfl, rfl, fun k => ⟨h1 k, h2 k⟩⟩
include hc h_arg_1863 in
theorem linear_differential_operator_identity {Γ e} : MonicPlaneModel I (fun o => (j.map (continuous_matrix_intertwining π a.d o)).map ψ) (ψ ∘ admissible_of_bounded_matrix_tests a.d κ (π ∘ a.t)) Γ e ↔
    MonicPlaneModel I (fun o => (j.map ψ).map (continuous_matrix_intertwining π'.toRingHom (fun i => (c.δ i).restrictScalars ℤ) o))
      (admissible_of_bounded_matrix_tests (fun i => (c.δ i).restrictScalars ℤ) ((of κ).map ψ) fun b => π' (c.t b)) Γ e := by
  refine iff_of_eq (congrArg₂ (MonicPlaneModel I · · Γ e) (funext fun o => Matrix.ext fun u i => ?_) (funext fun i => ?_))
  · rcases o with (_ | _) | l
    exacts [rfl, h_arg_1863 _, (hc l).2 _]
  · rcases i with ⟨_ | l, u, v⟩ | ⟨p, l⟩
    exacts [rfl, (hc l).2 _, ((hc l).2 _).trans (congrArg (c.δ l) ((h_arg_1863 _).trans (congrArg π' (hc p).1)))]
include hc pl h_arg_1863 in
theorem matrix_row_relation_of_inverse (wi : fin_200 w b I) {V : Matrix (Fin N) (Fin D.n) μ.M} {W : Matrix (Fin D.n) (Fin N) μ.M}
    (transform_germ_unique : j.map ψ * V = of fun u => c.row (det_scaled_evaluations_eq_smul u) u.2) (valuation_le_pow_of_mem_pow : V * W = 1) (hκ : ∀ u, (π' ∘ c.row (det_scaled_evaluations_eq_smul u) u.2) ᵥ*
      (intermediate_field_of_polynomial_hypotheses (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (det_scaled_evaluations_eq_smul v) v.2) :
    ∃ Γ e, MonicPlaneModel I (fun o => (j.map (continuous_matrix_intertwining π a.d o)).map ψ) (ψ ∘ admissible_of_bounded_matrix_tests a.d κ (π ∘ a.t)) Γ e := by
  have k : ∀ u, (π' ∘ c.row (det_scaled_evaluations_eq_smul u) u.2) ᵥ* (intermediate_field_of_polynomial_hypotheses (o.mat g)).map (algebraMap ℂ μ.M) =
      ((of κ).map ψ * of fun u : BoundedLatticePairs n => c.row (det_scaled_evaluations_eq_smul u) u.2) u := fun u =>
    (hκ u).trans (vecMul_eq_sum ((of κ).map ψ u) (of fun u : BoundedLatticePairs n => c.row (det_scaled_evaluations_eq_smul u) u.2)).symm
  have exists_bounded_integer_kernel_generators := fun u => (k u).symm.trans (P.mapped_row_mul_matrix c (P.is_unit_det_action g) pl (det_scaled_evaluations_eq_smul u) u.2).symm
  simp only [linear_differential_operator_identity hc h_arg_1863]
  refine compatibility_of_iteration (g := (intermediate_field_of_polynomial_hypotheses (o.mat g)).map (algebraMap ℂ μ.M)) transform_germ_unique valuation_le_pow_of_mem_pow (fun i u u' h => ?_) (funext k) (fun p => ?_) fun i r => ?_
  · rw [wi.1] at h
    change c.δ i ∘ c.row (det_scaled_evaluations_eq_smul u) u.2 = c.row (det_scaled_evaluations_eq_smul u') u'.2
    rw [h.1, h.2]
    rfl
  · rw [exists_bounded_integer_kernel_generators, wi.2.1]
    exact P.differentiable_germ_estimate (c := c) (c' := P.pull c (P.is_unit_det_action g) pl) p
  · refine (congrArg (c.δ i ∘ ·) (exists_bounded_integer_kernel_generators (I.β r))).trans ((P.coordinate_derivation_chain_rule (c := P.pull c (P.is_unit_det_action g) pl) (c' := c) i _).trans
      (Finset.sum_congr rfl fun l _ => ?_))
    have h := I.h l r
    rw [wi.1] at h
    rw [exists_bounded_integer_kernel_generators, h.1, h.2]
    rfl
include transcendence_basis_specialization_step hc pl h_arg_1863 in
theorem derivative_of_vanishing_curve (power_series_lift_comparison : intermediate_field_continuity_condition_3) (wi : fin_200 w b I) (iso : D.OrderedFamilyIso D (o.mat g)) (galois_valuation_estimate : rational_matrix_point_condition D (o.mat g) (o.pr x)) (weierstrass_invariants_and_torsion_mem : c.EquivariantDomainMap (o.pr x)) (hx : a.GeneratedFunctionAlgebra x)
    (exists_uniform_adjoint_residual_bound : ∀ f z, Val m.Γ x f z → local_membership_condition (ψ f)) (h_arg_10228 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) {v : Matrix (BoundedLatticePairs n) (Fin N) ℂ}
    (wed_100 : ∀ u i, Val m.Γ x (j u i) (v u i)) (commuting_span_involution_bound : has_scaled_derivative_denominators I v) (q : Qq I (fun o => (j.map (continuous_matrix_intertwining π a.d o)).map ε, ε ∘ admissible_of_bounded_matrix_tests a.d κ (π ∘ a.t))) :
    ∃ Z : transform_compatible N T.F, Z * j.submatrix I.β id = 1 ∧ ((j * Z).map ψ * of fun i => c.row (w i) (b i)) = of fun u => c.row (det_scaled_evaluations_eq_smul u) u.2 := by
  have h_loc_16222 : ∀ f z, Val ⊥ x f z → Val ⊥ x (π f) z := fun f z h => by
    rw [transcendence_basis_specialization_step.val] at h ⊢
    have k := (pl (ψ f)).2 _ weierstrass_invariants_and_torsion_mem.1
    rw [galois_valuation_estimate.1] at k
    rw [h_arg_1863]
    exact ⟨k.1.2 h.1, (k.2 (k.1.2 h.1)).trans h.2⟩
  have h_exists_41 : ∀ i f, (∃ z, Val ⊥ x f z) → ∃ z, Val ⊥ x (a.d i f) z := fun i f ⟨z, h⟩ =>
    ⟨_, (transcendence_basis_specialization_step.val _ _ _).2 ⟨(hc i).2 f ▸ (weierstrass_invariants_and_torsion_mem.2 i).2 _ ((transcendence_basis_specialization_step.val _ _ _).1 h).1, rfl⟩⟩
  choose exists_monic_division_degree_bound hd using fun i u k => exists_val_derivative m a x hx i _ _ (wed_100 u k)
  choose k' hk using show ∀ i, ∃ z, Val ⊥ x (admissible_of_bounded_matrix_tests a.d κ (π ∘ a.t) i) z by
    rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
    exacts [h_arg_10228 u v, h_exists_41 l _ (h_arg_10228 u v), h_exists_41 l _ ⟨_, h_loc_16222 _ _ (P.val_bot_of_val (mixed_monomial_successor_ratio a hx p))⟩]
  obtain ⟨-, Γ, e, Z, E, z⟩ := bounded_generated_family_transfer (I := I) ε (w := fun o => j.map (continuous_matrix_intertwining π a.d o)) (w' := Sum.elim (fun _ => v) fun i => of (exists_monic_division_degree_bound i)) (by
    rintro ((_ | _) | l) u i
    exacts [P.val_bot_of_val (wed_100 u i), h_loc_16222 _ _ (P.val_bot_of_val (wed_100 u i)), P.val_bot_of_val (hd l u i)]) hk (fun _ => commuting_span_involution_bound.1) q
  have E' := (linear_differential_operator_identity hc h_arg_1863).1 (E.map ψ)
  have local_congruence_of_intertwining : ∀ f : orbit_subring T ⊥ x, ψ f ∈ μ.O (o.pr x) := fun f => ((transcendence_basis_specialization_step.val _ _ _).1 (orbit_element_has_value f)).1
  have z' : (Z.map (↑)).map ψ * (j.map ψ).submatrix I.β id = 1 :=
    (Matrix.map_mul (f := ψ)).symm.trans ((congrArg (·.map ψ) z).trans (Matrix.map_one _ ψ.map_zero ψ.map_one))
  let Q : BoundedMatrixComparison μ.M N n := ⟨c.t, fun i => (c.δ i).restrictScalars ℤ, 0, 0, fun i => ((Γ i).map (↑)).map ψ, (j.map ψ).submatrix I.z id, 0⟩
  have tendsto_diagonal_of_uniform := exists_nonsingular_derivative_matrix Q (j := j.map ψ) (fun p => congrArg (j.map ψ) (congrFun wi.2.1 p)) fun i u u' h => E'.1 i u u' (wi.1 ▸ h)
  have analytic_bound_of_sum : (of fun i => Q.exists_glued_residue_data (w i) (b i)) = (j.map ψ).submatrix I.β id :=
    funext fun i => (congrArg₂ Q.exists_glued_residue_data (wi.2.2 i).1 (wi.2.2 i).2).symm.trans (tendsto_diagonal_of_uniform _)
  obtain ⟨X, hX⟩ := commuting_span_involution_bound.2
  refine ⟨Z.map (↑), z, funext fun u => ?_⟩
  have U := power_series_lift_comparison D K μ n c N _ π' _ Q ((e.map (↑)).map ψ) ((Z.map (↑)).map ψ) w b iso galois_valuation_estimate pl weierstrass_invariants_and_torsion_mem
    (fun i => ⟨rfl, (hc i).1 ▸ exists_uniform_adjoint_residual_bound _ _ (mixed_monomial_successor_ratio a hx i), fun _ => rfl⟩)
    (fun i p => ⟨⟨((transcendence_basis_specialization_step.val _ _ _).1 (P.val_bot_of_val (wed_100 _ _))).1, exists_uniform_adjoint_residual_bound _ _ (wed_100 _ _)⟩, fun k => ⟨local_congruence_of_intertwining _, fun γ h σ s => ?_, local_congruence_of_intertwining _, local_congruence_of_intertwining _,
      fun γ h σ s => ?_⟩⟩)
    (by rw [analytic_bound_of_sum]; exact z')
    (P.rank_eq_rows_of_right_inverse ((congrArg (· * X) (Matrix.ext fun p k => ((transcendence_basis_specialization_step.val _ _ _).1 (P.val_bot_of_val (wed_100 (I.z p) k))).2)).trans hX))
    (flat E' z' fun i f => (P.coordinate_change_expansion (P.pull c (P.is_unit_det_action g) pl) c i _).trans
      (Finset.sum_congr rfl fun l _ => congrArg _ (P.transport_derivation_apply_2 _ _)))
    ((congrArg (submatrix · I.z id) E'.2.1).trans E'.2.2.1) (det_scaled_evaluations_eq_smul u) u.2
  · rw [tendsto_diagonal_of_uniform] at U
    rw [Matrix.map_mul]
    exact U.symm
  · refine congrFun₂ (exists_galois_level_witness σ.toRingHom z' (Matrix.ext fun _ _ => exists_uniform_adjoint_residual_bound _ _ (wed_100 _ _) γ h σ s) ?_) p k
    rw [show (j.map ψ).submatrix I.β id * Q.Γ i = _ from (E.map ψ).recursive_weight_bound i]
    exact Matrix.ext fun _ _ => (map_sub σ _ _).trans (congrArg₂ _ (exists_uniform_adjoint_residual_bound _ _ (wed_100 _ _) γ h σ s) (exists_uniform_adjoint_residual_bound _ _ (hd _ _ _) γ h σ s))
  · refine congrFun₂ (exists_galois_level_witness σ.toRingHom z' (Matrix.ext fun _ _ => exists_uniform_adjoint_residual_bound _ _ (wed_100 _ _) γ h σ s) ?_) p k
    rw [mul_eq_one_comm.1 z']
    exact Matrix.map_one _ (map_zero _) (map_one _)

include H transcendence_basis_specialization_step hc pl h_arg_1863 in
theorem small (power_series_lift_comparison : intermediate_field_continuity_condition_3) (h0 : integer_exponent_data m R) (height_one_prime_weight : N ≤ R) (gp : BoundedCentralizerWitness ξ ε) (iso : D.OrderedFamilyIso D (o.mat g)) (galois_valuation_estimate : rational_matrix_point_condition D (o.mat g) (o.pr x))
    (weierstrass_invariants_and_torsion_mem : c.EquivariantDomainMap (o.pr x)) (hx : a.GeneratedFunctionAlgebra x) (exists_uniform_adjoint_residual_bound : ∀ f z, Val m.Γ x f z → local_membership_condition (ψ f)) (pb : Int_100 g π)
    (complex_coordinate_components : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) {p : (m.κ → ℂ) → ℂ} (hp : GeneratedDegreeBound ℂ R p) (h_loc_17516 : ∀ x, T.ev x (m.J a.I) = p (smul_mixed_monomial_inl m x))
    (variable_degree_and_coeff_le : dependent_automorphy_entries ℂ R (smul_mixed_monomial_inl m x)) (r1 : ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (smul_mixed_monomial_inl m ξ)) (r2 : ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (smul_mixed_monomial_inl m (g • ξ)))
    {Q : BoundedMatrixComparison (orbit_subring T m.Γ x) N n} (ok : Q.AffineRelationSystem) (re : valuation_matrix_subring.Real c Q (ψ.comp (orbit_subring T m.Γ x).subtype) (of fun i => c.row (w i) (b i)))
    (hw : ∀ i, (w i).length ≤ 2 ∧ Q.exists_glued_residue_data (w i) (b i) = Pi.single i 1) {Y : transform_compatible N (orbit_subring T m.Γ x)}
    (kl : (of fun i => c.row (w i) (b i)) * (scaled_mul_mem_filtration D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ *
      Y.map (ψ.comp (orbit_subring T m.Γ x).subtype) = 1)
    (hj : ∀ u k, ψ (j u k) = sum_100 c (det_scaled_evaluations_eq_smul u) u.2 (w k) (b k) ∧ LocalAutomorphismCompatibility R m a (fun _ => True) (j u k))
    (h_arg_2152 : ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) fun u v => ε (κ u v)) (h_arg_10228 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) (hκ : ∀ u, (π' ∘ c.row (det_scaled_evaluations_eq_smul u) u.2) ᵥ*
      (intermediate_field_of_polynomial_hypotheses (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (det_scaled_evaluations_eq_smul v) v.2) :
    ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm H.g h0.1).arithmetic_function_family_of_intertwining 28) (smul_mixed_monomial_inl m ξ) (of fun (u : BoundedLatticePairs n) k => ε (Q.exists_glued_residue_data (det_scaled_evaluations_eq_smul u) u.2 k)) := by
  obtain ⟨I, wi⟩ := exists_matrix_index_of_short_words (fun i => (hw i).1) b
  have u0 := fun i => (product_coordinate_model_of_automorphic_norm H.g h0.1).up (Nat.zero_le i)
  have := fun i => H.finite_closure_of_mul_sub_mul.coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g h0.1).definable_vector_combination i)
  have := degree_sum_le_cubic_bound H h0.1 h0.2.1
  have := degree_sum_le_cubic_bound H h0.1 (a.hn.trans_le h0.2.2.2.1)
  have := degree_sum_le_cubic_bound H h0.1 height_one_prime_weight
  have number_field_pair_height := fun i => pow_le_pow_of_exponent_bound H h0.1 (Fintype.card (BoundedLatticePairs n)) i
  have h_loc_21622 : a.GeneratedFunctionAlgebra ξ := one_smul T.G ξ ▸ generated_algebra_of_general_position a gp.1 hx 1
  obtain ⟨r, hr⟩ : ∃ r, r = of fun u : BoundedLatticePairs n => Q.exists_glued_residue_data (det_scaled_evaluations_eq_smul u) u.2 := ⟨_, rfl⟩
  have e1 : r.map (ψ.comp (orbit_subring T m.Γ x).subtype) * (of fun i => c.row (w i) (b i)) = of fun u => c.row (det_scaled_evaluations_eq_smul u) u.2 :=
    hr ▸ funext fun u => P.residue_vector_mul_eq_row re _ _
  have e2 : j.map ψ = (of fun u : BoundedLatticePairs n => c.row (det_scaled_evaluations_eq_smul u) u.2) * ((scaled_mul_mem_filtration D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) :=
    Matrix.ext fun u k => (hj u k).1
  have tr := fun V W => matrix_row_relation_of_inverse (j := j) (V := V) (W := W) (κ := κ) hc pl h_arg_1863 wi
  have exists_approximation_of_norm_lt := fun j v => derivative_of_vanishing_curve (j := j) (v := v) (ε := ε) transcendence_basis_specialization_step hc pl h_arg_1863 power_series_lift_comparison wi iso galois_valuation_estimate weierstrass_invariants_and_torsion_mem hx exists_uniform_adjoint_residual_bound h_arg_10228
  generalize (of fun i => c.row (w i) (b i)) = 𝓔 at *
  have spe_100 : j.map ψ * Y.map (ψ.comp (orbit_subring T m.Γ x).subtype) = r.map (ψ.comp (orbit_subring T m.Γ x).subtype) := by
    rw [e2, ← e1, Matrix.mul_assoc _ 𝓔, Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, kl, Matrix.mul_one]
  have finite_prime_condition_of_max_valuation_diff : j * Y.map (↑) = r.map (↑) := Matrix.map_injective ψ.injective ((Matrix.map_mul (f := ψ)).trans spe_100)
  replace tr := tr (Y.map (ψ.comp (orbit_subring T m.Γ x).subtype) * 𝓔) ((scaled_mul_mem_filtration D.L μ.M)⁻¹ * 𝓔ᵀ) (by rw [← Matrix.mul_assoc, spe_100, e1])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, mul_eq_one_comm.1 kl]) hκ
  have hC : ∀ v : Matrix (BoundedLatticePairs n) (Fin N) ℂ, (∀ u i, Val ⊥ x (j u i) (v u i)) → has_scaled_derivative_denominators I v := fun v wed_100 => by
    have := (orbit_evaluation T m.Γ x).charZero
    obtain ⟨X, hX⟩ := exists_conjugate_stabilizer ok
    have e : v * Y.map (orbit_evaluation T m.Γ x) = r.map (orbit_evaluation T m.Γ x) := Matrix.ext fun u k => val_unique_2
      (place_val_linear_combination _ fun i => val_mul_1 (wed_100 u i) (P.val_bot_of_val (orbit_element_has_value (Y i k))))
      ((congrArg (Val ⊥ x · _) (congrFun₂ finite_prime_condition_of_max_valuation_diff u k)).mpr (P.val_bot_of_val (orbit_element_has_value (r u k))))
    have one := Matrix.map_one (n := Fin N) _ (orbit_evaluation T m.Γ x).map_zero (orbit_evaluation T m.Γ x).map_one
    have rβ : r.submatrix I.β id = 1 := funext fun k => by
      rw [hr]
      change Q.exists_glued_residue_data (det_scaled_evaluations_eq_smul (I.β k)) (I.β k).2 = _
      rw [(wi.2.2 k).1, (wi.2.2 k).2, (hw k).2]
      exact funext fun l => (Pi.single_apply k 1 l).trans (if_congr eq_comm rfl rfl)
    have sum_mul_vec_smul : r.submatrix I.z id = Q.l := by rw [hr, wi.2.1]; rfl
    refine ⟨(isUnit_det_of_right_inverse ((congrArg (submatrix · I.β id) e).trans
      ((congrArg (·.map (orbit_evaluation T m.Γ x)) rβ).trans one))).ne_zero, Y.map (orbit_evaluation T m.Γ x) * X.map (orbit_evaluation T m.Γ x), ?_⟩
    rw [← Matrix.mul_assoc, show v.submatrix I.z id * Y.map (orbit_evaluation T m.Γ x) = Q.l.map (orbit_evaluation T m.Γ x) from (congrArg (submatrix · I.z id) e).trans
      (congrArg (·.map (orbit_evaluation T m.Γ x)) sum_mul_vec_smul), ← Matrix.map_mul, hX]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have definable_coordinate_bounds := is_algebraic_of_mem_adjoin_1 H h0.1 0 (bounded_coordinate_ratio_transform _ (fun b : Fin n => a.I (b.cast a.hn).succ) (a.I 0)) (function_space_dimension_le h0.2.1) r2
  rw [← funext fun b => val_unique_2 (gp.2 _) ((complex_coordinate_components _ _ _).2 (P.val_bot_of_val (mixed_monomial_successor_ratio a (generated_algebra_of_general_position a gp.1 hx g) b)))] at definable_coordinate_bounds
  have pow_100 := fun i => H.pow_100 T m _ (integer_exponent_data_mono h0 (u0 i)) ξ ε gp n a
  obtain ⟨j', ⟨v, wed_100, commuting_span_involution_bound⟩, q, rj⟩ := spec H a (integer_exponent_data_mono h0 (u0 6)) gp hx pb complex_coordinate_components (fun j => (hp j).imp fun _ h => ⟨AckermannBounds_1.closed_projective_embedding_mono h.1 (u0 _), h.2⟩)
    h_loc_17516 (fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (variable_degree_and_coeff_le j) (u0 _)) (arithmetic_projector_data_mono r1 (u0 _)) (arithmetic_projector_data_mono r2 (u0 _)) (number_field_pair_height 5).le ((Fintype.card_fin N).trans_le (height_one_prime_weight.trans (u0 _)))
    (pow_le_pow_of_exponent_bound H h0.1 (Fintype.card (is_admissible_complex_matrix (BoundedLatticePairs n) n)) 5).le (fun u k => (hj u k).2.imp fun _ h => ⟨h.1.trans (u0 _), h.2⟩)
    (k := admissible_of_bounded_matrix_tests a.d κ (π ∘ a.t)) (arithmetic_projector_data_pi.2 (by
      rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
      exacts [arithmetic_projector_data_mono (arithmetic_projector_data_pi.1 (arithmetic_projector_data_pi.1 h_arg_2152 u) v) (u0 _), arithmetic_projector_data_mono (pow_100 5 l _ h_loc_21622 (arithmetic_projector_data_mono (arithmetic_projector_data_pi.1 (arithmetic_projector_data_pi.1 h_arg_2152 u) v) (u0 _)))
        ((product_coordinate_model_of_automorphic_norm H.g h0.1).resolution_step_of_smooth 5).ge, arithmetic_projector_data_mono (pow_100 5 l _ h_loc_21622 (arithmetic_projector_data_pi.1 definable_coordinate_bounds p)) ((product_coordinate_model_of_automorphic_norm H.g h0.1).resolution_step_of_smooth 5).ge]))
    (PolynomialMethods.K.P.expression_bound_condition_mono (bounded_scaled_derivative_denominators (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g h0.1).definable_vector_combination (1 + 1))) I) (estimate_of_bounded_index H h0.1 2 30))
    (PolynomialMethods.K.P.expression_bound_condition_mono (bounded_automorphy_of_chart (coordinate_row_pairing ((product_coordinate_model_of_automorphic_norm H.g h0.1).definable_vector_combination (1 + 1))) I) (estimate_of_bounded_index H h0.1 2 36)) hC
    fun x' w' k' h1 h2 d => (bounded_generated_family_transfer ψ (w := fun o => j.map (continuous_matrix_intertwining π a.d o)) h1 h2 d fun _ => tr).1
  obtain ⟨Z, z, integral_polynomial_hypothesis_of_aux_conditions⟩ := exists_approximation_of_norm_lt j' v wed_100 commuting_span_involution_bound q
  have eval_zero_combination_eq_sq : j' * Z = r.map (↑) := Matrix.map_injective ψ.injective (by
    have := congrArg (· * (scaled_mul_mem_filtration D.L μ.M)⁻¹ * 𝓔ᵀ * Y.map (ψ.comp (orbit_subring T m.Γ x).subtype)) (integral_polynomial_hypothesis_of_aux_conditions.trans e1.symm)
    simp only [Matrix.mul_assoc] at this kl
    rwa [kl, Matrix.mul_one, Matrix.mul_one] at this)
  have := is_algebraic_of_mem_adjoin_1 H h0.1 (22 + 1) (bounded_minor_inverse_transform _ I) (function_space_dimension_le h0.2.1) (arithmetic_projector_data_mono rj (Function.iterate_add_apply F 17 6 R).ge)
  rw [inv_eq_left_inv (A := (j'.map ε).submatrix I.β id) (B := Z.map ε) ((Matrix.map_mul (f := ε)).symm.trans
    ((congrArg (·.map ε) z).trans (Matrix.map_one _ ε.map_zero ε.map_one))), ← Matrix.map_mul, eval_zero_combination_eq_sq, hr] at this
  exact this
end PolynomialMethods.C.J
