import P.LocalModelCompatibility_M34731
import P.ExistsResidueSpecialization_M35742
import P.ExistsChartForParameterFiber_M37141

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.log_product_ratio_le_matrix_bound
open finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField Subring
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is)
open valuation_polynomial_data_1.CompatibleLevelOperators (local_inclusion_injective ext_apply_inclusion eval_action rho_mul_apply action_inv_apply total_degree_mul_le_of_add_le total_degree_pow_le_of_mul_le ideal_tuple_condition_action algebra_map_mem_level_zero recursive_coeff_mem_1 weight_eq_monomial weight_polynomial_eval_one hypersurface_adjoint_relation eq_of_agree_on_eigenvectors ThetaLevelHypotheses)
open valuation_matrix_subring (Val)
open admissible_weight (Sig_100)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ε : m.κ ≃ Fin (C.r 3)} {W : LocalEvaluationField D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : complex_coordinate_condition D.n ℝ}

theorem total_degree_add_le_of_le (h : T.ideal_tuple_condition j f) (h' : T.ideal_tuple_condition j f') : T.ideal_tuple_condition j (f + f') := fun s x => by simp only [map_add, h s x, h' s x, mul_add]
theorem singleton_weight_matrix_equals_diagonal : T.ideal_tuple_condition 0 1 := fun s x => by simp
theorem ideal_tuple_zero : T.ideal_tuple_condition j 0 := fun s x => by simp
theorem ideal_tuple_pow (h : T.ideal_tuple_condition 1 z) (n : ℕ) : T.ideal_tuple_condition n (z ^ n) := by have := total_degree_pow_le_of_mul_le h n; rwa [one_mul] at this
theorem bidegree_of_mul (n : f' ≠ 0) (h' : T.ideal_tuple_condition j' f') (h : T.ideal_tuple_condition (j + j') (f * f')) : T.ideal_tuple_condition j f := by
  have e : T.recursive_weight_bound f = Polynomial.monomial j f := mul_right_cancel₀ (b := Polynomial.monomial j' f') (by simpa using n) (by
    rw [Polynomial.monomial_mul_monomial, ← weight_eq_monomial h, map_mul, weight_eq_monomial h'])
  have := recursive_coeff_mem_1 f j
  rwa [e, Polynomial.coeff_monomial_same] at this
theorem inclusion_ne_zero (n : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ local_inclusion_injective).2 n
theorem fraction_map_ne_zero (n : T.ev x f ≠ 0) : f ≠ 0 := fun e => n (by rw [e, map_zero])
theorem mem_bottom_fixed_space (f : T.R) : f ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun g m => by rw [Subgroup.mem_bot.1 m, map_one]; rfl
theorem exists_valuation_extension_adjoin (a : T.F) : ∃ j p q, T.ideal_tuple_condition j p ∧ T.ideal_tuple_condition j q ∧ q ≠ 0 ∧ T.φ a * T.ι q = T.ι p := by
  obtain ⟨j, p, q, u, v, w⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨a, rfl⟩
  by_cases c : q = 0
  · exact ⟨0, 0, 1, ideal_tuple_zero, singleton_weight_matrix_equals_diagonal, one_ne_zero, by simp [w, c]⟩
  · exact ⟨j, p, q, u, v, c, by rw [w, div_mul_cancel₀ _ (inclusion_ne_zero c)]⟩
theorem exists_homogeneous_substitution {S : Subring T.R} (co : ∀ f ∈ S, ∀ j, (T.recursive_weight_bound f).coeff j ∈ S) (z : S) (map_zeta_ratio_inv_action : T.ideal_tuple_condition 1 z.1) (b : S) :
    ∃ (N : ℕ) (b' : S), T.ideal_tuple_condition N b'.1 ∧ ∀ (X : Type) [CommRing X] (v : S →+* X), v z = 1 → v b' = v b := by
  have e : ∑ j ∈ Finset.range ((T.recursive_weight_bound b.1).natDegree + 1), (⟨_, co _ b.2 j⟩ : S) = b := Subtype.ext (by
    simpa [Polynomial.eval_eq_sum_range] using weight_polynomial_eval_one b.1)
  refine ⟨(T.recursive_weight_bound b.1).natDegree, ∑ j ∈ Finset.range ((T.recursive_weight_bound b.1).natDegree + 1), ⟨_, co _ b.2 j⟩ * z ^ ((T.recursive_weight_bound b.1).natDegree - j),
    Finset.sum_induction _ (fun c : S => T.ideal_tuple_condition _ c.1) (fun _ _ => total_degree_add_le_of_le) ideal_tuple_zero fun j k => ?_, fun X _ v u => .trans ?_ (congrArg v e)⟩
  · have := total_degree_mul_le_of_add_le (recursive_coeff_mem_1 b.1 j) (ideal_tuple_pow map_zeta_ratio_inv_action ((T.recursive_weight_bound b.1).natDegree - j))
    rwa [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 k)] at this
  · simp only [map_sum, map_mul, map_pow, u, one_pow, mul_one]
theorem exists_matrix_representative_of_pullback {d : ℕ} {α : transform_compatible D.n ℚ} (o : ProjectiveRealization T D) (h : WeightedPullbackData D D d α) : ∃ g, o.mat g = α := (o.inj.2 α).2 ⟨d, h⟩
theorem signed_level_realization_condition (L : Sig_100 (D' := D) o 1 M A) : g ∈ A ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, o.mat g = pairing_condition_of_abs_det_le γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using L g
theorem signed_level_of_index_bound (L : Sig_100 (D' := D) o 1 M A) {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : ∃ g ∈ A, o.mat g = pairing_condition_of_abs_det_le γ.1 :=
  let ⟨g, u⟩ := exists_matrix_representative_of_pullback o (exists_intertwining_congruence_element h); ⟨g, (signed_level_realization_condition L).2 ⟨γ, h, u⟩, u⟩
theorem exists_transcendence_basis_with_denominator (L : Sig_100 (D' := D) o 1 M A) : a ∈ W.Ari_100 M ↔ ∀ g ∈ A, W.π (o.mat g) a = a := mem_arithmetic_family_iff.trans
  ⟨fun h _ k => let ⟨γ, u, v⟩ := (signed_level_realization_condition L).1 k; v ▸ h γ u, fun h _ k => let ⟨g, u, v⟩ := signed_level_of_index_bound L k; v ▸ h g u⟩
theorem lei_101 (h : Is o 1 C 3 m) (v : ThresholdIndexedPath M) (L : Sig_100 (D' := D) o 1 M A) : A ≤ m.Γ := fun _ k =>
  let ⟨γ, u, w⟩ := (signed_level_realization_condition L).1 k; (signed_level_realization_condition h.norm_kronecker_eq_mul).2 ⟨γ, generated_le_of_subset v.2 u, w⟩
theorem backward_orbit_realization (h : Is o 1 C 3 m) (v : ThresholdIndexedPath M) (L : Sig_100 (D' := D) o 1 M A) : m.Ari_100 A :=
  ⟨(o.op A).2 ⟨M, v.1, fun _ γ u w => (signed_level_realization_condition L).2 ⟨γ, u, w⟩⟩, lei_101 h v L, ⟨fun g k c => by
    obtain ⟨γ, u, w⟩ := (signed_level_realization_condition L).1 k
    obtain ⟨δ, u', w'⟩ := (signed_level_realization_condition h.norm_kronecker_eq_mul).1 c.2
    obtain ⟨γ', p, q⟩ := exists_intertwining_level_element (M := M) (exists_intertwining_congruence_element u') (δ := γ) (by simpa using u)
    refine (signed_level_realization_condition (g := c.1 * g.1 * c.1⁻¹) L).2 ⟨γ', p, ?_⟩
    rw [← w, ← w'] at q
    rw [map_mul, map_mul]
    exact (congrArg (· * o.mat c.1⁻¹) q).trans (by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])⟩⟩
theorem exists_signed_level_realization (o : ProjectiveRealization T D) (M : ℕ) : ∃ A, Sig_100 (D' := D) o 1 M A :=
  ⟨⟨⟨⟨{g | ∃ γ ∈ D.norm_kronecker_eq_mul M, o.mat g = pairing_condition_of_abs_det_le γ.1}, fun ⟨γ, u, w⟩ ⟨δ, u', w'⟩ => ⟨γ * δ, mul_mem u u', by rw [map_mul, w, w', matrix_cast_mul_1]⟩⟩,
    1, one_mem _, (map_one _).trans det_bound_one.symm⟩, fun ⟨γ, u, w⟩ => ⟨γ⁻¹, inv_mem u, by
      rw [← matrix_mul_inv_and_inv_mul, ← w]; exact (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm⟩⟩,
    fun g => by simp only [Matrix.one_mul, Matrix.mul_one]; rfl⟩
theorem inj (ψ : W.F ≃+* T.F) (h : T.φ (ψ a) = T.φ (ψ b)) : a = b := ψ.injective (T.φ.injective h)
def is_compatible_embedding (ψ : W.F ≃+* T.F) (z : T.R) (e : T.R →+* W.F) : Prop := z ≠ 0 ∧ ∀ j f, T.ideal_tuple_condition j f → T.φ (ψ (e f)) = T.ι f / T.ι z ^ j
theorem is_compatible_embedding.iff (h : is_compatible_embedding ψ z e) (d : T.ideal_tuple_condition j f) : T.φ (ψ a) * T.ι z ^ j = T.ι f ↔ e f = a := by
  rw [← eq_div_iff (pow_ne_zero _ (inclusion_ne_zero h.1)), ← h.2 j f d]
  exact ⟨fun u => (inj ψ u).symm, fun u => u ▸ rfl⟩
theorem is_compatible_embedding.tendsto_of_flat_valuation_transfer (h : is_compatible_embedding ψ z e) (d : T.ideal_tuple_condition 1 z) : e z = 1 := (h.iff d).1 (by simp)

variable (t : LocalModelCompatibility o m ε W ψ)
include t
theorem adjoint_conjugate_bracket_coordinates (g g' : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ (o.mat g') i)) =
    T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (T.ρ g'⁻¹ (m.z (ε.symm i))) := by
  rw [map_div₀, map_div₀, ← t.symplectic_comparison_of_auxiliary_bounds, ← t.symplectic_comparison_of_auxiliary_bounds, mul_div_mul_right _ _ (inclusion_ne_zero T.denominator_ne_zero_and_spec.1)]
theorem map_zeta_ratio_inv_action (g : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (m.z (ε.symm i)) := by
  have := adjoint_conjugate_bracket_coordinates t g 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem admissible_weight_valuation_bound_1 (i l) : T.φ (ψ (W.f i l)) = T.ι (m.z (ε.symm l)) / T.ι (m.z (ε.symm i)) := by
  have := map_zeta_ratio_inv_action t 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem exists_nonzero_projective_rank : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  have := t.symplectic_comparison_of_auxiliary_bounds 1 i
  rw [map_one o.mat, inv_one, map_one T.ρ, AlgEquiv.one_apply] at this
  rw [← map_ne_zero_iff _ local_inclusion_injective (x := m.z _), ← this]
  simp [T.denominator_ne_zero_and_spec.1]
theorem exi_112 (n : W.ζ 1 i ≠ 0) : ∃ e, is_compatible_embedding ψ (m.z (ε.symm i)) e :=
  let ⟨e, h⟩ := valuation_polynomial_data_1.CompatibleLevelOperators.exi_112 (m.map_zeta_ratio_inv_action _) ((exists_nonzero_projective_rank t).1 n)
  ⟨ψ.symm.toRingHom.comp e, h.1, fun j f d => (congrArg T.φ (ψ.apply_symm_apply _)).trans (h.2 j f d)⟩
theorem equivariant_lift_mul_identity (u : T.φ (ψ a) * T.ι f' = T.ι f) (g : T.G) : T.φ (ψ (W.π (o.mat g) a)) * T.ι (T.ρ g⁻¹ f') = T.ι (T.ρ g⁻¹ f) := by
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) u
  rwa [map_mul, ext_apply_inclusion, ext_apply_inclusion, ← t.pi] at this
variable (h : is_compatible_embedding ψ (m.z (ε.symm i)) e)
include h
theorem map_algebraic_constant_2 (c : Alg_100) : e (algebraMap _ _ c) = algebraMap _ _ c := (h.iff (algebra_map_mem_level_zero c)).1 (by rw [t.cs, pow_zero, mul_one])
theorem embedding_coordinate_eq (l) : e (m.z (ε.symm l)) = W.f i l := inj ψ (by rw [h.2 1 _ (m.map_zeta_ratio_inv_action _), admissible_weight_valuation_bound_1 t, pow_one])
theorem evaluation_mem_valuation_subring : ∀ f ∈ m.A V ⊤, e f ∈ W.Z V.toSubring i := m.generated_subring_le (S := (W.Z V.toSubring i).comap e)
  (fun c u => show e _ ∈ _ from (map_algebraic_constant_2 t h c).symm ▸ le_sup_left (a := algebraic_relation_of_cofinite_specializations _ _) (derivation_variable_mem_supported u))
  fun k => show e (m.z k) ∈ W.Z _ i by rw [← ε.symm_apply_apply k, embedding_coordinate_eq t h]; exact coordinate_mem_chart _
theorem error_successor_interlacing (u : IsIntegral (m.A V ⊤) f) : e f ∈ W.action_mem_iff (W.Z V.toSubring i) := u.map_of_comp_eq (e.restrict _ _ (evaluation_mem_valuation_subring t h)) e rfl
theorem weighted_product_coordinate_map_1 (k : g ∈ m.Γ) (f : T.R) : W.π (o.mat g) (e f) = e (T.ρ g⁻¹ f) := by
  obtain ⟨N, c, u, rfl⟩ := T.transfer_invariant_valuation_predicate f
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ((h.iff (ideal_tuple_condition_action (u j))).1 ?_).symm
  have := equivariant_lift_mul_identity t ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff (u j)).2 rfl)) g
  rwa [map_pow, m.mem_subgroup_space_of_mem_top _ _ (inv_mem k), map_pow] at this
theorem backward_orbit_level_relation (v : ThresholdIndexedPath M) (L : Sig_100 (D' := D) o 1 M A) : ∀ f ∈ m.B V A, e f ∈ W.B V.toSubring M i := fun f u =>
  ⟨(exists_transcendence_basis_with_denominator L).2 fun g k => by rw [weighted_product_coordinate_map_1 t h (lei_101 t.is.1 v L k), (m.sum_smul_div_pow_mem.1 u).1 _ (inv_mem k)], error_successor_interlacing t h (m.sum_smul_div_pow_mem.1 u).2⟩
theorem exists_homogeneous_lift_2 (u : a ∈ W.Z V.toSubring i) : ∃ j, ∃ f ∈ m.A V ⊤, T.ideal_tuple_condition j f ∧ e f = a := by
  obtain ⟨f, k, rfl⟩ := generated_space_le_of_mem (S := (m.A V ⊤).map e) (weighted_sum_bound_1 fun c v => ⟨_, m.derivation_variable_mem_supported v, map_algebraic_constant_2 t h c⟩) (fun l => ⟨_, m.coordinate_mem_of_irreducible_chart V _, embedding_coordinate_eq t h l⟩) u
  obtain ⟨N, b, p, q⟩ := exists_homogeneous_substitution (fun _ => m.weight_coefficient_mem_algebra) ⟨_, m.coordinate_mem_of_irreducible_chart V (ε.symm i)⟩ (m.map_zeta_ratio_inv_action _) ⟨f, k⟩
  exact ⟨N, b, b.2, p, q _ (e.comp (Subring.subtype _)) (h.tendsto_of_flat_valuation_transfer (m.map_zeta_ratio_inv_action _))⟩
theorem exists_integral_tuple_lift (u : a ∈ W.action_mem_iff (W.Z V.toSubring i)) : ∃ j f, IsIntegral (m.A V ⊤) f ∧ T.ideal_tuple_condition j f ∧ e f = a := by
  obtain ⟨n, v⟩ := integral_pow_mul_of_localization (S := (m.A V ⊤).map T.ι) ⟨_, m.coordinate_mem_of_irreducible_chart V (ε.symm i), rfl⟩ (is_integral_map_of_integral_image (T.φ.comp ψ.toRingHom) (fun s k => is_integral_div_pow_of_chart (by
    obtain ⟨j, f, p, q, r⟩ := exists_homogeneous_lift_2 t h k
    exact ⟨j, f, p, ((mul_comm _ _).trans ((h.iff q).2 r)).symm⟩)) u)
  have v' : IsIntegral (m.A V ⊤) (T.ι (m.z (ε.symm i)) ^ n * T.φ (ψ a)) :=
    v.map_of_comp_eq ((m.A V ⊤).equivMapOfInjective T.ι local_inclusion_injective).symm.toRingHom (.id _) (RingHom.ext fun b =>
      congrArg Subtype.val (((m.A V ⊤).equivMapOfInjective T.ι local_inclusion_injective).apply_symm_apply b))
  obtain ⟨f, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (v'.tower_top (A := T.R))
  obtain ⟨j, p, q, dp, dq, q0, w⟩ := exists_valuation_extension_adjoin (ψ a)
  have d : T.ideal_tuple_condition n f := bidegree_of_mul q0 dq (by
    rw [show f * q = m.z (ε.symm i) ^ n * p from local_inclusion_injective (by rw [map_mul, map_mul, r, mul_assoc, w, map_pow])]
    exact total_degree_mul_le_of_add_le (ideal_tuple_pow (m.map_zeta_ratio_inv_action _) n) dp)
  exact ⟨n, f, isIntegral_algebraMap_iff.1 (r.symm ▸ v'), d, (h.iff d).1 ((mul_comm _ _).trans r.symm)⟩
theorem level_realization_of_backward_orbit (v : ThresholdIndexedPath M) (L : Sig_100 (D' := D) o 1 M A) (u : a ∈ W.B V.toSubring M i) : ∃ j, ∃ f ∈ m.B V A, T.ideal_tuple_condition j f ∧ e f = a := by
  obtain ⟨j, f, p, q, rfl⟩ := exists_integral_tuple_lift t h u.2
  refine ⟨j, f, m.sum_smul_div_pow_mem.2 ⟨fun g k => local_inclusion_injective (((h.iff (ideal_tuple_condition_action q)).2 ?_).symm.trans ((h.iff q).2 rfl)), p⟩, q, rfl⟩
  rw [← (exists_transcendence_basis_with_denominator L).1 u.1 _ (inv_mem k), weighted_product_coordinate_map_1 t h (lei_101 t.is.1 v L (inv_mem k)), inv_inv]
omit t h
theorem polynomial_bound_of_canonical_heights : form_zero_locus_characterization := fun _ _ _ _ _ _ m _ _ _ _ _ _ t _ _ n _ =>
  let ⟨_, h⟩ := exi_112 t n
  ⟨⟨fun u => let ⟨j, f, p, q, r⟩ := exists_homogeneous_lift_2 t h u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ evaluation_mem_valuation_subring t h f p⟩,
    ⟨fun u => let ⟨j, f, p, q, r⟩ := exists_integral_tuple_lift t h u; ⟨j, f, m.sum_smul_div_pow_mem.2 ⟨mem_bottom_fixed_space f, p⟩, q, (h.iff q).2 r⟩,
      fun ⟨_, _, p, q, r⟩ => (h.iff q).1 r ▸ error_successor_interlacing t h (m.sum_smul_div_pow_mem.1 p).2⟩, fun _ _ v L =>
    ⟨fun u => let ⟨j, f, p, q, r⟩ := level_realization_of_backward_orbit t h v L u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ backward_orbit_level_relation t h v L f p⟩⟩

end finite_scale_index.extended_lie_algebra.log_product_ratio_le_matrix_bound
