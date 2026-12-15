import P.ExistsRingModelOfGaloisRatFunc_M85035
import P.FiniteConjugatesOfIntegralTuple_M14735
import P.PairedRepresentationBounds_M00384

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.I
open Filter Topology Matrix MvPolynomial
open SiegelGeometry.holds_for_admissible_forms SiegelGeometry.scalar_extension_condition_1
variable {g M : ℕ}

def level_subgroup (g M : ℕ) : Subgroup (GermExpressionBound g) := trace_span_of_paired_scalars g M ⊓ (((Int.castRingHom (ZMod 4)).mapMatrix :
  upper_half_plane_relation g ℤ →+* upper_half_plane_relation g (ZMod 4)).toMonoidHom.comp (symplecticGroup (Fin g) ℤ).subtype).ker

theorem mem_level_subgroup_iff {γ : GermExpressionBound g} : γ ∈ level_subgroup g M ↔ γ ∈ trace_span_of_paired_scalars g M ∧ congruent_at_prime 4 γ.1 1 := and_congr_right' (by
  change (Int.castRingHom (ZMod 4)).mapMatrix γ.1 = 1 ↔ _
  rw [← map_one (Int.castRingHom (ZMod 4)).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd _ 4)

theorem invariant_form_coefficient_injective (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (a2 : SiegelGeometry.binary_lie_comparison_property) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) {𝒯} (lv : Sig_100 g M 𝒯) {c₀ : FiniteRelationWitnesses g M} {T v v'} (h : v ∈ characteristic_locus M c₀ T)
    (h' : v' ∈ characteristic_locus M c₀ T) (e : invariant_form_coefficient M c₀ T v = invariant_form_coefficient M c₀ T v') : ∃ γ ∈ level_subgroup g M, v' = act_on_analytic_coordinates γ v := by
  have st := (a2 g M 𝒯 lv).1
  obtain ⟨-, h4, _, _, _, -, -, -, -, -, b⟩ := lv
  obtain ⟨γ, hγ, e⟩ := b.sep _ h.1 _ h'.1 ⟨_, div_ne_zero h'.2.1 h.2.1, funext fun c => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← div_eq_iff h'.2.1]
    exact (congrFun e (some c)).symm⟩
  have d : ((4 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h4.mul_left 2)
  have k : ∀ τ ∈ exi_130 g, arithmeticAction_1 (-γ.1) τ = arithmeticAction_1 γ.1 τ := fun τ hτ => by
    obtain ⟨a, b, c, d⟩ := exists_square_decomposition_of_quartic g
    rw [a, a, show exists_derivation_over_algebraic_extension (-γ.1) = -1 * exists_derivation_over_algebraic_extension γ.1 by ext; simp [exists_derivation_over_algebraic_extension], ((d _ (b γ).1).2 τ hτ).2.2 _
      (SymplecticGroup.neg_mem (one_mem _)), (c _).2]
  replace e := (((deriv_eq_sub_base_value g).2.1 v').1.symm.trans (congrArg scalar_tower_polynomial_comparison e))
  obtain c | c := b.symplectic_phase_eq γ hγ
  · exact ⟨γ, mem_level_subgroup_iff.2 ⟨hγ, fun i j => d.trans (c i j)⟩, e⟩
  · refine ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, mem_level_subgroup_iff.2 ⟨(st _).2 fun τ hτ => (k τ hτ).symm ▸
      (st γ).1 hγ τ hτ, fun i j => ?_⟩, e.trans (congrArg scalar_tower_polynomial_comparison (k _ h.1).symm)⟩
    have := (d.trans (c i j)).neg_right
    rwa [← Matrix.neg_apply, sub_neg_eq_add, neg_add'] at this

theorem mem_characteristic_locus_of_ne_zero (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) {c₀ : FiniteRelationWitnesses g M} {T : Finset (FiniteRelationWitnesses g M)} (hT : T.card = 4 ^ g) {τ} (h : τ ∈ exi_130 g)
    (h0 : number_field_evaluation_estimate M τ c₀ ≠ 0) {x} (e : tangent_minor_cross_identity M c₀ τ = x) (hx : ∀ c ∈ T, x c ≠ 0) :
    scalar_tower_polynomial_comparison τ ∈ characteristic_locus M c₀ T ∧ invariant_form_coefficient M c₀ T (scalar_tower_polynomial_comparison τ) = fun o => o.elim (∏ c ∈ T, x c)⁻¹ x := by
  have s := (deriv_eq_sub_base_value g).1 τ h
  subst e
  refine ⟨⟨show sym (scalar_tower_polynomial_comparison τ) ∈ exi_130 g from s.symm ▸ h, s.symm ▸ h0, s.symm ▸ Finset.prod_ne_zero_iff.2 fun c hc =>
    (div_ne_zero_iff.1 (hx c hc)).1⟩, funext fun o => ?_⟩
  simp only [invariant_form_coefficient, s, tangent_minor_cross_identity, exists_bounded_eliminant_of_invariant_family, Finset.prod_div_distrib, Finset.prod_const, hT, inv_div]

theorem eventually_closed_projective_embedding_1 {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ Y : ℕ in atTop, ClosedProjectiveEmbedding f Y (2 ^ Y) := by
  obtain ⟨D, B, h⟩ : ∃ D B, ClosedProjectiveEmbedding f D B := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_, _, ClosedProjectiveEmbedding.C a⟩
    | add p q hp hq =>
      obtain ⟨D, B, h⟩ := hp
      obtain ⟨D', B', h'⟩ := hq
      exact ⟨_, _, (h.mono (le_max_left D D') le_rfl).add (h'.mono (le_max_right D D') le_rfl)⟩
    | mul_X p i hp => obtain ⟨D, B, h⟩ := hp; exact ⟨_, _, h.mul (ClosedProjectiveEmbedding.X i)⟩
  filter_upwards [eventually_ge_atTop D, (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_ge_atTop B] with Y h1 h2 using h.mono h1 h2

theorem zero_free_polydisc_rename {σ τ : Type} {f : MvPolynomial σ ℤ} {D B} (h : ClosedProjectiveEmbedding f D B) (k : σ → τ) :
    ClosedProjectiveEmbedding (rename k f) D B := fun t ρ h1 h2 => aeval_rename k t f ▸ h _ ρ h1 fun i => h2 _

theorem size (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {D Y : ℕ} (h : ClosedProjectiveEmbedding f D (2 ^ D))
    (hY : (Fintype.card σ + 1) * D ≤ Y) : Pol_100 Y f := by
  classical
  obtain ⟨a, b⟩ := p1 σ f D _ h
  refine ⟨Nat.cast_le.2 (a.trans (le_trans (by nlinarith) hY)),
    (Finset.sum_le_card_nsmul _ _ _ fun μ _ => b μ).trans (le_trans ?_ (Real.exp_le_exp.2 (Nat.cast_le.2 hY)))⟩
  have := Finset.card_le_card_of_injOn (s := f.support) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
    (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ hμ => Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range_succ_iff.2 ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree f i).trans a)))
    DFunLike.coe_injective.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this
  rw [nsmul_eq_mul, Nat.cast_mul, Real.exp_nat_mul, pow_succ]
  refine mul_le_mul ((Nat.cast_le.2 this).trans ?_) ?_ (by positivity) (by positivity)
  · push_cast
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two (R := ℝ) ▸ Real.add_one_le_exp 1) _

section
variable {L : Type} [Field L] [CharZero L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L} {ev : divisor_section_space_1 T →+* ℂ}

def TorusCoordinateRealization (T : Fin (n + 1) → L) (ξ : Fin m → L) : Set ((Option (Fin n) → ℂ) × (Fin m → ℂ)) :=
  {x | ∃ φ : divisor_section_space_1 T →+* ℂ, x.1 = bounded_weighted_family_estimate (fun i => val φ (T i)) ∧ ∀ i, x.2 i = val φ (ξ i)}

theorem is_closed_of_projective_image (matrix_lattice_of_coprime_level : scalar_extension_condition_1.intermediate_field_matrix_condition_4) (h : ProjectiveImageCriterion S X Z T ξ ev N) : IsClosed (TorusCoordinateRealization T ξ) := by
  choose G _ hG using h.poly
  have a1 := coordinate_mem_divisor_section_space h
  let j : MvPolynomial (Fin m) ℚ →+* divisor_section_space_1 T := (aeval ξ : _ →ₐ[ℚ] L).toRingHom.codRestrict (divisor_section_space_1 T) fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using rat_cast_mem T a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using a1 i)
  have wed_100 : ∀ (φ : divisor_section_space_1 T →+* ℂ) i, φ (j (MvPolynomial.X i)) = val φ (ξ i) := fun φ i =>
    (val_eq_hom φ _).symm.trans (congrArg _ (aeval_X ξ i))
  have hT : ∀ (φ : divisor_section_space_1 T →+* ℂ) (s : Fin m → ℂ), (∀ i, s i = val φ (ξ i)) →
      (fun i => val φ (T i)) = fun i => aeval s (G i) := fun φ s h => funext fun i => by
    rw [← hG, place_aeval φ a1, funext h]
  have matrix_reduction_of_auxiliary_bounds : ∀ {R : Type} [CommRing R] [Algebra R ℂ] (f : MvPolynomial (Fin m) R),
      Continuous fun x : (Option (Fin n) → ℂ) × (Fin m → ℂ) => aeval x.2 f := fun f => by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact (continuous_eval _).comp continuous_snd
  convert (isClosed_eq continuous_fst (continuous_pi fun o => matrix_reduction_of_auxiliary_bounds (G ((finSuccEquiv n).symm o)))).inter
    (isClosed_biInter fun f (_ : f ∈ {f | j f = 0}) => isClosed_eq (matrix_reduction_of_auxiliary_bounds f) (continuous_const (y := 0)))
    using 1
  refine Set.ext fun x => ⟨fun ⟨φ, h1, h2⟩ => ⟨h1.trans (congrArg bounded_weighted_family_estimate (hT φ _ h2)), Set.mem_iInter₂.2
    fun f hf => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact (RingHom.congr_fun (ringHom_ext' (f := (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom) (g := φ.comp j)
      (Subsingleton.elim _ _) fun i => (aeval_X x.2 i).trans ((h2 i).trans (wed_100 φ i).symm)) f).trans
      ((congrArg φ hf).trans (map_zero φ))
  · obtain ⟨φ, hφ⟩ := matrix_lattice_of_coprime_level _ _ ℂ j (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom (fun a => by
      obtain ⟨p, p1, p2⟩ := (is_integral_adjoin_iff_monic_eval_eq_zero ((divisor_section_space_1 T).subtype.comp j)).2 fun O hO => mem_iff_forall_valuation_subrings.1 a.2 O
        (fun i => hG i ▸ aeval_mem_of_integral_coeffs O (fun k => by simpa [j] using hO (MvPolynomial.X k)) _)
        fun q => by simpa [j] using hO (C q)
      exact ⟨p, p1, Subtype.ext ((Polynomial.hom_eval₂ p j (divisor_section_space_1 T).subtype a).trans p2)⟩)
      fun f hf => by have := Set.mem_iInter₂.1 h2 f hf; exact this
    have := fun i => ((aeval_X (R := ℚ) x.2 i).symm.trans (RingHom.congr_fun hφ _).symm).trans (wed_100 φ i)
    exact ⟨φ, h1.trans (congrArg bounded_weighted_family_estimate (hT φ _ this).symm), this⟩

theorem is_transcendence_basis_sum_elim [IsAlgClosed L] (matrix_lattice_of_coprime_level : scalar_extension_condition_1.intermediate_field_matrix_condition_4) (op : intermediate_field_valuation_bound_7) (h : ProjectiveImageCriterion S X Z T ξ ev N) {Q : BlockNormalFormConditions (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : divisor_section_space_1 T →+* ℂ) k, residue_weighted_subobject (Q.P k) (bounded_weighted_family_estimate fun i => val φ (T i)) (val φ (ξ k)) = 0) {i K} (hK : 0 < K)
    (hi : ξ i ^ K = 1) : GaloisRigidEquations Q ({x | x.2 i = S i} ∩ TorusCoordinateRealization T ξ) := by
  classical
  have a1 := coordinate_mem_divisor_section_space h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (is_closed_of_projective_image matrix_lattice_of_coprime_level h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [bounded_weighted_family_estimate])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds (((Polynomial.nthRootsFinset K (1 : ℂ)).erase
          (S i)).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => (Finset.mem_erase.1 h).1 h0))))]
      with w ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩
    exact ⟨_, p2, by_contra fun h => projection_eq_of_bracket_eq_zero (Finset.mem_erase.2 ⟨h, (Polynomial.mem_nthRootsFinset hK _).2 (by
      rw [← valuation_bound_of_curve_expansion ψ (a1 i), hi, val_100])⟩), ψ, funext fun o => by simp [bounded_weighted_family_estimate, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_val_le_pow_mul_pow h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, bounded_weighted_family_estimate] using norm_le_pi_norm w (finSuccEquiv n l)

omit [CharZero L] in
theorem nz {I : PairedCoordinateIndices g M m} {t} (h : Is I X ξ t) (a1 : ∀ i, ξ i ∈ divisor_section_space_1 T) : ∃ R, finite_witness_condition R ∧ ∀ φ : divisor_section_space_1 T →+* ℂ,
    val φ (ξ I.z) ≠ 0 → ∀ j, ∀ c ∈ R, val φ (ξ (cond j I.u' I.u c)) ≠ 0 := by
  obtain ⟨R, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · have : ∀ (φ : divisor_section_space_1 T →+* ℂ) i (u : FiniteRelationWitnesses g M → Fin m), ξ i * ∏ c ∈ R, ξ (u c) = 1 →
        ∀ c ∈ R, val φ (ξ (u c)) ≠ 0 := fun φ i u e => by
      replace e := congrArg (val φ) e
      rw [residue_congr_mul φ (a1 _) (prod_mem fun _ _ => a1 _), has_value_at_prod φ _ fun _ _ => a1 _, val_100] at e
      exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    exact ⟨R, h.1, fun φ _ j => j.rec (this φ _ _ h.2.1) (this φ _ _ h.2.2.1)⟩
  · obtain ⟨-, h1, -, -, h2, -, h3, ⟨R, h4, h5⟩, -⟩ := h
    refine ⟨R, h4, fun φ h0 j c hc => ?_⟩
    obtain ⟨e1, e2⟩ := (h3 c (Finset.disjoint_left.1 h5 hc)).imp (congrArg (val φ)) (congrArg (val φ))
    rw [residue_congr_mul φ (a1 _) (a1 _), val_100] at e2
    rw [residue_congr_mul φ (pow_mem (a1 _) _) (a1 _), valuation_bound_of_curve_expansion φ (a1 _), valuation_bound_of_curve_expansion φ (a1 _)] at e1
    rw [show ξ (cond j I.u' I.u c) = ξ (I.u c) from j.rec rfl (h2 c)]
    exact ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ h0) (left_ne_zero_of_mul_eq_one e2))

theorem eval_rename_option_variables (t : Fin (n + 1) → ℂ) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    eval (bounded_weighted_family_estimate t) (complexify_polynomial_1 (rename_option_variables J)) = aeval t (MvPolynomial.X 0 * J) := by
  rw [complexify_polynomial_1, eval_map, rename_option_variables, eval₂_rename, show bounded_weighted_family_estimate t ∘ finSuccEquiv n = t from funext fun i => by simp [bounded_weighted_family_estimate]]
  rfl

end

def rel_101 {d e : Type} (h : MvPolynomial d ℂ) (𝒞 : Set ((d → ℂ) × (e → ℂ))) (c₀ : FiniteRelationWitnesses g M) (R : Finset (FiniteRelationWitnesses g M))
    (u : FiniteRelationWitnesses g M → e) : Set (conjugate_point_condition g d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ characteristic_locus M c₀ R ∧
    invariant_form_coefficient M c₀ R p.2.1 = fun o => o.elim (∏ c ∈ R, p.2.2 (u c))⁻¹ fun c => p.2.2 (u c)}

theorem flat_bound_of_surjective_tests (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (a2 : SiegelGeometry.binary_lie_comparison_property) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (c2 : holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws) (d1 : period_block_hom_condition) (d2 : analytic_differential_principle)
    (pr : paired_principal_open_realization) {𝒯} (lv : Sig_100 g M 𝒯) {L : Type} [Field L] [CharZero L] {m n X Y a : ℕ} {I : PairedCoordinateIndices g M m} {c₀ R}
    {T : Fin (n + 1) → L} {ξ : Fin m → L} {J} {Q : BlockNormalFormConditions (Option (Fin n)) (Fin m)} {𝒟}
    (bracket_quadratic_form_le : ¬MvPolynomial.X 0 ∣ J) (sz : Pol_100 Y (rename_option_variables J)) (dg : J.totalDegree ≤ Y)
    (eva_104 : Q.h = complexify_polynomial_1 (rename_option_variables J) ^ (a + 1)) (definable_exists_finite_coefficient_data : ∀ k, (Q.P k).natDegree ≤ X) (hY : X ^ Fintype.card (Fin m) ≤ Y)
    (definable_determinant_product_equations : ∀ (σ : L ≃ₐ[matrix_submodule T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ divisor_section_space_1 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * eval_int_mv_polynomial T J) ^ k)
    (b : GaloisRigidEquations Q 𝒟) (hD : ∀ p ∈ 𝒟, p.2 I.ζ = ex (1 / (8 * M ^ 2)) ∧ p ∈ TorusCoordinateRealization T ξ)
    (commuting_span_involution_bound : ∀ j, InvariantPrincipalOpenData (complexify_polynomial_1 (rename_option_variables J)) (rel_101 (complexify_polynomial_1 (rename_option_variables J)) 𝒟 c₀ R (cond j I.u' I.u)) (level_subgroup g M)) {w₀ s₀}
    {v₀ : Bool → invariant_forms_submodule g} (h0 : ∀ j, (w₀, v₀ j, s₀) ∈ rel_101 (complexify_polynomial_1 (rename_option_variables J)) 𝒟 c₀ R (cond j I.u' I.u)) :
    ∃ 𝒮 Γ ρ, AuxiliaryPolynomialBounds I c₀ T ξ Y J 𝒮 Γ ρ ∧ (w₀, pair_invariant_forms v₀, s₀) ∈ 𝒮 := by
  classical
  have h1 : ∀ {w}, eval w (complexify_polynomial_1 (rename_option_variables J)) ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [eva_104, map_pow]; exact pow_ne_zero _ h0
  obtain ⟨Γ', ρ, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := pr g _ _ _ _ _ (fun j => ⟨commuting_span_involution_bound j, fun p hp => hp.2.2.1.1⟩) fun x hx =>
    (b.inj c0 x (h1 hx)).imp fun W h => ⟨h.1, h.2.mono (by
      rintro y ⟨h, _, _, h'⟩; exact ⟨h, h'.2.1⟩)⟩
  obtain ⟨𝒮, hS, h_arg_10344⟩ := (exists_eq_right (p := fun S => InvariantPrincipalOpenData (complexify_polynomial_1 (rename_option_variables J)) S Γ')).2 r1
  have p2 : (w₀, pair_invariant_forms v₀, s₀) ∈ 𝒮 := h_arg_10344.superset ⟨_, rfl, h0⟩
  obtain ⟨Γ, g1, g2, lift_compatibility_of_intertwining⟩ := relation_height_data c2 h_le_2310 hS p2
  have sub := fun p (hp : p ∈ _) => h_arg_10344.subset (connectedComponentIn_subset 𝒮 (w₀, pair_invariant_forms v₀, s₀) hp)
  obtain ⟨-, -, -, pulled_back_operator_condition⟩ := d2 g
  refine ⟨_, Γ, fun j => (ρ j).comp (Subgroup.inclusion g1), ⟨bracket_quadratic_form_le, sz, dg, g2, fun p hp => ?_,
    fun γ p hp => ?_, isConnected_connectedComponentIn_iff.2 p2, ⟨fun p hp => (sub p hp).imp fun _ h => h.1,
      fun γ => r2 (Subgroup.inclusion g1 γ)⟩, fun γ hγ x y => ?_, fun j γ => mem_level_subgroup_iff.1 (add_le_mul_add_div j _), fun w => ?_,
    fun p hp => ?_, definable_determinant_product_equations⟩, mem_connectedComponentIn p2⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    exact e ▸ ((pulled_back_operator_condition v).2 fun j => (h j).2.2.1.1).1
  · obtain ⟨v, e, h⟩ := sub p hp
    have := fun j => ((h_le_2310 g (v j)).2 _ (((commuting_span_involution_bound j).mem _ (h j)).2 _ (add_le_mul_add_div j (Subgroup.inclusion g1 γ)))).2.1
    simp only [affine_height_le_of_pullback_vanishes, homogeneous_quotient_span_eq_iff, exists_rational_matrix_polynomials, e, ((pulled_back_operator_condition v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 (Subgroup.inclusion g1 γ)),
      (pulled_back_operator_condition _).1]
    exact ⟨this false, this true⟩
  · obtain ⟨f1, f2, -⟩ := d1 g
    obtain ⟨φ, map_ring_bifiltration_exp_mul_exp, -, -, lie_bracket_matrix_intertwine⟩ := f1 ℤ
    obtain ⟨i, p, rfl⟩ := f2 x
    obtain ⟨j, q, rfl⟩ := f2 y
    rw [r2 ⟨γ, g1 hγ⟩, ← map_ring_bifiltration_exp_mul_exp, ← map_one φ, ← map_sub, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine]
    split_ifs
    exacts [(mem_level_subgroup_iff.1 (add_le_mul_add_div j _)).2 p q, dvd_zero _]
  · obtain ⟨F, f1, f2⟩ := integral_coordinate_specialization Q definable_exists_finite_coefficient_data w
    generalize connectedComponentIn 𝒮 _ = 𝒞 at sub lift_compatibility_of_intertwining
    have f670928 := fun s => Classical.epsilon_spec (p := fun v => (w, v, s) ∈ 𝒞)
    refine ⟨(F.filter fun s => ∃ v, (w, v, s) ∈ 𝒞).image fun s => (Classical.epsilon fun v => (w, v, s) ∈ 𝒞, s),
      Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (f1.trans hY))),
      Finset.forall_mem_image.2 fun s hs => f670928 s (Finset.mem_filter.1 hs).2,
      fun q hq => ?_⟩
    have hq' := f670928 q.2 ⟨q.1, hq⟩
    obtain ⟨v, e, h⟩ := sub _ hq
    obtain ⟨v', e', h'⟩ := sub _ hq'
    choose δ s1 s2 using fun j => invariant_form_coefficient_injective exists_square_decomposition_of_quartic a2 deriv_eq_sub_base_value lv (h j).2.2.1 (h' j).2.2.1 ((h j).2.2.2.trans (h' j).2.2.2.symm)
    obtain ⟨γ, hγ⟩ := mul_pow_add_sq_le δ s1
    have : (Classical.epsilon fun v => (w, v, q.2) ∈ 𝒞, q.2) = exists_rational_matrix_polynomials γ.1 q := Prod.ext (e'.trans (by
      rw [exists_rational_matrix_polynomials, show q.1 = _ from e, ((pulled_back_operator_condition v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 γ)]
      exact congrArg pair_invariant_forms (funext fun j => hγ j ▸ s2 j))) rfl
    exact ⟨γ.1, lift_compatibility_of_intertwining _ γ.2 _ hq (this ▸ hq'), Finset.mem_image.2 ⟨q.2, Finset.mem_filter.2
      ⟨f2 (h1 (h true).1) _ (b.root _ (h true).2.1), q.1, hq⟩, this⟩⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    refine ⟨?_, (hD _ (h true).2.1).2⟩
    simp only [affine_height_le_of_pullback_vanishes, homogeneous_quotient_span_eq_iff, e, (pulled_back_operator_condition _).1]
    exact ⟨(h _).2.2.1.1, (h _).2.2.1.1, (h _).2.2.1.2.1, (h _).2.2.1.2.1, (hD _ (h true).2.1).1, fun c =>
      ⟨(congrFun (h false).2.2.2 (some c)).symm, (congrFun (h true).2.2.2 (some c)).symm⟩⟩

theorem local_orbit_comparison (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (a2 : SiegelGeometry.binary_lie_comparison_property) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (coeff_add_2 : holds_for_admissible_forms.weierstrass_arithmetic_condition_12) (c2 : holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws) (dot_product_singleton_words : holds_for_admissible_forms.lie_word_functionals) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring)
    (matrix_lattice_of_coprime_level : scalar_extension_condition_1.intermediate_field_matrix_condition_4) (d1 : period_block_hom_condition) (d2 : analytic_differential_principle) (pr : paired_principal_open_realization) (eqn : finite_equations_for_tangent_minor_image) (re : siegel_family_number_field_valuation_condition) (exists_polynomial_relations_of_integral : valuation_restriction_neighborhood_condition) (op : intermediate_field_valuation_bound_7) : matrix_growth_condition_1 :=
    fun g M m n lv => by
  classical
  choose 𝓔 decode_assignment E2 using eqn g M lv
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨nat_matrix_to_real, R⟩ := re m
  obtain ⟨c, Eq⟩ := exists_polynomial_relations_of_integral n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_closed_projective_embedding_1 (MvPolynomial.X (none : Option (FiniteRelationWitnesses g M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_closed_projective_embedding_1 f))
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * nat_matrix_to_real), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D int_109 => ?_⟩
  have deformed_anticommutator := D.two
  have local_congruence_of_intertwining : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * nat_matrix_to_real) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := coordinate_mem_divisor_section_space D.mod
  have arithmetic_polynomial_condition_5 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have is_term_eval_section : ∀ j, cond j τ' τ ∈ exi_130 g ∧ number_field_evaluation_estimate M (cond j τ' τ) c₀ ≠ 0 ∧
      tangent_minor_cross_identity M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have h_loc_10038 := D.loc.2.2.2.2.1
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self deformed_anticommutator).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : FiniteRelationWitnesses g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (deformed_anticommutator.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (local_congruence_of_intertwining (by omega)).trans int_109) _ (zero_free_polydisc_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le deformed_anticommutator fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      finite_conjugates_of_integral_tuple D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have definable_exists_of_reindexing : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_loc_15742 := fun Y (h : X ^ (c + 1) ≤ Y) => ((ClosedProjectiveEmbedding.X 0).mul definable_formula_exists_arrays).mono (definable_exists_of_reindexing.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := is_transcendence_basis_sum_elim matrix_lattice_of_coprime_level op D.mod (Q := Q) (fun φ i => normal_level_polynomial_bound φ i _ (by
    simp [residue_congr_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) arithmetic_polynomial_condition_5 (sub_eq_zero.1 (by
      simpa using R I.u _ mixed_anticommutator_eq_scaled_delta (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, h_loc_10038, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, h_loc_9356, h_loc_18714⟩ := nz D.ty a1
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := dot_product_singleton_words g M 𝒯 lv c₀ T₀ ((hT _).2 h_loc_9356)
  have n0 : ∀ p ∈ TorusCoordinateRealization T ξ, eval p.1 (complexify_polynomial_1 (rename_option_variables J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, eval_rename_option_variables, map_mul, aeval_X, e, residue_congr_mul φ (a1 _) (aeval_mem_of_integral_coeffs _ a1 G)] at h
    exact h2 _ ▸ h_loc_18714 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have commuting_span_involution_bound := fun j => b.exists_ring_model_of_galois_rat_func c0 coeff_add_2 h_le_2310 U (Γ := level_subgroup g M) (u1 ▸ inf_le_left) (by
    rw [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero]; exact fun _ h _ h' => invariant_form_coefficient_injective exists_square_decomposition_of_quartic a2 deriv_eq_sub_base_value lv h h') eva_104
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have ana_103 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => ana_103 _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => ana_103 _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← decode_assignment c₀ _ (is_term_eval_section j).1 (is_term_eval_section j).2.1 f hf, (is_term_eval_section j).2.2, ← h_loc_10038]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [place_aeval φ a1, ← funext h2, place_val_zero, aeval_rename] at this
        rw [← this, ← h_loc_10038, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, h_loc_9356, n0 p hp.2 h j⟩
      rw [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero]
      exact ⟨_, mem_characteristic_locus_of_ne_zero deriv_eq_sub_base_value h_loc_9356.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero] at commuting_span_involution_bound
  have p0 : (bounded_weighted_family_estimate fun i => val ev (T i), S) ∈ TorusCoordinateRealization T ξ := ⟨ev, rfl, fun i => (D.mod.eval_eq_quadratic_remainder i).symm⟩
  have p1' : eval (bounded_weighted_family_estimate fun i => val ev (T i)) (complexify_polynomial_1 (rename_option_variables J)) ≠ 0 := fun h => bracket_quadratic_form_le (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (h_loc_15742 Z ((local_congruence_of_intertwining (by omega)).trans int_109)) ((eval_rename_option_variables _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := flat_bound_of_surjective_tests exists_square_decomposition_of_quartic a2 deriv_eq_sub_base_value h_le_2310 c0 c2 d1 d2 pr lv bracket_quadratic_form_le (size p1 (zero_free_polydisc_rename (h_loc_15742 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self deformed_anticommutator).le) (local_congruence_of_intertwining (Nat.le_add_right _ _))))
    ((p1 _ J _ _ definable_formula_exists_arrays).1.trans (local_congruence_of_intertwining (by omega))) eva_104 definable_exists_finite_coefficient_data (local_congruence_of_intertwining (by rw [Fintype.card_fin]; omega)) definable_determinant_product_equations b
    (fun p hp => ⟨hp.1.trans h_loc_10038, hp.2⟩) commuting_span_involution_bound (v₀ := fun j => scalar_tower_polynomial_comparison (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, mem_characteristic_locus_of_ne_zero deriv_eq_sub_base_value h_loc_9356.1 (is_term_eval_section j).1 (is_term_eval_section j).2.1 (is_term_eval_section j).2.2 (n0 _ p0 p1' j)⟩
  have pulled_back_operator_condition := ((d2 g).2.2.2 fun j => scalar_tower_polynomial_comparison (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (pulled_back_operator_condition false)).trans ((deriv_eq_sub_base_value g).1 τ D.loc.1),
    (congrArg sym (pulled_back_operator_condition true)).trans ((deriv_eq_sub_base_value g).1 τ' D.loc.2.1), rfl⟩

end SiegelGeometry.weighted_degree_sequence_condition.I
