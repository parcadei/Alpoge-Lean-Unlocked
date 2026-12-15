import P.TaggedMatrixFamilyCondition_M70318

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_measure_bound_condition_1
open finite_scale_index finite_scale_index.BinaryPolynomial_1 finite_scale_index.BinaryPolynomial_1.W Matrix Module finite_scale_index.L Filter
open finite_scale_index.Lie (Sub)

variable {n c₀ : ℕ} {L : IntegralLieBracket n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
local notation3 "∀* "(...)", "r:(scoped p => Filter.Eventually p (hyperfilter ℕ : Filter ℕ)) => r
section
variable {q : (ℕ → ℂ) →+* K} {hs : Function.Surjective q} {hq : ∀ a b, q a = q b ↔ ∀* k, a k = b k}
  {O : ℕ → ValuationSubring ℂ} {β : ℕ → ℂ}
set_option maxHeartbeats 800000 in
include hs hq in
theorem exists_ultraproduct_field_maps (bifiltration_and_deriv_compatibility_of_over : lie_algebra_eq_and_is_killing) {J} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {U : ℕ → WeightedIrreducibilityBounds n ℂ} (d : ∀ k, Loc L ι c₀ (O k) (β k) (U k)) (s : ∀ k, idempotent_off_diagonal_block_condition (d k))
    (hQ : ∀ r : ℚ, ∀* k, β k * r ∈ O k) : ∃ k, EquivariantThetaMap L (O k) (β k ^ (k + 1)) (U k) := by_contra fun h => by
  simp only [EquivariantThetaMap, not_exists, not_forall] at h
  choose x x1 deformed_anticommutator cubic_parameter_bound using h
  have hβ := fun k => (d k).exists_universal_support_polynomial.1
  have z : ∀ k, β k ≠ 0 := fun k z => cubic_parameter_bound k fun i => by simp [z]
  have := charZero_of_injective_ringHom (q.comp (Pi.constRingHom ℕ ℂ)).injective
  have := hypersurface_bound_of_jacobian hs
  replace hQ : ∀ r : ℚ, (r : K) ∈ ring hs hq hβ := fun r =>
    ⟨_, ⟨1, by simpa using hQ r⟩, map_ratCast (q.comp (Pi.constRingHom ℕ ℂ)) r⟩
  have := charZero_of_injective_ringHom ((IsLocalRing.residue _).comp ((Rat.castHom K).codRestrict _ hQ)).injective
  have s1 : ∀ {M : Type} [MulAction ℂ M] k j (a : M), β k • β k ^ j • a = β k ^ (j + 1) • a := fun k j a => by
    rw [pow_succ', mul_smul]
  refine (mem_ring_iff_uniform_scaling (hs := hs) (hq := hq) (hβ := hβ) (x := x)).not.2 (fun ⟨j, h⟩ => ?_) fun i => by_contra fun ht => ht ?_
  · obtain ⟨k, a, b⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).exists
    exact cubic_parameter_bound k fun i => ackermann_iterate_bound hβ (Nat.le_succ_of_le b) (a i)
  choose 𝔱 t1 t2 matrix_submodule_bound_combined using fun k => (d k).tor.2.2
  choose f f1 f2 using fun k => exists_spanning_family_in_set (S := {z ∈ (d k).Z | IntegralMatrixRealization c₀ (ad L ℂ z)}) ⟨zero_mem _, by
    rw [IntegralMatrixRealization, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [ad_zero_2]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : complex_coordinate_condition n K →ₗ[K] Matrix ι ι K, ∀ y, ρ (u q y) = matrix_sequence_hom q fun k => (d k).ρ (y k) :=
    ⟨Fintype.linearCombination K fun p => matrix_sequence_hom q fun k => (d k).ρ (Pi.single p 1), fun y => (sum_smul_sequence_hom q y _).trans
      (congrArg _ (funext fun k => by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']))⟩
  let g : (∀ k, (d k).Γ) →* GL (Fin n) K × GL ι K := .prod
    (MonoidHom.toHomUnits ⟨⟨fun γ => matrix_sequence_hom q fun k => (γ k).1.1, map_one (matrix_sequence_hom q)⟩, fun _ _ => map_mul (matrix_sequence_hom q) _ _⟩)
    (MonoidHom.toHomUnits ⟨⟨fun γ => matrix_sequence_hom q fun k => (γ k).1.2, map_one (matrix_sequence_hom q)⟩, fun _ _ => map_mul (matrix_sequence_hom q) _ _⟩)
  refine one_mul (u q x i) ▸ uniform_bound_of_projective_generators (hs := IsLocalRing.residue_surjective) bifiltration_and_deriv_compatibility_of_over blo_104 hQ ht (c₀ := c₀) ⟨optional_place_transition hs (d · |>.Z),
    optional_place_transition hs (d · |>.𝔢), optional_place_transition hs (d · |>.𝔰), fun χ => matrix_sequence_hom q fun k => (d k).e χ, ρ, g.range, ⟨⟨spectral_condition_transition hq (d · |>.has_deriv_at_compressed_det.is_semisimple_ad_of_commuting.1),
      spectral_condition_transition hq (d · |>.has_deriv_at_compressed_det.is_semisimple_ad_of_commuting.2.1), spectral_condition_transition hq (d · |>.has_deriv_at_compressed_det.is_semisimple_ad_of_commuting.2.2.1), (optional_place_transition_le (d · |>.has_deriv_at_compressed_det.is_semisimple_ad_of_commuting.2.2.2)).trans map_mem_sup.ge⟩,
      ?_, ?_, (valuation_map_surjective hs).forall.2 fun a => ?_⟩, ⟨.map _ ⟨⟨fun χ => funext fun k => (d k).tor.1.idem χ, fun χ ψ e =>
        funext fun k => (d k).tor.1.ortho e⟩, funext fun k => (Finset.sum_apply k _ _).trans (d k).tor.1.complete⟩,
      fun χ => (congrArg (complex_matrix_condition_9 _) (one_smul K _)).mpr <| matrix_condition_iff_eventually_scaled.2 ⟨1, .of_forall fun k => (pow_one (β k)).symm ▸ (d k).tor.2.1 χ⟩, optional_place_transition hs 𝔱,
      optional_place_transition_le t1, ?_, ?_⟩, ⟨one_mem _, ?_⟩, ⟨?_, ?_⟩, ?_⟩ (show WeightReflectionOrbit _ (fun γ : g.range => γ.1.2.1) (ρ '' optional_place_transition hs U)
        from fun W => ?_) _ ⟨x, .of_forall x1, rfl⟩ ?_ i
  · rw [map_mem_sup, map_mem_sup]
    constructor <;> rintro _ ⟨a, p, rfl⟩
    exacts [(compatible_locus_iff_eventually hq).2 (p.mono fun k => (d k).has_deriv_at_compressed_det.adjoint_commutator_estimate.1 _), (compatible_locus_iff_eventually hq).2 (p.mono fun k => (d k).has_deriv_at_compressed_det.adjoint_commutator_estimate.2 _)]
  · rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => f2 k _ ((d k).has_deriv_at_compressed_det.int m)).choice
    rw [← (mul_vec_eq_derivative_sum hq (x := ∑ i, (c · i) • (f · i))).2 (e.mono fun k a =>
      (Finset.sum_apply k _ fun i => (c · i) • (f · i)).trans a), map_sum]
    refine sum_mem fun i _ => map_smulₛₗ (u q) _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, .of_forall fun k => (f1 k i).1, rfl⟩, (congrArg (IntegralMatrixRealization c₀) (ad_sequence q (f · i))).mpr ?_⟩)
    exact (aeval_int_map (matrix_sequence_hom q) (fun k => ad L ℂ (f k i)) (residue_factors_through_zmod c₀)).trans ((congrArg (matrix_sequence_hom q) (funext fun k =>
      (aeval_int_map (Pi.evalRingHom (fun _ => transform_compatible n ℂ) k) (fun k => ad L ℂ (f k i)) _).symm.trans (f1 k i).2)).trans (map_zero _))
  · rw [map_mem_sup, map_mem_sup, compatible_locus_iff_eventually hq, compatible_locus_iff_eventually hq]
    exact fun p => p.mono fun k => (d k).has_deriv_at_compressed_det.fx _
  · rintro _ ⟨a, p, rfl⟩ c
    exact ⟨a, ((compatible_locus_iff_eventually hq).1 c).mp (p.mono fun k => t2 k _), rfl⟩
  · rw [map_mem_sup]
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (matrix_submodule_bound_combined k _ m)).choice
    exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨u q c, (sum_smul_sequence_hom q c _).trans (((matrix_sequence_eq_iff_eventually hq).2 e).trans (ad_sequence q a).symm)⟩
  · rintro _ ⟨y, p, rfl⟩ h
    choose a a1 a2 a3 using fun k => exists_integral_tuple_of_valuation_bounds (O := O k) LinearMap.id (fun _ h => h) (d k).𝔢
      (dotProductBilin ℂ ℂ (y k) ∘ₗ (scaled_mul_mem_filtration L ℂ).mulVecLin)
    obtain ⟨j, r⟩ := mem_iff_sub_const_bounded.1 (ultraproduct_pairing_eq q y a ▸ h _ ⟨a, .of_forall a1, rfl⟩ (mem_ring_iff_uniform_scaling.2 ⟨0, .of_forall (by simpa using a2)⟩))
    exact (congrArg (GeneratedFunctionAlgebra _) (one_smul K _)).mpr <| mem_ring_iff_uniform_scaling.2 ⟨j + 1, p.mp (r.mono fun k v w => s1 k j (y k) ▸ (d k).exists_universal_support_polynomial.2 _
      (Submodule.smul_mem _ _ w) fun b m l => smul_dotProduct (β k ^ j) (y k) _ ▸ a3 k _ v b m l)⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, r, rfl⟩ e
    rw [hρ, hρ, matrix_sequence_eq_iff_eventually hq] at e
    exact (mul_vec_eq_derivative_sum hq).2 (e.mp (r.mp (p.mono fun k v w => (d k).rep.1 v w)))
  · rintro _ ⟨y, p, rfl⟩
    rw [one_smul, hρ]
    have v := fun j => p.mono fun k w => (d k).rep.2 _ (Submodule.smul_mem _ (β k ^ j) w)
    simp only [map_smul, s1] at v
    refine ⟨?_, fun h => (mem_ring_iff_uniform_scaling.1 h).elim fun j r => matrix_condition_iff_eventually_scaled.2 ⟨j + 1, r.mp ((v j).mono fun k w => w.2.1)⟩, fun h => ?_⟩
    · rintro _ ⟨b, r, rfl⟩
      rw [Lie.exists_integral_commutator_expansion, ad_ultraproduct, hρ, hρ, ← map_mul, ← map_mul, ← map_sub, matrix_sequence_eq_iff_eventually hq]
      exact r.mp (p.mono fun k w => ((d k).rep.2 _ w).1 _)
    choose A a1 a2 a3 using fun k => exists_integral_tuple_of_valuation_bounds (O := O k) (κ := ι × ι) (LinearMap.pi fun p => entryLinearMap ℂ ℂ p.1 p.2)
      (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) ((U k).map (d k).ρ)
      (traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ ((d k).ρ (y k)))
    choose a a1 e using a1
    obtain rfl := funext e
    have := h _ ⟨a, .of_forall a1, rfl⟩
    rw [hρ, trace_matrix_sequence_mul] at this
    obtain ⟨j, r⟩ := mem_iff_sub_const_bounded.1 (this (matrix_condition_iff_eventually_scaled.2 ⟨0, .of_forall fun k i j => mul_mem (pow_mem (hβ k) 0) (a2 k (i, j))⟩))
    exact matrix_condition_iff_eventually_scaled.2 ⟨j + 1, r.mp ((v j).mono fun k w r => w.2.2 fun b m l => by
      rw [smul_mul_assoc, trace_smul]; exact a3 k _ r _ ⟨b, m, rfl⟩ fun p => l p.1 p.2)⟩
  · rintro _ ⟨γ, rfl⟩
    have v := fun k => (d k).grp _ (γ k).2
    refine ⟨matrix_condition_iff_eventually_scaled.2 ⟨0, .of_forall (by simpa using fun k => (v k).1)⟩,
      matrix_condition_iff_eventually_scaled.2 ⟨0, .of_forall (by simpa using fun k => (v k).2.1)⟩, ?_⟩
    rintro _ ⟨y, p, rfl⟩
    change matrix_sequence_hom q _ *ᵥ _ ∈ _ ∧ (_ → matrix_sequence_hom q _ *ᵥ _ ∈ _) ∧ matrix_sequence_hom q _ * _ = ρ (matrix_sequence_hom q _ *ᵥ _) * matrix_sequence_hom q _
    rw [matrix_sequence_mul_vec, hρ, hρ, map_mem_sup, mem_extended_matrix_subspace_1 hq, mem_extended_matrix_subspace_1 hq, mem_extended_matrix_subspace_1 hq, ← map_mul, ← map_mul, matrix_sequence_eq_iff_eventually hq, ← Ultrafilter.eventually_imp,
      ← eventually_and, ← eventually_and]
    exact p.mono fun k => (v k).2.2 _
  · obtain ⟨e, e1, e2⟩ := exists_nsmul_mem_lattice_span (ring hs hq (β := 1) fun k => one_mem (O k)) LinearMap.id (fun _ h => h) W
    obtain ⟨E, hE⟩ : ∃ E, matrix_sequence_hom q E = (of e)ᵀ := (hs.comp_left.comp_left (of e)ᵀ).elim fun E r =>
      ⟨fun k => of fun i j => E i j k, Matrix.ext (congrFun₂ r)⟩
    have v : ∀ w, matrix_sequence_hom q E *ᵥ w = ∑ p, w p • e p := fun w => hE ▸ (mulVec_transpose _ _).trans (vecMul_eq_sum _ _)
    have v1 := fun w => (v w).symm ▸ sum_mem fun p _ => W.smul_mem (w p) (e1 p).1
    have v2 := fun w m => (v w).trans (e2 w m).symm
    obtain ⟨_, h_loc_17204⟩ := (matrix_condition_iff_eventually_scaled (hs := hs) (hq := hq) (β := 1) (hβ := fun k => one_mem (O k)) (X := E)).1
      (by rw [hE]; exact fun i j => (e1 j).2 i)
    simp only [Pi.one_apply, one_pow, one_smul] at h_loc_17204
    have k : ∀ X, (1 - matrix_sequence_hom q E) * matrix_sequence_hom q X * matrix_sequence_hom q E = matrix_sequence_hom q ((1 - E) * X * E) := fun X => by
      rw [map_mul, map_mul, map_sub, map_one]
    refine ⟨_, matrix_condition_iff_eventually_scaled.2 ⟨0, by simpa using h_loc_17204⟩, v1, v2, g.rangeRestrict_surjective.comp_left.forall.2 fun σ a => ?_⟩
    rintro _ ⟨_, ⟨y, p, rfl⟩, rfl⟩ l
    rw [hρ] at l ⊢
    obtain ⟨j, l⟩ := matrix_condition_iff_eventually_scaled.1 l
    rw [k]
    refine (mem_sequence_iff z).2 fun j' => ?_
    filter_upwards [p, l, h_loc_17204, (matrix_sequence_eq_iff_eventually hq (X := E * E)).1 ((map_mul _ _ _).trans (ext_iff_mulVec.2 fun w =>
      (mulVec_mulVec _ _ _).symm.trans (v2 _ (v1 w)))), map_eval_two_eq_projection (P := fun k (γ : (d k).Γ) => ∃ i,
        (1 - E k) * ((σ i k)⁻¹ * γ).1.2.1 * E k ∈ cont_diff_at_smul_fderiv_apply (O k) (pow_ne_zero (j + 1 + j') (z k)) ∧
        (1 - E k) * (γ⁻¹ * σ i k).1.2.1 * E k ∈ cont_diff_at_smul_fderiv_apply (O k) (pow_ne_zero (j + 1 + j') (z k))) fun γ => by
      obtain ⟨i, a⟩ := a (g.rangeRestrict γ)
      simp only [Function.comp, ← map_inv, ← map_mul] at a
      exact (((mem_sequence_iff z).1 ((congrArg (RelativelyClosedPullbackField _) (k fun k => (((σ i)⁻¹ * γ) k).1.2)).mp a.1) _).and ((mem_sequence_iff z).1
        ((congrArg (RelativelyClosedPullbackField _) (k fun k => ((γ⁻¹ * σ i) k).1.2)).mp a.2) _)).mono fun k a => ⟨i, a⟩] with k p l h_loc_17204 eval_product_coeff_relation a i j₁
    have := s k _ _ _ h_loc_17204 eval_product_coeff_relation (σ · k) a _ (Submodule.smul_mem _ _ p) (map_smul (d k).ρ _ _ ▸ l) i j₁
    rw [map_smul, s1, mul_smul_comm, smul_mul_assoc, pow_add _ _ j', Matrix.smul_apply, smul_eq_mul, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  rintro _ ⟨a, p, rfl⟩ h
  exact ultraproduct_pairing_eq q x a ▸ mem_iff_sub_const_bounded.2 ((mem_ring_iff_uniform_scaling.1 h).imp fun j r => r.mp (p.mono fun k v w => by
    simpa [mulVec_smul] using deformed_anticommutator k _ (Submodule.smul_mem _ (β k ^ j) v) w))
end
theorem equivariant_theta_map_bound (bifiltration_and_deriv_compatibility_of_over : lie_algebra_eq_and_is_killing) (blo_104 : (homogeneous_system_of_integral_extension L).Nonempty) : ∃ c : ℕ, ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), idempotent_off_diagonal_block_condition d →
    EquivariantThetaMap L O ((c.factorial * β) ^ c) U := by_contra fun h => by
  simp only [not_exists, not_forall] at h
  choose O β U d s h using fun k => h (k + 1)
  refine (exists_ultraproduct_field_maps (q := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (hs := Quotient.mk_surjective) (hq := fun _ _ => Germ.coe_eq)
    bifiltration_and_deriv_compatibility_of_over blo_104.choose_spec (fun k => up (d k) (natCast_mem _ (k + 1).factorial)) (fun k => (s k).up _) fun r => Nat.hyperfilter_le_atTop
        ((eventually_ge_atTop r.den).mono fun k l => ?_)).elim h
  obtain ⟨m, e⟩ := Nat.dvd_factorial r.den_pos (Nat.le_succ_of_le l)
  rw [e, show ((r.den * m : ℕ) : ℂ) * β k * r = m * β k * r.num by
    rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]; push_cast; ring]
  exact mul_mem (mul_mem (natCast_mem _ _) (d k).exists_universal_support_polynomial.1) (intCast_mem _ _)

theorem tagged_matrix_uniform_bound.mono {F G : ℕ → ℕ} (h : tagged_matrix_uniform_bound F) (l : F ≤ G) : tagged_matrix_uniform_bound G := fun n L ι _ _ c₀ R b h1 h2 h3 h4 blo_104 =>
  (h n L ι c₀ R b h1 h2 h3 h4 blo_104).imp fun _ p => ⟨p.1.trans (l R), p.2⟩
theorem valuation_growth_of_admissible_growth (bifiltration_and_deriv_compatibility_of_over : lie_algebra_eq_and_is_killing) (v2 : PolynomialMethods.K.paired_coordinate_map_2) {F : ℕ → ℕ} (lF : id ≤ F) (transfer_definable_iff_from_distinguished_model : admissible_growth F) : tagged_matrix_uniform_bound (A 1 ∘ F) :=
    fun n L ι _ _ c₀ R b h1 h2 h3 h4 blo_104 => by
  obtain ⟨c, h⟩ := equivariant_theta_map_bound (ι := ι) (c₀ := c₀) bifiltration_and_deriv_compatibility_of_over blo_104
  refine ⟨_, le_rfl, fun O β U d s x p q i => by_contra fun t => t ?_⟩
  exact v2 _ _ O c (b.trans (lF R)) (transfer_definable_iff_from_distinguished_model n L ι c₀ R b h1 h2 h3 h4) (fun x y u u' a a' m => subspace_weight_iff_projective_residue.2 ((subspace_weight_iff_projective_residue.1 m).exists_adjoin_coeffs_of_valuation_cover
    ((O.valuation_le_one_iff _).1 a.le) ((O.valuation_le_one_iff _).1 a'.le))) (fun β _ y m => by
      obtain ⟨U, d, s, x, p, q, i, rfl : y = _⟩ := subspace_weight_iff_projective_residue.1 m
      exact h O β U _ s x p q i) β d.exists_universal_support_polynomial.1 _ (subspace_weight_iff_projective_residue.2 ⟨U, d, fun _ z _ => projective_image_valuation _ (finite_index_homogeneous_relation s) z t, x, p, q, i, rfl⟩)
theorem legendre_parameter (k : ℕ) : id ≤ A k := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k
theorem stable_field_bound (bifiltration_and_deriv_compatibility_of_over : lie_algebra_eq_and_is_killing) (v2 : PolynomialMethods.K.paired_coordinate_map_2) {F : ℕ → ℕ} (g : GradedFractionGenerators F) (transfer_definable_iff_from_distinguished_model : admissible_growth F) : tagged_matrix_uniform_bound (mem_succ_of_bounded_iteration F) :=
  have lF : id ≤ F := (legendre_parameter 9).trans g.le
  (valuation_growth_of_admissible_growth bifiltration_and_deriv_compatibility_of_over v2 lF transfer_definable_iff_from_distinguished_model).mono fun R => ((legendre_parameter 8 _).trans (g.le (F R))).trans ((Function.id_le_iterate_of_id_le lF 97 _).trans_eq
    (Function.iterate_add_apply F 97 2 R).symm)

end PolynomialMethods.prime_measure_bound_condition_1
