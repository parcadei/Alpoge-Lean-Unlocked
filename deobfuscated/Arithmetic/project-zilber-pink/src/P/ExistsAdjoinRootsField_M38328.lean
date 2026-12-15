import P.FinrankAdjoinLeCardOfGaloisLabels_M50748
import P.AevalZeroOfUniversalVanishing_M00649

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.Top.AbsoluteValueExtension
open Polynomial Finset IntermediateField Module
theorem exists_adjoin_roots_field (s : Finset BoundedLieFiltration) (n : ℕ) (cm : ∀ E ∈ s, Lie.complex_matrix_function_condition E) {r : ℕ} (mul_mem_both : n * n + n * s.sup (fun E => finrank ℚ E) + 4 ≤ r) (p : r.Prime) :
    ∃ E, E = adjoin ℚ ((evaluation_pair_mem_relation (n * n) (r ^ (n * n + 1)) ∪ (X ^ (4 * r) - C 1 : ℚ[X]).rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)) ∧ 3 < r ∧ Lie.complex_matrix_function_condition E ∧
      WeightFiltrationSplitting r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * finrank ℚ E' ≤ finrank ℚ E := by
  have mul_pow_add_sq_le : 0 < 4 * r := by omega
  let g : ℚ[X] := X ^ (4 * r) - C 1
  have scaled_observable_preserves_invariant_tensors : ∀ z : ℂ, z ∈ g.rootSet ℂ ↔ z ^ (4 * r) = 1 := fun z => by
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero mul_pow_add_sq_le 1)]; simp [sub_eq_zero]
  have re : ∀ a ∈ evaluation_pair_mem_relation (n * n) (r ^ (n * n + 1)), star a = a := fun a h => curve_eq_complexified_matrix (Set.mem_iUnion.1 h).choose_spec
  let S := (evaluation_pair_mem_relation (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)
  have fd : FiniteDimensional ℚ (adjoin ℚ S) := by
    have : Finite ↥(evaluation_pair_mem_relation (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) :=
      (Set.finite_iUnion fun _ => rootSet_finite _ _).union (rootSet_finite _ _)
    have := finiteDimensional_adjoin (K := ℚ) (S := evaluation_pair_mem_relation (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) fun a h =>
      IsAlgebraic.isIntegral (h.elim (fun h => ⟨_, mem_rootSet.1 (Set.mem_iUnion.1 h).choose_spec⟩) fun h => ⟨_, mem_rootSet.1 h⟩)
    have := fun E : s => (cm E.1 E.2).1
    rw [adjoin_union, adjoin_iUnion, iSup_congr fun E : s => adjoin_self ℚ E.1]
    infer_instance
  have u : ∀ z : ℂ, z ^ (4 * r) = 1 → z ∈ adjoin ℚ S := fun z h => subset_adjoin _ _ (.inl (.inr ((scaled_observable_preserves_invariant_tensors z).2 h)))
  refine ⟨adjoin ℚ S, rfl, by omega, ⟨fd, ⟨Complex.I, u _ (by rw [pow_mul, Complex.I_pow_four, one_pow]), by simp⟩,
    RationalBoxApproximation.exists_spanning_families_of_power_bound ?_⟩, fun ν nonarchimedean_sum_le_one_mul h f local_congruence_of_intertwining d a ha ε e => ?_, fun E hE => ⟨fun a h => subset_adjoin _ _ (.inr (Set.mem_iUnion.2 ⟨⟨E, hE⟩, h⟩)), ?_⟩⟩
  · rintro σ a ((h | h) | h)
    · have k : σ a ∈ evaluation_pair_mem_relation _ _ := Set.mem_iUnion.2 ⟨_, laurent_equiv_compatibility σ (Set.mem_iUnion.1 h).choose_spec⟩
      exact ⟨.inl (.inl k), by rw [re _ h, re _ k]⟩
    · have k : ∀ z ∈ g.rootSet ℂ, star z = z⁻¹ := fun z h =>
        (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one ((scaled_observable_preserves_invariant_tensors z).1 h) mul_pow_add_sq_le.ne')).symm
      exact ⟨.inl (.inr (laurent_equiv_compatibility σ h)), by rw [k _ h, k _ (laurent_equiv_compatibility σ h), map_inv₀]⟩
    · obtain ⟨E, h⟩ := Set.mem_iUnion.1 h
      exact ((cm E.1 E.2).2.2 σ a h).imp_left fun k => .inr (Set.mem_iUnion.2 ⟨E, k⟩)
  · obtain ⟨b, hb, l⟩ := exists_rat_approx_aeval_of_unit_deriv (m := n * n) nonarchimedean_sum_le_one_mul p h (by omega) local_congruence_of_intertwining (Nat.mul_le_mul d d) ha e
    exact ⟨b, adjoin.mono ℚ _ _ (fun _ k => .inl (.inl k)) hb, logarithmic_size_estimate re b hb, l⟩
  · have z := Complex.isPrimitiveRoot_exp r p.ne_zero
    have l := finrank_le_of_le_right (adjoin_simple_le_iff.2 (u _ (by rw [pow_mul', z.pow_eq_one, one_pow])))
    rw [adjoin.finrank (z.isIntegral p.pos).tower_top, ← cyclotomic_eq_minpoly_rat z p.pos, natDegree_cyclotomic,
      Nat.totient_prime p] at l
    have := Nat.mul_le_mul_left n (le_sup (f := fun E : BoundedLieFiltration => finrank ℚ E) hE)
    omega
end finite_scale_index.Top.AbsoluteValueExtension
namespace finite_scale_index.ValuationLinearAlgebra.IntegralSubmodule
open Matrix Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.MatrixNorm_1 finite_scale_index.Top.IntegralMatrices_2 Submodule
open integral_matrix_polynomial_bound (root_coroot_compatibility ContainsSpecialLinear_1)
set_option maxSynthPendingDepth 3 in
theorem injective_lie_intertwining (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (sp : fib_100.tagged_matrix_inverse_separation_condition) {D : IsHypersurfacePresentation} {c 𝔱 U} (b : ContainsSpecialLinear_1 D c 𝔱) (r : root_coroot_compatibility c 𝔱 U) {D₁ : IsHypersurfacePresentation} {φ : InvolutionPreservingRepresentation D.n D₁.n ℤ}
    (inj : Function.Injective φ.mulVec) (hom : ∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) (la : ∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁)
    (z : ad D.L ℝ (c - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0) :
    IntegralMatrixWitness c 𝔱 U D₁ (𝔱.comap (φ.map Int.cast).mulVecLin) φ (c - φ.map Int.cast *ᵥ D₁.y₀) := by
  have t := r.1
  have matrix_relation_complexity_bound := ((lie_normalizer_reduction_1 D U c).2 t).2.1
  have iq := LinearMap.ker_eq_bot.1 (ker_mul_vec_eq_bot inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := map_mul_ad_eq_ad_mul hom ℝ
  have hq := map_mul_ad_eq_ad_mul hom ℚ
  have log_104 := map_frobenius_matrix_equation la
  have specialize_integer_variables := representation_cast_eq φ
  rw [← specialize_integer_variables] at z hr
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → IntegralValuations.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.AffineLieMorphism D₁ D α (c - exists_positive_trace_ratio α *ᵥ D₁.y₀) ∧
      D.analytic_sequence_of_auxiliary_hypotheses U c = (exists_positive_trace_ratio α *ᵥ · + (c - exists_positive_trace_ratio α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := k _ rfl
    ⟨⟨shifted_commutator_sandwich_eq_zero, b, r⟩, ⟨specialize_integer_variables ▸ mul_106, inj, la⟩, ⟨(add_sub_cancel _ _).symm, specialize_integer_variables ▸ ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, scaled_product_le_scaled_sq⟩
  intro α eα
  simp only [← eα] at iq hq hr log_104 z
  clear eα specialize_integer_variables la hom inj φ
  have exists_integral_commutator_expansion : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ exists_positive_trace_ratio α *ᵥ v = exists_positive_trace_ratio α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [ad_sub_1, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have exists_uniform_power_eq : ∀ x, x ∈ derivation_residue_set U ↔ ∃ z, exists_positive_trace_ratio α *ᵥ z = x := fun x => by
    rw [log_104, map_mem_of_generators_mem]; exact exists_congr fun z => and_iff_right mem_derivation_residue_set_top
  have partial_derivative_relations : CanonicalAnticommutationRelations D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨normalizer_eq_top_iff_1 x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => exists_integral_commutator_expansion x x', by rw [← lifted_matrix_mul_vec, e]⟩⟩
    refine (map_injective_of_injective iq ((log_104.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, exists_integral_commutator_expansion x x'⟩
    · obtain ⟨v, rfl⟩ := (exists_uniform_power_eq w).1 c.1
      rw [← neg_mem_iff, ← ad_sq_eq_neg t.1.1 c.2, e, e, map_mem_of_generators_mem]
      exact ⟨_, b ⟨mem_derivation_residue_set_top, _, rfl⟩, rfl⟩
  have matrix_reduction_of_auxiliary_bounds : D.exists_common_valuation_denominator 𝔱 = 𝔱 := Submodule.ext fun a => mem_matrix_centralizer_iff.trans
    ((forall₂_congr fun x _ => by rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]).trans (b.2.1 a).symm)
  have h_mem_1071 : ∀ y ∈ derivation_residue_set 𝔱, ∀ a ∈ derivation_residue_set U, y - a ∈ derivation_residue_set (D.exists_common_valuation_denominator U) → a ∈ derivation_residue_set 𝔱 := fun y p a q o => matrix_reduction_of_auxiliary_bounds ▸ mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun s w => by
    have n := ad_mem_of_rational_generators (L := D.L) (W := derivation_residue_set U) (fun x a x' b => rational_cast_mem_real_span (r.2.1 x a x' b)) s w
    refine eq_zero_of_mem_both_residue_sets sp t.1 matrix_relation_complexity_bound (n a q) (mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun u m => ?_)
    have := exists_section_derivative_matrix (L := D.L) s u (y - a)
    rwa [mem_centralizer_iff_ad_mul_vec_eq_zero.1 o u m, mem_centralizer_iff_ad_mul_vec_eq_zero.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (matrix_reduction_of_auxiliary_bounds.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have mixed_anticommutator_eq_scaled_delta := h_mem_1071 c b.1.2.2 _ ((exists_uniform_power_eq _).2 ⟨_, rfl⟩) (mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun u m => by
    obtain ⟨v, rfl⟩ := (exists_uniform_power_eq u).1 m
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, log_104, Submodule.map_top]
  have fr := fun V : RootCorootAxioms D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : root_coroot_compatibility D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨partial_derivative_relations.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← log_104, r.2.2.1],
    fun x _ n => (mem_of_square_zero_normalizer D₁ n).elim fun y q => iq ((r.2.2.2 _ (log_104.ge ⟨x, trivial, rfl⟩) (aeval_zero_of_universal_vanishing (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← ad_mul_vec_eq_commutator, ← exists_integral_commutator_expansion, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, exists_positive_trace_ratio α *ᵥ x + (c - exists_positive_trace_ratio α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (analytic_polynomial_bound_condition_holds _ _ _ _ _ _ partial_derivative_relations x ⟨p, mem_derivation_residue_set_top⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from exists_integral_commutator_expansion x x' ▸ b.1.2.1 _ p _ q, mem_residue_set_comap.2 mixed_anticommutator_eq_scaled_delta⟩, fun a => ⟨fun p x q =>
    iq ((exists_integral_commutator_expansion a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 mem_derivation_residue_set_top)⟩, r1⟩, ⟨hq, ⟨z, Top.U.weighted_submodule_bot_iff.2 fun φ ψ =>
        have := mem_real_span_of_rational_duals.1 (sub_mem b.1.2.2 mixed_anticommutator_eq_scaled_delta); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (exists_uniform_power_eq _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_orthogonal_projection_1 U (fun w => local_approximation_bound.eq_zero_of_residue_pairings t.1) s
    have o : s - u ∈ D.exists_common_valuation_denominator U := mem_matrix_centralizer_iff.2 fun x m => local_approximation_bound.eq_zero_of_residue_pairings t.1 (by
      rw [mulVec_sub, ad_mul_vec_eq_neg_swap]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [ad_skew_adjoint, mem_subfield_of_algebraic_sequence _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, mem_residue_set_iff.1 (h_mem_1071 _ (rational_cast_mem_real_span w) _ (rational_cast_mem_real_span u1)
      ((congrArg (· ∈ derivation_residue_set (D.exists_common_valuation_denominator U)) (funext fun _ => Rat.cast_sub _ _)).mp (rational_cast_mem_real_span o)))⟩
    have := mem_matrix_centralizer_iff.1 o _ (log_104.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← exists_integral_commutator_expansion, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show cartier_operator_of_perfect_field 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (symplectic_matrix_identity D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (exists_uniform_power_eq Y).1 a
    refine ⟨_, exp_ad_mem Y x0, ?_⟩
    have := map_exp_sub_of_intertwines (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := exists_positive_trace_ratio α) (A' := ad D.L ℝ (exists_positive_trace_ratio α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap (exists_positive_trace_ratio α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end finite_scale_index.ValuationLinearAlgebra.IntegralSubmodule
