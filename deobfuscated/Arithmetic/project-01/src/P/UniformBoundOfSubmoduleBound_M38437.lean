import P.EvenThetaRootOfUnityWitnesses_M56085
import P.ContDiffClmApplyOfContDiff_M58826
import P.IsTranscendenceBasisSumElim_M92380

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.IntermediateFieldBases_1
open IntermediateField Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)

section
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
variable {k Ω R L L' τ κ I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field L'] [Algebra Ω R] [Algebra Ω L] [Algebra k L]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {μ : filtered_power_submodule Ω R} {t : τ → Ω} {y : κ → R}
  {ι : I → R →ₐ[Ω] L} {m c l : ℕ} {b : Fin l → Ω} {g : L}

variable (k μ t y ι m c b) in
def extension_submodule : Submodule k L where
  carrier := {g | embedding_representation_bound k μ t y ι m c b g}
  add_mem' p q D hD O hO π hπ := by
    rw [add_mul]
    exact (p D hD O hO π hπ).add (q D hD O hO π hπ)
  zero_mem' D _ O hO π _ := by
    rw [zero_mul]
    exact (valuation_subspace D m _ k hO.2).zero_mem
  smul_mem' a g p D hD O hO π hπ := by
    rw [smul_mul_assoc]
    exact (valuation_subspace D m _ k hO.2).smul_mem a (p D hD O hO π hπ)
theorem mem_iff_embedding_representation_bound : g ∈ extension_submodule k μ t y ι m c b ↔ embedding_representation_bound k μ t y ι m c b g := Iff.rfl

theorem even_theta_relation_bound_1 (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) [CharZero k] [Algebra k Ω] [Algebra Ω L'] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype I'] [DecidableEq I'] {D₀ : κ → Derivation Ω R R} (auxiliary_polynomial_substitution_1 : DerivationEmbeddingInvariance k μ t y D₀) {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (exists_uniform_valuation_bound_of_is_algebraic : DerivationEmbeddingFamily ι) (add_mul_mul_le_pow : DerivationEmbeddingFamily ι') (fg : extension_valuation_condition k L) (tb : IsTranscendenceBasis k (Z t y ι))
    (h : embedding_representation_bound k μ t y ι m c b g) : embedding_representation_bound k μ t y ι' m c b (α g) := by
  intro D' hD' O hO π' hπ
  have le : ⨆ i, (ι' i).fieldRange ≤ α.fieldRange := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι (e.symm i) a, (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))⟩
  have sj : Function.Surjective α := fun x => le (add_mul_mul_le_pow.1.ge mem_top)
  have em := auxiliary_polynomial_substitution_1.inv I I' L L' ι e.symm (AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩) O exists_uniform_valuation_bound_of_is_algebraic
  have embed_doubled_index : (fun i => ((AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩ : L ≃ₐ[Ω] L') : L →ₐ[Ω] L').comp (ι (e.symm i))) = ι' :=
    funext fun i => AlgHom.ext fun a => (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))
  rw [embed_doubled_index] at em
  replace em : μ I' L' ι' O = μ I L ι (O.comap (α : L →+* L')) := em
  obtain ⟨π, rfl⟩ := sj π'
  have eqv : (O.valuation.comap (α : L →+* L')).IsEquiv (O.comap (α : L →+* L')).valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {a} => (O.valuation_le_one_iff _).trans ((O.comap (α : L →+* L')).valuation_le_one_iff a).symm
  have un : siegel_uniformization_1 (O.comap (α : L →+* L')) π := ⟨fun z => hπ.1 (by rw [z, map_zero]), eqv.lt_one_iff_lt_one.1 hπ.2.1,
    fun a p => (eqv a π).1 (hπ.2.2 _ (eqv.lt_one_iff_lt_one.2 p))⟩
  have o := (comap_dvr_or_range_integral O hO.1 (α : L →+* L')).resolve_left fun a => by
    have p : O.valuation (α π⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (a π⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hπ.1)] at p
    exact p.not_gt hπ.2.1
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial k L fg _ _ tb).1
  have := hD.coefficient_property_of_finite_expansion
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, eval_complexity_bound D' (fun a => α (u (ε.symm a))) = α (eval_complexity_bound D u) := by
    intro u
    have e1 : eval_complexity_bound (D' ∘ ε) (α.restrictScalars k ∘ u) = eval_complexity_bound D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : eval_complexity_bound (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := jacobian_of_dual_coordinates fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, eval_embedding_factorization (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
    show α.restrictScalars k (algebraMap k L a) ∈ O
    rw [AlgHom.commutes]
    exact hO.2 a⟩ π un
  obtain ⟨β, hβ, -, eβ⟩ := exists_valuation_eq_height (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
  beta_reduce at l
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
  obtain ⟨⟨a, ha⟩, complex_linear_part_basis⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
  replace complex_linear_part_basis : a * (β ^ c * eval_complexity_bound D u ^ m) = g * π ^ (m - m ⌈/⌉ μ I L ι (O.comap (α : L →+* L'))) := complex_linear_part_basis
  rw [em, ← map_pow α, ← map_mul α, ← complex_linear_part_basis]
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact one_le_height _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (log_height_le_of_comparison (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end

open Submodule UniformBounds_1.ValuationFiltration_1.block_submodule in
theorem uniform_bound_of_submodule_bound (pow : UniformBounds_1.differential_span_height_comparison) (frobenius_semilinear_generation : UniformBounds_1.theta_intermediate_polynomial_condition) : UniformBounds_1.nonvanishing_product_sum_embedding_bound := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_loc_11233 tb exists_valuation_comparison_family exists_iterate_stable_prime_subset gt
  obtain ⟨W, hW⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  obtain ⟨m, m1, c, l, b, E, V, F, definable_iterate_growth_bounds, inverse_matrix_relations, restricted_exponent_type, -, g_of_lefschetz_and_symmetric_operators, hF, h⟩ := frobenius_semilinear_generation Ω R τ κ t y D μ h_loc_11233 tb exists_valuation_comparison_family exists_iterate_stable_prime_subset gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := is_transcendence_basis_sum_elim definable_iterate_growth_bounds
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => g_of_lefschetz_and_symmetric_operators _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, weighted_polynomial_value, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := bounded_product_ring_of_extension h_loc_11233
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R exists_valuation_comparison_family.fg exists_iterate_stable_prime_subset L (Fin n) ι hι
  have r2 : BoundedProductRing base_field R := bounded_product_ring_of_extension (h_loc_11233.trans exists_valuation_comparison_family.fg)
  have add_le_mul_add_div : BoundedProductRing base_field L := bounded_product_ring_of_extension (h_loc_11233.trans fL)
  obtain ⟨e, odd_box_size_mul_square, e0⟩ := (Submodule.ne_bot_iff E).1 inverse_matrix_relations
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨shifted_commutator_sandwich_eq_zero, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations W hW Ω L
    have fr : ∃ᶠ p in InseparableResidueComparison, p % m = 1 := finite_place_sum_bound m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem⟩ := (fr.and_eventually (shifted_commutator_sandwich_eq_zero.and ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (finite_singleton (∏ i, ι i e))).and
      ((scaled_product_le_scaled_sq _ _ (fg_span (finite_singleton (∏ i, ι i e))) (fg_of_adjoin_range_eq_top weighted_polynomial_value)).1.and ((hW.mem R e).and ev))))).exists
    refine transpose_mul_form_eq_form_mul.2.2 ?_ (mem_span_singleton_self _)
    rw [projection_eq_of_bracket_eq_zero.1, image_singleton, span_singleton_le_iff_mem]
    have := mul_vec_mem p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 odd_box_size_mul_square closed_pair_orbit_bound, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, polynomial_size_bound_5, rfl⟩
    exact ⟨g, subset_span polynomial_size_bound_5, rfl⟩
  obtain ⟨a, scaled_different_family, a0⟩ := addition_formula_derivatives ψ ι (ind _ ψ li) (restricted_exponent_type odd_box_size_mul_square) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ scaled_different_family).1, a0⟩


open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 in
theorem finite_index_bound_of_generation (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (pow : UniformBounds_1.differential_span_height_comparison) (analytic_pullback_of_unit_mul : UniformBounds_1.polynomial_method_condition_1) (frobenius_semilinear_generation : UniformBounds_1.theta_intermediate_polynomial_condition) : UniformBounds_1.scaled_expansion_embedding_bound := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_loc_11233 tb hD exists_iterate_stable_prime_subset gt
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  obtain ⟨m, m1, c, l, b, E, V, F, definable_iterate_growth_bounds, e0, restricted_exponent_type, top, g_of_lefschetz_and_symmetric_operators, hF, hM⟩ := frobenius_semilinear_generation Ω R τ κ t y D μ h_loc_11233 tb hD exists_iterate_stable_prime_subset gt W hW
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field Ω
  have : BoundedProductRing base_field base_field := bounded_product_ring_of_extension (fg_top_iff.2 inferInstance)
  have := bounded_product_ring_of_extension h_loc_11233
  have := bounded_product_ring_of_extension (h_loc_11233.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := pro_100 definable_iterate_growth_bounds
  obtain ⟨U, hU, hm⟩ := exists_ultraproduct_field_maps m m1
  replace hU : (U : Filter ℕ) ≤ InseparableResidueComparison := hU
  obtain ⟨r, B, hB⟩ := exists_eventual_basis U (fun p => RationalSymplecticTransport (W Ω p)) fun p => dist_le_of_rare_residue_error (exists_residue_hom (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (exists_invariant_of_bounded_degree hW Ω R), hU (eventually_forall_mem_valuation_ring hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 ((hF p g).2 hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 ((hF p _).2 hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → base_field), LinearIndependent base_field w ∧
      (∀ (s : Fin n → base_field) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), embedding_family_condition base_field Ω R I fun _ _ _ _ _ ι =>
        embedding_representation_bound base_field μ t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, ValuedFieldExtensions_6.sup_coordinate_valuation (W base_field p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : RationalSymplecticTransport (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          exists_residue_hom (W Ω p) ∘ a = fun J => c * indexed_entry_product (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, exists_uniform_valuation_bound_of_is_algebraic⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra base_field L := ((algebraMap Ω L).comp (algebraMap base_field Ω)).toAlgebra
    have : IsScalarTower base_field Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, h_loc_24011, lL, -, mp⟩ := pow.2 Ω R hD.fg exists_iterate_stable_prime_subset L _ ι exists_uniform_valuation_bound_of_is_algebraic
    have := bounded_product_ring_of_extension (h_loc_11233.trans fL)
    obtain ⟨M, weighted_polynomial_value, polynomial_size_bound_5, sM⟩ := hM _ L ι exists_uniform_valuation_bound_of_is_algebraic
    obtain ⟨n, w, T, lw, hw, hT⟩ := con_101 hW hU ψ ι (lL _ ψ li) hF' hB weighted_polynomial_value (fun g hg => exists_eval_of_mem_mapped_span ψ ι (polynomial_size_bound_5 g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' add_mul_mul_le_pow => mem_iff_embedding_representation_bound.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, eval_eq_signed_sum_over_permutations]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding add_mul_mul_le_pow
    have g1 := even_theta_relation_bound_1 exists_homogeneous_of_bounded_polynomial gt ((Equiv.prodCongrRight π).trans e) α hα exists_uniform_valuation_bound_of_is_algebraic add_mul_mul_le_pow (h_loc_11233.trans fL) (is_transcendence_basis_tower tb (h_loc_24011 κ y hD.tb)) (polynomial_size_bound_5 _ ha).1
    rw [map_ev] at g1
    simp only [hα] at g1
    exact mem_iff_embedding_representation_bound.2 g1
  choose n w T lw exists_simultaneous_valuation_decomposition hT using all
  obtain ⟨T', n0, H⟩ := analytic_pullback_of_unit_mul W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, blo_104⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, r2⟩ := pass (κ := fun p => RationalSymplecticTransport (W Ω p)) (O := fun p => W Ω p) (fun p => exists_residue_hom (W Ω p))
    (fun p a z => (residue_eq_zero_iff_valuation_lt_one_3 a.2).1 ((derivation_residue_eq_residue a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, map_partial_sum⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => blo_104 ((congrFun map_partial_sum J₀).trans z)
  rw [map_partial_sum] at r1 r2
  have pr := fun N => proportional_of_torsion u0 (s0 N) (r1 N)
  have h_loc_24435 := alg_100 li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine blo_104 ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, indexed_entry_product, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨tendsto_inv_pow_at_top_zero, top'⟩ := adjoin_ratios_of_span h_loc_24435 e0 (fun g hg => by
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (restricted_exponent_type hg)
    refine sum_smul_mem_adjoint_span ψ u0 (r2 e ?_)
    filter_upwards [hB, hU (eventually_forall_mem_valuation_ring hW e), hU (hW.mem R (∑ j, e j • ψ j))] with p hB m1 dot_product_singleton_words
    exact ⟨fun j => ⟨e j, m1 j⟩, rfl, hB.2.1 ⟨fun j => ⟨e j, m1 j⟩, (hF p _).1 hg dot_product_singleton_words, rfl⟩⟩) top
  refine ⟨m, by omega, c, l, r, b, _, ⟨tendsto_inv_pow_at_top_zero, h_loc_24435, top'⟩, fun i => g_of_lefschetz_and_symmetric_operators _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)),
    fun Λ _ _ => ?_⟩
  obtain ⟨g, symmetric_shear_conjugation, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, symmetric_shear_conjugation, fun L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic => ?_⟩
  have g1 := exists_simultaneous_valuation_decomposition _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι exists_uniform_valuation_bound_of_is_algebraic
  beta_reduce at g1
  rw [e, map_smul, eval_indexed_product_eq_prod_det] at g1
  have e2 : exists_integral_commutator_expansion (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [exists_integral_commutator_expansion, map_sum, map_smul]
  show embedding_representation_bound base_field μ t y ι m c b (g • exists_integral_commutator_expansion (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1


theorem uniform_intermediate_field_bound_2 : UniformBounds_1.intermediate_field_polynomial_condition_83 := fun exists_homogeneous_of_bounded_polynomial _ pow _ analytic_pullback_of_unit_mul frobenius_semilinear_generation => ⟨finite_index_bound_of_generation exists_homogeneous_of_bounded_polynomial pow analytic_pullback_of_unit_mul frobenius_semilinear_generation, uniform_bound_of_submodule_bound pow frobenius_semilinear_generation⟩

end UniformBounds_1.IntermediateFieldBases_1
