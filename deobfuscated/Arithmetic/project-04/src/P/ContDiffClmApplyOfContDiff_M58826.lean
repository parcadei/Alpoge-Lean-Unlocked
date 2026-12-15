import P.DifferentialWeierstrassCoordinates_M32608
import P.PolynomialExpressionBoundMapOfMonomial_M83412
import P.WeierstrassInvariantsAndTorsionMem_M75435
import P.DistLeOfRareResidueError_M94764
import P.JacobianOfDualCoordinates_M50803

set_option autoImplicit false
namespace UniformBounds_1.IntermediateFieldBases_1
open IntermediateField Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2
open DynamicalSetting_1 (base_field)

theorem bounded_product_ring_of_extension {K : Type} [Field K] [Algebra base_field K] (h : extension_valuation_condition base_field K) : BoundedProductRing base_field K :=
  { prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

section
variable {K K' ι : Type} [Field K] [Field K'] [Algebra K K'] {O : ValuationSubring K} {O' : ValuationSubring K'} [LocalAutomorphismCompatibility O O'] [Fintype ι]
  {f : ι → K'} (h : ∀ i, f i ∈ O') (l : LinearIndependent (RationalSymplecticTransport O) (derivation_residue_set O' ∘ f))
include h
theorem residue_sum_smul_1 (a : ι → O) : derivation_residue_set O' (∑ i, (O.subtype ∘ a) i • f i) = ∑ i, exists_residue_hom O (a i) • derivation_residue_set O' (f i) :=
  (residue_sum_smul (W := O) Finset.univ h fun i => (a i).2).2.trans (Finset.sum_congr rfl fun i _ => congrArg (· • derivation_residue_set O' (f i)) (derivation_residue_eq_residue (a i)))
include l
theorem coeff_single_one_mul_2 {a : ι → K} (z : derivation_residue_set O' (∑ i, a i • f i) ≠ 0) (i : ι) : a i ∈ O :=
  (co h l (by_contra fun n => z (residue_eq_zero_of_not_mem_3 n))).1 i
theorem sup_coordinate_valuation_eq_one {a : ι → K} (z : derivation_residue_set O' (∑ i, a i • f i) ≠ 0) : ValuedFieldExtensions_6.sup_coordinate_valuation O a = 1 := by
  have m := coeff_single_one_mul_2 h l z
  refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (m i)) (not_lt.1 fun c => z ?_)
  rw [(residue_sum_smul (W := O) Finset.univ h m).2]
  exact Finset.sum_eq_zero fun i _ => by rw [(residue_eq_zero_iff_valuation_lt_one_3 (m i)).2 ((valuation_le_sup_1 O a i).trans_lt c), zero_smul]
end

theorem con_101 {W : CompatibleLieCongruences base_field} (hW : CompatibleValuationFamily W) {U : Filter ℕ} [U.NeBot] (hU : U ≤ InseparableResidueComparison) {Ω R L Λ ρ ν : Type} [Field Ω] [Field R] [Field L] [Algebra base_field Ω]
    [Algebra Ω R] [Algebra Ω L] [Algebra base_field L] [IsScalarTower base_field Ω L] [BoundedProductRing base_field base_field] [BoundedProductRing base_field Ω] [BoundedProductRing base_field L] [Fintype Λ] [DecidableEq Λ]
    [Fintype ρ] [DecidableEq ρ] [Fintype ν] (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) (li : LinearIndependent Ω (det_rename_update_eq_update_row fun i j => ι i (ψ j)))
    {F : ℕ → Set R} (hF : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g) {B : ∀ p, ρ → ν → RationalSymplecticTransport (W Ω p)}
    (hB : ∀ᶠ p in U, (∀ x, B p x ∈ dist_le_of_rare_residue_error (exists_residue_hom (W Ω p)) ψ (F p)) ∧ dist_le_of_rare_residue_error (exists_residue_hom (W Ω p)) ψ (F p) ⊆ Submodule.span (RationalSymplecticTransport (W Ω p)) (range (B p)) ∧
      LinearIndependent (RationalSymplecticTransport (W Ω p)) (B p)) {M : Submodule base_field L} (fg : M.FG) (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ᶠ p in U, ∀ [LocalAutomorphismCompatibility (W Ω p) (W L p)] (T : Submodule (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W L p))),
      T = Submodule.span _ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F p) ∧ a = derivation_residue_set _ (∏ i, ι i (g i))} →
        T ≤ Submodule.span _ {a | a ∈ T ∧ a ∈ derivation_residue_set (W L p) '' M}) :
    ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω) (T : ℕ → Fin n → base_field), LinearIndependent base_field w ∧
      (∀ i, ∃ a, ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧ prod_linear_combinations_eq_det_smul a = w i) ∧ ∀ᶠ p in U, ValuedFieldExtensions_6.sup_coordinate_valuation (W base_field p) (T p) = 1 ∧
        ∃ (a : (Λ × ρ → ν) → W Ω p) (c : RationalSymplecticTransport (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧ exists_residue_hom (W Ω p) ∘ a = fun J => c * indexed_entry_product (B p) J := by
  obtain ⟨n, w, lw, hw, ope_100⟩ := exists_independent_evaluations li fg
  have main : ∀ᶠ p in U, ∃ T : Fin n → base_field, ValuedFieldExtensions_6.sup_coordinate_valuation (W base_field p) T = 1 ∧
      ∃ (a : (Λ × ρ → ν) → W Ω p) (c : RationalSymplecticTransport (W Ω p)), ∑ i, T i • w i = (W Ω p).subtype ∘ a ∧ exists_residue_hom (W Ω p) ∘ a = fun J => c * indexed_entry_product (B p) J := by
    filter_upwards [hF, hB, h, hU (exists_invariant_of_bounded_degree hW Ω L), hU (exists_invariant_of_bounded_degree hW base_field L), hU (eventually_forall_mem_valuation_ring hW (det_rename_update_eq_update_row fun i j => ι i (ψ j))),
      hU (eventually_forall_mem_valuation_ring hW fun i => ev Ω (fun i j => ι i (ψ j)) (w i)), hU (hW.ind Ω L _ _ li), hU (hW.ind base_field L _ _ lw)]
      with p hF hB h def_101 ist_100 m1 dot_product_singleton_words l1 exists_square_decomposition_of_quartic
    obtain ⟨def_101⟩ := def_101
    obtain ⟨ist_100⟩ := ist_100
    obtain ⟨a, a', c, scaled_different_family, z, e1, e2⟩ := residue_estimate_of_integral_span (exists_residue_hom (W Ω p)) ψ ι hF hB.1 hB.2.1 hB.2.2 (derivation_residue_set (W L p)) l1
      (fun a => by rw [ev_apply_eq_ev_proj]; exact residue_sum_smul_1 m1 a) (fun a z => by rw [ev_apply_eq_ev_proj] at z; exact coeff_single_one_mul_2 m1 l1 z) hM h
    obtain ⟨T, hT⟩ := ope_100 a scaled_different_family
    refine ⟨T, sup_coordinate_valuation_eq_one dot_product_singleton_words exists_square_decomposition_of_quartic ?_, a', c, hT.trans e1, e2⟩
    rw [← hT, map_sum] at z
    simpa only [LinearMap.map_smul_of_tower] using z
  obtain ⟨T, hT⟩ := main.choice
  exact ⟨n, w, T, LinearIndependent.of_comp ((ev Ω fun i j => ι i (ψ j)).restrictScalars base_field) lw, hw, hT⟩

theorem filtered_rational_section_of_twist : UniformBounds_1.minor_function_space_of_analytic_hypotheses := by
  intro exists_homogeneous_of_bounded_polynomial _ pow analytic_pullback_of_unit_mul frobenius_semilinear_generation Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb hD exists_iterate_stable_prime_subset gt
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  obtain ⟨m, m1, c, l, b, E, V, F, definable_iterate_growth_bounds, e0, restricted_exponent_type, top, -, hF, hM⟩ := frobenius_semilinear_generation Ω R τ κ t y D h_loc_11233 tb hD exists_iterate_stable_prime_subset gt W hW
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
        Num_100 base_field t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, ValuedFieldExtensions_6.sup_coordinate_valuation (W base_field p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' add_mul_mul_le_pow => mem_iff_prime_power_window.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, eval_eq_signed_sum_over_permutations]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding add_mul_mul_le_pow
    have g1 := dehomogenization_over_field_extensions exists_homogeneous_of_bounded_polynomial (t := t) (y := y) ((Equiv.prodCongrRight π).trans e) α hα (h_loc_11233.trans fL) (is_transcendence_basis_tower tb (h_loc_24011 κ y hD.tb)) (polynomial_size_bound_5 _ ha).1
    rw [map_ev] at g1
    simp only [hα] at g1
    exact mem_iff_prime_power_window.2 g1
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
  refine ⟨m, by omega, c, l, r, b, _, ⟨tendsto_inv_pow_at_top_zero, h_loc_24435, top'⟩, fun Λ _ _ => ?_⟩
  obtain ⟨g, symmetric_shear_conjugation, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, symmetric_shear_conjugation, fun L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic => ?_⟩
  have g1 := exists_simultaneous_valuation_decomposition _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι exists_uniform_valuation_bound_of_is_algebraic
  beta_reduce at g1
  rw [e, map_smul, eval_indexed_product_eq_prod_det] at g1
  have e2 : exists_integral_commutator_expansion (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [exists_integral_commutator_expansion, map_sum, map_smul]
  show Num_100 base_field t y ι m c b (g • exists_integral_commutator_expansion (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

end UniformBounds_1.IntermediateFieldBases_1
