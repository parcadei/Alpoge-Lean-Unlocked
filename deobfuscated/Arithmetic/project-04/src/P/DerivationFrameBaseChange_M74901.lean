import P.IntegralMatrixHypotheses_M67406
import P.ArithmeticFunctionFamily_M32806
import P.ContDiffClmApplyOfContDiff_M58826
import P.PolynomialExpressionBoundMapOfMonomial_M57694

set_option autoImplicit false
set_option linter.all false
namespace UniformPoints_1.AlgebraicSubextension.V
open IntermediateField Set Filter UniformBounds_1 UniformBounds_1.IntermediateFieldBases_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedSubmodule_1.FieldSpecialization
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2
open DynamicalSetting_1 (base_field)

theorem exists_quartic_duplication_matrix (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (pow : UniformBounds_1.differential_span_height_comparison) (analytic_pullback_of_unit_mul : UniformBounds_1.polynomial_method_condition_1) {Ω R τ κ κ' : Type} [Field Ω] [Field R] [Algebra base_field Ω] [Algebra Ω R]
    [Algebra base_field R] [IsScalarTower base_field Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {t : τ → Ω} {y : κ → R} {D : κ → Derivation Ω R R} (h_loc_11233 : extension_valuation_condition base_field Ω) (tb : IsTranscendenceBasis base_field t) (hD : OrthogonalTripotentDecomposition y D)
    (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) {W : CompatibleLieCongruences base_field} (hW : CompatibleValuationFamily W) {m m' c' l' : ℕ} {b' : Fin l' → Ω} {V : Submodule Ω R} (definable_iterate_growth_bounds : V.FG) {x₀ : κ' → R}
    (m1 : 1 < m) {F : ℕ → Set R} (hF : ∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p)
    (hh : ∀ᶠ p in InseparableResidueComparison, p % m = 1 → ∃ h ∈ F p, derivation_residue_set (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, derivation_residue_set (W R p) g = derivation_residue_set _ h * derivation_residue_set _ (x₀ i))
    (hM : ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition base_field Ω R I fun L _ _ _ _ ι => ∃ M : Submodule base_field L, M.FG ∧
      (∀ g ∈ M, Num_100 base_field t y ι m' c' b' g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in InseparableResidueComparison, p % m = 1 → finite_index_span_condition W ι p (F p) M) :
    ∃ (r : ℕ) (ψ : Fin r → R) (h : R), LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧
      (∀ c ∈ insert 1 (range x₀), h * c ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le Ω ψ) ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω),
        embedding_family_condition base_field Ω R (Λ × Fin r) fun _ _ _ _ _ ι => Num_100 base_field t y ι m' c' b' (g • exists_integral_commutator_expansion ψ ι) := by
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
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hF p g hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 (hF p _ hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → base_field), LinearIndependent base_field w ∧
      (∀ (c : Fin n → base_field) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), embedding_family_condition base_field Ω R I fun _ _ _ _ _ ι =>
        Num_100 base_field t y ι m' c' b' (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, c i • w i))) ∧ ∀ᶠ p in U, ValuedFieldExtensions_6.sup_coordinate_valuation (W base_field p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun c I _ _ e L' _ _ _ _ ι' add_mul_mul_le_pow => mem_iff_prime_power_window.1 ?_, hT⟩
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
  obtain ⟨r1, -⟩ := pass (κ := fun p => RationalSymplecticTransport (W Ω p)) (O := fun p => W Ω p) (fun p => exists_residue_hom (W Ω p))
    (fun p a z => (residue_eq_zero_iff_valuation_lt_one_3 a.2).1 ((derivation_residue_eq_residue a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, map_partial_sum⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => blo_104 ((congrFun map_partial_sum J₀).trans z)
  rw [map_partial_sum] at r1
  have pr := fun N => proportional_of_torsion u0 (s0 N) (r1 N)
  have h_loc_24435 := alg_100 li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine blo_104 ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, indexed_entry_product, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨μ, φ, c, h_arg_2114, hc⟩ := exists_bounded_rational_witness (Ω := Ω) ψ x₀
  obtain ⟨q, hq, eq⟩ := polynomial_expression_bound_map_of_monomials (Q := base_field) (n := n) 1 (w 1)
  obtain ⟨a, a0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_nonsingular_column_minor (κ := fun p => RationalSymplecticTransport (W Ω p)) (O := fun p => W Ω p) (fun p => exists_residue_hom (W Ω p))
    (fun p a z => (residue_eq_zero_iff_valuation_lt_one_3 a.2).1 ((derivation_residue_eq_residue a).trans z)) (H Ω) (fun _ => exists_nonzero_minor_of_independent) (fun J : Fin r → Fin ν => q (J ∘ Prod.snd)) (fun _ => hq _) c J₀
    (fun J => (eq T' _).trans (congrFun map_partial_sum J)) u0 (by
      filter_upwards [hT 1, hB, hF', hU hh, hm, hU (exists_invariant_of_bounded_degree hW Ω R), hU (eventually_forall_mem_valuation_ring hW ψ), hU (eventually_forall_mem_valuation_ring hW φ), hU (eventually_forall_mem_valuation_ring hW x₀), hU (hW.ind Ω R _ _ h_arg_2114),
        hU (eventually_forall_mem_valuation_ring hW (Function.uncurry c))] with p hT hB hF' hh hm o m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply exists_square_decomposition_of_quartic number_field_polynomial_data_2
      obtain ⟨o⟩ := o
      have core_condition_22 : ∀ x y, c x y ∈ W Ω p := fun x y => number_field_polynomial_data_2 (x, y)
      obtain ⟨-, u, d, e1, e2⟩ := hT
      obtain ⟨h, h1, h0, hg⟩ := hh hm
      choose g g1 g2 using hg
      have ex : ∀ o : Option κ', ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = o.elim h g ∧ o.elim h g ∈ F p := fun o => by
        cases o with
        | none => exact (hF' h h1).imp fun _ e => ⟨e, h1⟩
        | some i => exact (hF' _ (g1 i)).imp fun _ e => ⟨e, g1 i⟩
      choose a complex_linear_part_basis fa using ex
      refine ⟨fun J => u (J ∘ Prod.snd), fun x y => ⟨c x y, core_condition_22 x y⟩, fun x => exists_residue_hom _ (a x.1 x.2),
        fun J => (eq (fun v => T v.1 p v.2) _).trans (congrFun e1 _), fun _ _ => rfl, fun z => h0 ?_, fun y' => ?_, fun o j => ?_⟩
      · refine (congrArg (derivation_residue_set (W R p)) (complex_linear_part_basis none).symm).trans ((residue_sum_smul_1 m1 (a none)).trans (Finset.sum_eq_zero fun j _ => ?_))
        exact (congrArg (· • derivation_residue_set (W R p) (ψ j)) (congrFun z (none, j))).trans (zero_smul _ _)
      · obtain ⟨i, l⟩ := y'
        have spe_100 : ∑ l, (∑ x : Option κ' × Fin ν, (a x.1 x.2 : Ω) * c x (i, l)) • φ l = g i - h * x₀ i :=
          (hc (fun x => a x.1 x.2) i).trans (congrArg₂ (fun s t => s - t * x₀ i) (complex_linear_part_basis (some i)) (complex_linear_part_basis none))
        have ist_101 := (hF p _ (g1 i)).2
        have ite_101 := mul_mem (hF p _ h1).2 (ad_cube_apply_eq_ad_apply i)
        have finite_prime_condition_of_max_valuation_diff := (co dot_product_singleton_words exists_square_decomposition_of_quartic (spe_100 ▸ sub_mem ist_101 ite_101)).2 (by rw [spe_100, residue_sub ist_101 ite_101, derivation_residue_set_mul (hF p _ h1).2 (ad_cube_apply_eq_ad_apply i), g2, sub_self]) l
        rw [residue_finset_sum_1 _ fun x => mul_mem (a x.1 x.2).2 (core_condition_22 x (i, l))] at finite_prime_condition_of_max_valuation_diff
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) finite_prime_condition_of_max_valuation_diff
        exact ((derivation_residue_set_mul (a x.1 x.2).2 (core_condition_22 x (i, l))).trans (congrArg₂ (· * ·) (derivation_residue_eq_residue (a x.1 x.2)) (linear_map_eq_on_root_span (core_condition_22 x (i, l))))).symm
      · have spe_100 : ∀ J : Fin r → Fin ν, exists_residue_hom (W Ω p) (u (J ∘ Prod.snd)) = d * m768693 (B p) J := fun J =>
          (congrFun e2 _).trans (congrArg (d * ·) (Fin.prod_univ_one _))
        simp only [spe_100]
        exact weighted_minor_assignment_zero d (B p) (e := exists_residue_hom (W Ω p) ∘ a o) (hB.2.1 ⟨a o, (complex_linear_part_basis o).symm ▸ fa o, rfl⟩) J₀ j)
  have specialize_coefficients : ∀ i, ∑ j, a (some i, j) • ψ j = (∑ j, a (none, j) • ψ j) * x₀ i := fun i =>
    sub_eq_zero.1 ((hc a i).symm.trans (Finset.sum_eq_zero fun l _ => by rw [map_zeta_ratio_inv_action, zero_smul]))
  have sp := fun o => sum_smul_mem_adjoint_span ψ u0 (e := fun j => a (o, j)) (determinant_product_equations_of_fintype o)
  refine ⟨r, _, ∑ j, a (none, j) • ψ j, h_loc_24435, fun i => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
    fun z => a0 (funext fun x => ?_), ?_, fun Λ _ _ => ?_⟩
  · rcases x with ⟨_ | i, j⟩
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (none, j)) z j
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (some i, j)) ((specialize_coefficients i).trans (by rw [z, zero_mul])) j
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [mul_one]
      exact sp none
    · rw [← specialize_coefficients]
      exact sp (some i)
  obtain ⟨g, symmetric_shear_conjugation, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, symmetric_shear_conjugation, fun L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic => ?_⟩
  have g1 := exists_simultaneous_valuation_decomposition _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι exists_uniform_valuation_bound_of_is_algebraic
  beta_reduce at g1
  rw [e, map_smul, eval_indexed_product_eq_prod_det] at g1
  have e2 : exists_integral_commutator_expansion (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [exists_integral_commutator_expansion, map_sum, map_smul]
  show Num_100 base_field t y ι m' c' b' (g • exists_integral_commutator_expansion (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

theorem derivation_frame_base_change {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {n m : ℕ} (e : Fin n ≃ σ)
    {D : σ → Derivation k K K} {g : K} (h : GT.Regular_1 (D ∘ e) m g) : g ∈ ThetaAdditionLaw D m := mem_valuation_submodule_iff.2 fun O o => by
  obtain ⟨a, u, rfl⟩ := h O o.1 o.2
  refine ⟨fun i => u (e.symm i), fun i => (u _).2, ?_⟩
  have e1 : (Matrix.of fun i j => (D ∘ e) i (u j : K)).det = eval_complexity_bound D fun i => (u (e.symm i) : K) := by
    refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self e _)
    ext a b
    exact congrArg (fun x => D (e a) (u x : K)) (e.symm_apply_apply b).symm
  rw [e1, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _

end UniformPoints_1.AlgebraicSubextension.V
