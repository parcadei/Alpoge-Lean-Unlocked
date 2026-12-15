import P.ScaleDominates_M61470
import P.PowMulMemOfSpanMulLe_M80735
import P.FgAdjoinAndIsTranscendenceBasis_M27874
set_option autoImplicit false

namespace UniformPoints_1.FiniteFieldGenerators.C
open Set UniformBounds_1 IntermediateField Classical
theorem coefficient_specialization_nonvanishing (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) (iterated_ratio_analytic_criterion : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds) : UniformPoints_1.C.scale_domination_and_valuation_finiteness := by
  intro k K _ _ _ _ fg σ _ _
  refine ⟨fun O u i T d un hT => ?_, fun N x a a0 => ?_⟩
  · obtain ⟨⟨h, -, h1, h2⟩, exists_unique_adic_variable_lift⟩ := derivation_of_leibniz_1 k K fg σ O u i d
    obtain ⟨θ, χ, top, exists_unique_adic_variable_lift⟩ := exists_unique_adic_variable_lift un
    obtain ⟨D, f, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg σ u d.1).1
    obtain ⟨⟨-, o⟩, uo, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O u i d
    obtain ⟨η, m, sum_vanishes_iff_on_uniqueness_sets⟩ := exists_generator_mem_of_adjoin_top O top
    obtain ⟨A, s, hA⟩ := der_100 d o f exists_unique_adic_variable_lift top (insert η (insert h⁻¹ (T ∪ Finset.univ.image u))) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
      exact ⟨m, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), hT, fun j _ => uo j⟩)
    replace sum_vanishes_iff_on_uniqueness_sets : ∀ S : Set K, ↑A ⊆ S → adjoin k S = ⊤ := fun S l => sum_vanishes_iff_on_uniqueness_sets S (l (s (by simp))) fun j => l (s (by simp))
    refine ⟨A, fun t m => s (by simp [m]), d, un, ⟨fun j => s (by simp), D, f, fun j a m => height_pair_one k K fg σ u D f A
      ⟨fun y => isAlgebraic_algebraMap (⟨y, (sum_vanishes_iff_on_uniqueness_sets _ subset_rfl).ge trivial⟩ : adjoin k (A : Set K))⟩ _ fun U p => ?_⟩, fun a m => (hA a m).1, fun U l d' => (h2 U d').resolve_right fun v => ?_⟩
    · obtain ⟨l, w, e, q, -⟩ := id p
      have o' := (dvd_of_frequently_pow_dvd k K fg σ U w e q).1.2
      exact (iterated_ratio_analytic_criterion k K fg σ A U (D j) p).1 (Algebra.adjoin k (A : Set K)) (fun b y => Algebra.subset_adjoin y) (sum_vanishes_iff_on_uniqueness_sets _ Algebra.subset_adjoin)
        (fun b y => ⟨fg_adjoin_and_is_transcendence_basis o' l b y, determinant_pair_mem (D j) Algebra.subset_adjoin (fun c z => (hA c z).2 j) b y⟩) a trivial (m U o' l)
    · have := (U.valuation_le_one_iff _).2 (l h⁻¹ (s (by simp)))
      rw [map_inv₀, inv_le_one₀ (U.valuation.pos_iff.2 (O.valuation.ne_zero_iff.1 (h1.trans_ne one_ne_zero)))] at this
      exact v.not_ge this
  · refine (finite_iUnion fun z : Fin N × σ × (σ → Fin N) => finite_of_separating_valuations (u := Function.update (fun j => x (z.2.2 j) / x z.1) z.2.1 a) (i := z.2.1) fg fun O d =>
      (derivation_of_leibniz_1 k K fg σ O _ _ d).1.imp fun _ q => q.2).subset ?_
    rintro O ⟨v, c, -, -, u, i, d, q⟩
    have : Nonempty (Fin N) := ⟨c⟩
    choose! J blo_104 using q
    refine mem_iUnion.2 ⟨(c, i, J), ?_⟩
    have := ValuedPolynomialExtensions_1.valuation_of_transcendence_basis d a0 v
    rwa [exists_adjoin_range_factorization (w := fun j => x (J j) / x c) blo_104] at this
end UniformPoints_1.FiniteFieldGenerators.C
