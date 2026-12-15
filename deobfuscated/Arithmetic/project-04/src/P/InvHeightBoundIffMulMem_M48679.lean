import P.ScaledAdjointPair_M33133
import P.HomogeneousRelationsChangeBasis_M28560
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints_1.IntermediateFieldValuation_2.P
open IntermediateField Set UniformBounds_1 UniformBounds_1.ValuationCoordinates UniformPoints_1.P ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
variable {k K N σ σ' : Type} [Field k] [CharZero k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
  {z : σ → K} {D : σ → Derivation k N N} {z' : σ' → K} {D' : σ' → Derivation k N N} {m : ℕ}
theorem mem_derivation_order_submodule_iff {g : K} : g ∈ derivation_order_submodule K D m ↔ algebraMap K N g ∈ ThetaAdditionLaw D m :=
  SetLike.ext_iff.1 (Submodule.span_eq ((ThetaAdditionLaw D m).comap (IsScalarTower.toAlgHom k K N).toLinearMap)) g
theorem bounded_complexity_of_uniform_implication (s : N ≃ₐ[K] N) {O : ValuationSubring N} (o : DualDerivationBasis k O) : DualDerivationBasis k (O.comap (s : N →+* N)) := by
  have := o.1
  refine ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.ofBijective ((s : N →+* N).restrict (O.comap (s : N →+* N)) O fun _ h => h)
    ⟨fun a b e => Subtype.ext (s.injective (congrArg Subtype.val e)), fun a => ⟨⟨s.symm a, show s (s.symm a) ∈ O by rw [s.apply_symm_apply]; exact a.2⟩,
      Subtype.ext (s.apply_symm_apply a)⟩⟩).symm, fun c => ?_⟩
  show s (algebraMap k N c) ∈ O
  rw [show s (algebraMap k N c) = algebraMap k N c from (s.restrictScalars k).commutes c]
  exact o.2 c
variable (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (f : OrthogonalTripotentDecomposition (k := k) (algebraMap K N ∘ z) D)
include exists_homogeneous_of_bounded_polynomial f
theorem adjoint_commutator_estimate (s : N ≃ₐ[K] N) (i : σ) (a : N) : D i (s a) = s (D i a) := by
  let E : σ → Derivation k N N := fun i => .mk' ((s.symm.restrictScalars k).toLinearMap ∘ₗ (D i).toLinearMap ∘ₗ (s.restrictScalars k).toLinearMap) fun a b => by
    show s.symm (D i (s (a * b))) = a * s.symm (D i (s b)) + b * s.symm (D i (s a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, s.symm_apply_apply, s.symm_apply_apply]
  have e : E = D := (exists_homogeneous_of_bounded_polynomial k N f.fg σ _ f.tb).1.unique ⟨f.fg, f.tb, fun a b => by
    show s.symm (D a (s (algebraMap K N (z b)))) = _
    rw [s.commutes, show D a (algebraMap K N (z b)) = _ from f.dual a b, apply_ite s.symm, map_one, map_zero]⟩ f
  exact s.symm_apply_eq.1 (congrArg (fun F : σ → Derivation k N N => F i a) e)
theorem eval_comp_aut (s : N ≃ₐ[K] N) (u : σ → N) : eval_complexity_bound D (s ∘ u) = s (eval_complexity_bound D u) :=
  (congrArg Matrix.det (Matrix.ext fun a b => adjoint_commutator_estimate exists_homogeneous_of_bounded_polynomial f s a (u b))).trans ((s : N →+* N).map_det (Matrix.of fun a b => D a (u b))).symm
theorem exi_104 (s : N ≃ₐ[K] N) {g : N} (h : g ∈ ThetaAdditionLaw D m) : s g ∈ ThetaAdditionLaw D m := mem_theta_law_iff.2 fun O o => by
  obtain ⟨u, p, q⟩ := mem_theta_law_iff.1 h _ (bounded_complexity_of_uniform_implication s o)
  rw [one_mul, ← map_pow, ValuationSubring.valuation_le_iff] at q
  obtain ⟨a, rfl⟩ := q
  refine ⟨s ∘ u, p, ?_⟩
  rw [eval_comp_aut exists_homogeneous_of_bounded_polynomial f, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' ((O.valuation_le_one_iff _).2 a.2) le_rfl
variable [IsGalois K N] [FiniteDimensional K N]
theorem invariant_forms_comparison (f' : OrthogonalTripotentDecomposition (k := k) (algebraMap K N ∘ z') D') : ∃ c ≠ (0 : K), ∀ m g, g ∈ derivation_order_submodule K D m ↔ c ^ m * g ∈ derivation_order_submodule K D' m := by
  obtain ⟨e⟩ := nonempty_equiv_of_transcendence_bases f.tb f'.tb
  obtain ⟨c0, hc⟩ := (exists_homogeneous_of_bounded_polynomial k N f.fg σ _ f.tb).2 _ _ (tripotent_decomposition_congr_1 f' e)
  obtain ⟨c, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (eval_complexity_bound (D' ∘ e) (algebraMap K N ∘ z))).2 fun s =>
    (eval_comp_aut exists_homogeneous_of_bounded_polynomial (z := z' ∘ e) (tripotent_decomposition_congr_1 f' e) s _).symm.trans (congrArg _ (funext fun i => s.commutes _))
  rw [← q] at c0 hc
  refine ⟨c, (_root_.map_ne_zero _).1 c0, fun m g => ?_⟩
  rw [mem_derivation_order_submodule_iff, mem_derivation_order_submodule_iff, mem_theta_law_iff, mem_theta_law_iff]
  refine forall₂_congr fun O _ => ?_
  rw [← etale_solution_reindex_iff D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc D f u, map_mul, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
omit exists_homogeneous_of_bounded_polynomial f in
theorem inv_height_bound_iff_mul_mem {ι : Type} [Fintype ι] {x : ι → K} {g : K} : PairedRepresentationBounds D m (fun O => (ht (algebraMap K N ∘ x) O)⁻¹) (algebraMap K N g) ↔ g ∈ derivation_order_submodule K D m ∧ ∀ i, x i * g ∈ derivation_order_submodule K D m := by
  simp only [paired_bounds_iff_theta_membership, mem_derivation_order_submodule_iff, map_mul, Function.comp_apply]
theorem scaled_adjoint_pair_iff : ScaledAdjointPair_1 k K N m ↔ ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ derivation_order_submodule K D m ∧ ∀ i, y i * g ∈ derivation_order_submodule K D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, symmetric_shear_conjugation, h⟩
    obtain ⟨c, c0, hc⟩ := invariant_forms_comparison exists_homogeneous_of_bounded_polynomial f' f
    obtain ⟨e⟩ := nonempty_equiv_of_transcendence_bases f.tb f'.tb
    exact ⟨z' ∘ e, f'.tb.of_comp_algebraMap.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) symmetric_shear_conjugation, (hc m g).1 (inv_height_bound_iff_mul_mem.1 h).1,
      fun i => by rw [mul_left_comm]; exact (hc m _).1 ((inv_height_bound_iff_mul_mem.1 h).2 _)⟩
  · rintro ⟨y, tb, g, symmetric_shear_conjugation, h⟩
    obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial k N f.fg σ (algebraMap K N ∘ y) tb.algebraMap_comp).1
    obtain ⟨c, c0, hc⟩ := invariant_forms_comparison exists_homogeneous_of_bounded_polynomial f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) symmetric_shear_conjugation, inv_height_bound_iff_mul_mem.2 ⟨(hc m g).1 h.1, fun i => by rw [mul_left_comm]; exact (hc m _).1 (h.2 i)⟩⟩
omit exists_homogeneous_of_bounded_polynomial f

theorem torsion_orbit_uniform_bound (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) : UniformPoints_1.P.derivation_order_and_paired_bounds := by
  intro k K N _ _ _ _ _ _ _ _ ga σ _ _ z D f
  have : FiniteDimensional K N := extension_valuation_condition.fin (extension_valuation_condition.top K f.fg)
  refine ⟨fun m => ⟨fun g h => mem_derivation_order_submodule_iff.2 ?_, Submodule.fg_of_fg_map_injective (IsScalarTower.toAlgHom k K N).toLinearMap (algebraMap K N).injective
    ((uniform_algebra_bounds_of_dehomogenization k N f.fg σ _ D f m).1.of_le fun _ ⟨a, h, e⟩ => e ▸ mem_derivation_order_submodule_iff.1 h), fun j eventually_eq_of_equal_invariants h => ?_, fun h => ?_, fun ⟨h, al⟩ => ?_⟩, fun gt ι _ x => ?_⟩
  · rw [trace_eq_sum_automorphisms]
    exact sum_mem fun s _ => exi_104 exists_homogeneous_of_bounded_polynomial f s h
  · obtain ⟨σ', _, _, z', D', f', g, symmetric_shear_conjugation, h⟩ := h
    refine ⟨σ', inferInstance, inferInstance, z', D', f', g ^ j, pow_ne_zero _ symmetric_shear_conjugation, fun O o => ?_⟩
    rw [map_pow]
    exact ((h O o).pow j).mono (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (one_le_height _ _)) eventually_eq_of_equal_invariants.ne')
  · obtain ⟨y, tb, g, symmetric_shear_conjugation, h1, h2⟩ := (scaled_adjoint_pair_iff exists_homogeneous_of_bounded_polynomial f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, symmetric_shear_conjugation⟩, is_algebraic_of_le (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ symmetric_shear_conjugation).symm⟩
  · obtain ⟨g, h1, symmetric_shear_conjugation⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ derivation_order_submodule K D m, a / g ∈ adjoin k {a | a * g ∈ derivation_order_submodule K D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ derivation_order_submodule K D m by rwa [div_mul_cancel₀ _ symmetric_shear_conjugation])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ derivation_order_submodule K D m}) K := is_algebraic_of_le (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ symmetric_shear_conjugation]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ derivation_order_submodule K D m}
    obtain ⟨e⟩ := nonempty_equiv_of_transcendence_bases f.tb.of_comp_algebraMap t2
    exact (scaled_adjoint_pair_iff exists_homogeneous_of_bounded_polynomial f).2 ⟨_, t2.comp_equiv e, g, symmetric_shear_conjugation, h1, fun i => t1 (e i).2⟩
  · classical
    obtain ⟨m, m0, g, symmetric_shear_conjugation, h⟩ := (exi_138 k N f.fg σ _ D f ι x).1 gt
    refine ⟨m + ∑ _s ∈ Finset.univ.erase (1 : N ≃ₐ[K] N), m, by omega, Algebra.norm K g, Algebra.norm_ne_zero_iff.2 symmetric_shear_conjugation, fun O o => ?_⟩
    rw [Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    exact ((h O o).mul (etale_solution_finset_prod _ (γ := fun _ => 1) fun s _ => mem_theta_law_iff.1 (exi_104 exists_homogeneous_of_bounded_polynomial f s (paired_bounds_iff_theta_membership.1 h).1) O o)).mono (by rw [Finset.prod_const_one, mul_one])
end UniformPoints_1.IntermediateFieldValuation_2.P
