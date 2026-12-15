import P.ScaleDominates_M61470
import P.NormKroneckerEqMul_M95326
import P.DerivationFrameBaseChange_M07212
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.ExistsExponentialCountingParameters_M96194
import P.ExistsColumnChoiceForDetProduct_M23253
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuedFieldExtensions.C
open IntermediateField Set Module UniformBounds_1 IntermediateFieldEvaluation_2.P
theorem theta_mul_mem_addition_law {k N ι : Type} [Field k] [Field N] [Algebra k N] [Fintype ι] {n w : ℕ} {D : Fin n → Derivation k N N} {ν : ι → N} {θ : N} (hθ : PairedRepresentationBounds D w (fun O => (ht ν O)⁻¹) θ) (l : ι) :
    θ * ν l ∈ ThetaAdditionLaw D w := mem_valuation_submodule_iff.2 fun O o => (hθ O o).imp fun u h => ⟨h.1, by
  rw [map_mul, ← inv_mul_cancel₀ (zero_lt_one.trans_le (le_max_left _ _ : 1 ≤ ht ν O)).ne', mul_right_comm]
  exact mul_le_mul' h.2 (log_height_le_of_comparison _ _ l)⟩
theorem uniform_points_of_uniform_bounds (mul : UniformPoints_1.P.field_polynomial_compatibility_1) (torsion_orbit_uniform_bound : UniformPoints_1.P.derivation_order_and_paired_bounds) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.C.root_coroot_compatibility_3 := by
  intro mp pr n k N _ _ _ _ z D _ _ tb du ac gt v ev
  classical
  have := mp k N N gt.1 gt
  have fin : Finite (N ≃ₐ[k] N) := .of_injective _ AlgEquiv.coe_algHom_injective
  refine ⟨fin, ?_⟩
  have := Fintype.ofFinite (N ≃ₐ[k] N)
  obtain ⟨K, ga, fd, dg⟩ : ∃ K : IntermediateField k N, IsGalois K N ∧ FiniteDimensional K N ∧ finrank K N = Nat.card (N ≃ₐ[k] N) :=
    ⟨FixedPoints.intermediateField (N ≃ₐ[k] N), IsGalois.of_fixed_field N _, inferInstanceAs (FiniteDimensional (FixedPoints.subfield (N ≃ₐ[k] N) N) N),
      (FixedPoints.finrank_eq_card _ N).trans Nat.card_eq_fintype_card.symm⟩
  have al : ∀ a : N, IsAlgebraic K a := fun a => .of_finite _ a
  obtain ⟨z', h_loc_25147, m'⟩ := exists_transcendence_basis_in_set tb K (by rwa [adjoin_self])
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial k N gt.1 _ z' h_loc_25147).1
  have f : OrthogonalTripotentDecomposition (k := k) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨D₀, μ, f₀, -, hμ⟩ := mul k K N ga _ (fun i => ⟨z' i, m' i⟩) D' f'
  have key : ∀ m (g : K), ConvexEquivariantParametrization D₀ μ m (fun _ => 1) g ↔ K.val g ∈ ThetaAdditionLaw D' m := fun m g => by
    have := hμ Unit 0 0 m g
    simp only [zpow_zero] at this
    exact this.trans mem_valuation_submodule_iff.symm
  obtain ⟨l, -, g₀, symmetric_shear_conjugation, hg⟩ := (torsion_orbit_uniform_bound k K N ga _ (fun i => ⟨z' i, m' i⟩) D' f').2 gt _ fun o : Option (Fin n) => K.val (o.elim 1 fun i => ⟨z' i, m' i⟩)
  generalize (fun i => (⟨z' i, m' i⟩ : K)) = x at f₀ hg
  have d₀ : (Matrix.of fun i j => D₀ i (x j)) = 1 := Matrix.ext fun a b => (f₀.dual a b).trans Matrix.one_apply.symm
  obtain ⟨μ', p1, p2⟩ : ∃ μ' : ValuationSubring K → ℕ, (∀ O, (∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O) → μ' O = 1) ∧
      ∀ O, ¬ (∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O) → μ' O = μ O := ⟨fun O => if ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O then 1 else μ O, fun _ h => if_pos h, fun _ h => if_neg h⟩
  have s1 : ∀ o : Option (Fin n), ValuedFieldPolynomials_2.valuation_level_condition D₀ μ' l (g₀ * o.elim 1 x) := fun o O a b π i => by
    by_cases q : ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O
    · have m : ∀ j, x j ∈ O := fun j => q _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ j)))
      refine ⟨fun j => ⟨x j, m j⟩, ?_⟩
      show _ ≤ O.valuation (Matrix.of fun i j => D₀ i (x j)).det ^ l
      rw [d₀, Matrix.det_one, map_one, one_pow, O.valuation_le_one_iff]
      exact mul_mem (mul_mem (q _ (Finset.mem_insert_self _ _)) (by cases o; exacts [O.one_mem, m _])) (pow_mem π.2 _)
    · obtain ⟨u, m, t⟩ := (key l _).2 (by rw [map_mul]; exact theta_mul_mem_addition_law hg o) O ⟨a, b⟩ π ((eventually_norm_sub_fderiv_le_second_variable O a π).1 i)
      rw [one_mul, ← p2 O q] at t
      exact ⟨fun j => ⟨u j, m j⟩, t⟩
  have s2 : ∀ m g, ValuedFieldPolynomials_2.valuation_level_condition D₀ μ' m g → K.val g ∈ ThetaAdditionLaw D' m := fun m g h => (key m g).1 fun O o π p => by
    obtain ⟨u, t⟩ := h O o.1 o.2 ⟨π, (O.valuation_le_one_iff π).1 p.2.1.le⟩ ((eventually_norm_sub_fderiv_le_second_variable O o.1 _).2 p)
    refine ⟨fun j => u j, fun j => (u j).2, le_trans ?_ (t.trans (one_mul _).ge)⟩
    by_cases q : ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O
    · rw [p1 O q, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, map_mul, map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' p.2.1.le _)
    · exact le_of_eq (by rw [p2 O q])
  have sum_vanishes_iff_on_uniqueness_sets := pr n k K x D₀ f₀.fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) f₀.tb d₀ μ' _ p1
    ⟨l, hypersurface_bound_of_jacobian f₀.tb fun i => subset_adjoin k _ ⟨_, _, s1 (some i), s1 none, ((mul_div_mul_left _ _ symmetric_shear_conjugation).trans (div_one _)).symm⟩⟩ _ le_rfl
  rw [← dg]
  refine dyadic_degree_bounds finrank_pos ?_
  generalize 2 ^ 2 ^ (n + 12) = m at sum_vanishes_iff_on_uniqueness_sets
  obtain ⟨y, ty, my⟩ := exists_transcendence_basis_in_set f₀.tb {a | ∃ g g', ValuedFieldPolynomials_2.valuation_level_condition D₀ μ' m g ∧ ValuedFieldPolynomials_2.valuation_level_condition D₀ μ' m g' ∧ a = g / g'} (hypersurface_bound_of_jacobian f₀.tb fun _ => sum_vanishes_iff_on_uniqueness_sets.ge mem_top).1
  choose g g' r r' e using my
  obtain rfl := funext e
  have L := uniform_algebra_bounds_of_dehomogenization k N gt.1 _ z' D' f'
  have mu := fun a => (L a).2.1
  obtain ⟨c, c0, hc⟩ := (L 0).2.2.1 _ z D f
  let ν := Module.finBasis K N
  obtain ⟨w, wei_121, θ, exists_theta_ne_zero, hθ⟩ := (exi_138 k N gt.1 _ z' D' f' _ ν).1 gt
  have t := theta_mul_mem_addition_law hθ
  obtain ⟨J, blo_104⟩ := Filter.eventually_atTop.1 ev
  have l₀ : Fin (finrank K N) := ⟨0, finrank_pos⟩
  have sp : ∀ j, Submodule.span k {g | GT.Regular_1 D j g} = ThetaAdditionLaw D j := fun j => le_antisymm (Submodule.span_le.2 fun _ => IntegralFieldExtensions_3.mem_theta_addition_of_regular) fun _ h => Submodule.subset_span (IntegralFieldExtensions_3.derivation_frame_base_change (mem_valuation_submodule_iff.1 h))
  have := lie_102 mu K ν (g := fun a => K.val (g a)) (g' := fun a => K.val (g' a)) (by simpa only [Function.comp_def, map_div₀] using ty.1.map' (f := K.val) Subtype.val_injective)
    (fun a => div_mem (g a).2 (g' a).2) (fun a => ⟨s2 _ _ (r a), s2 _ _ (r' a)⟩) (mul_ne_zero exists_theta_ne_zero (pow_ne_zero J (mul_ne_zero exists_theta_ne_zero (ν.ne_zero l₀)))) (pow_ne_zero _ c0)
    (fun l => by rw [mul_right_comm]; exact mul_pow_mem_graded mu (t l) (t l₀) J) (w + w * J) (uniform_algebra_bounds_of_dehomogenization k N gt.1 _ z D f _).1 fun x => (hc _ x).1
  exact exists_exponential_counting_parameters finrank_pos ((Nat.cast_le.2 this).trans (sp _ ▸ blo_104 _ (((Nat.le_mul_of_pos_left J wei_121).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _))))
end UniformPoints_1.ValuedFieldExtensions.C
