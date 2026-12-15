import P.EtaleSolutionProductRatio_M43977
import P.EvalWeightedHomogeneousScale_M87254

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuationSupport_2
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set Module UniformBounds_1.ValuationSubfield
open DynamicalSetting_1 (base_field)
theorem mem_specialization_iff_exists_transfer {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ exists_residue_specialization φ G ↔ ∃ g ∈ G, (g, b) ∈ transfer_invariant_valuation_predicate φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, projection_mem_transfer.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (projection_mem_transfer.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem exists_normal_closure_valuations (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (exi_138 : eventual_linear_change_height_criterion) (uniform_bound_of_auxiliary_estimates : intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : ideal_extension_condition) (psi : sized_presentation_condition) (valuation_finiteness_of_ideal_condition : box_specialization_span_condition) {k F K σ β κ : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F]
    [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra base_field k] [Algebra base_field F] [IsScalarTower base_field k F] (coordinate_bound_of_growth : extension_valuation_condition base_field k) (ge : GeometricReductionHypotheses k K) [Fintype σ] [DecidableEq σ]
    {z : σ → K} {D : σ → Derivation k K K} (f : OrthogonalTripotentDecomposition z D) {n N : ℕ} (uniform_arithmetic_bounds : Box k F (ThetaAdditionLaw D n : Set K) N) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {s : β → F} {y : κ → K}
    (residue_approximation_of_discrete_norm : IsTranscendenceBasis base_field s) (ty : IsTranscendenceBasis F y) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra base_field S) (_ : IsScalarTower F K S) (_ : IsScalarTower base_field F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation base_field S S) (a : K), OrthogonalTripotentDecomposition (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ ∧ a ≠ 0 ∧ ∀ M (x : Fin M → K),
      ∃ Ψ : ℕ → ℕ → Submodule F S, Ab (algebraMap F S ∘ s) Δ (algebraMap K S ∘ x) Ψ ∧ bounded_span_condition (Ψ n 0) (algebraMap K S a) ξ N ∧
        (IsEmpty κ → ∀ w, 1 ∈ Ψ w 0 → (∀ i, ξ i ∈ Ψ w 0) → Ari_100 k K w) ∧
        (GeneralType_1 k K → ∃ m, ∀ w c, ∃ θ ≠ 0, ∀ g, algebraMap K S g ∈ Ψ w c → θ * g ∈ span F (ThetaAdditionLaw D (w + c * m) : Set K)) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, coordinate_values, j, a, fr, tendsto_padic_of_pow_dvd_sub, hξ, top_fg_of_sup_field_range, tt, exists_local_derivation_coordinates, un, exists_injective_matrix_extension, lo, hc, hs, hx, hj, hF, definable_formula_forall_of_reindex, hV, a0, hγ⟩ :=
    valuation_finiteness_of_ideal_condition k F K coordinate_bound_of_growth f.fg ge _ N uniform_arithmetic_bounds β κ s y residue_approximation_of_discrete_norm ty
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  have h_loc_24303 : IsTranscendenceBasis Ω (Sum.elim ξ (j ∘ y)) := transcendence_basis_tower exists_local_derivation_coordinates.1 tt.isAlgebraic_field (by
    rintro _ ⟨i | i, rfl⟩
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin ⟨i, rfl⟩]) (by rw [Fintype.card_sum (α := Option β), add_comm])
  obtain ⟨lie_word_valuation_family, fL, -⟩ := (exists_homogeneous_of_bounded_polynomial Ω L (extension_valuation_condition.top Ω top_fg_of_sup_field_range) _ _ h_loc_24303).1
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial k K f.fg _ _ (is_transcendence_basis_tower tendsto_padic_of_pow_dvd_sub ty)).1
  obtain ⟨c, c0, hc0⟩ := (uniform_algebra_bounds_of_dehomogenization k K f.fg σ z D f 0).2.2.1 _ _ D' f'
  have R := rel uniform_bound_of_auxiliary_estimates ge fr f' fL (by
    rintro (i | i)
    exacts [hξ i, ⟨1, one_ne_zero, 0, by simp⟩])
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ y) i, h⟩ = Sum.elim coordinate_values (algebraMap K S ∘ y) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨fg_top_adjoin_finset, h_arg_12873⟩ := valuation_specialization_of_finite_generation dvd_of_frequently_pow_dvd top_fg_of_sup_field_range exists_local_derivation_coordinates exists_injective_matrix_extension lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, h_finite_45, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field S fg_top_adjoin_finset _ _ h_arg_12873).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, coordinate_values, Δ, c ^ n * a, h_finite_45, mul_ne_zero (pow_ne_zero _ c0) a0, fun M x => ?_⟩
  obtain ⟨Ψ, norm_bound_operator_action, hΨ⟩ := psi Ω L S β (τ ⊕ κ) O φ t _ lie_word_valuation_family (algebraMap F S ∘ s) _ Δ top_fg_of_sup_field_range tt fL exists_local_derivation_coordinates un exists_injective_matrix_extension lo hc hs hY h_finite_45 F (Fin M) (fun i => ⟨j (x i), (hj (x i)).1⟩) hF.le
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap K S ∘ x := funext fun i => (hj (x i)).2
  rw [ex] at norm_bound_operator_action
  have h_iff_17 : ∀ w c b, b ∈ Ψ w c ↔ ∃ g, PairedRepresentationBounds lie_word_valuation_family w (fun O' => ht (j ∘ x) O' ^ c) g ∧ (g, b) ∈ transfer_invariant_valuation_predicate φ := fun w c b => by
    rw [← SetLike.mem_coe, hΨ, mem_specialization_iff_exists_transfer]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' ThetaAdditionLaw D' w), (g, b) ∈ transfer_invariant_valuation_predicate φ := fun w b => by
    simp only [h_iff_17, pow_zero, ← R, mem_theta_law_iff]
  have gj : ∀ g, (j g, algebraMap K S g) ∈ transfer_invariant_valuation_predicate φ := fun g => projection_mem_transfer.2 (hj g)
  refine ⟨Ψ, norm_bound_operator_action, ⟨(map_ne_zero _).2 (mul_ne_zero (pow_ne_zero _ c0) a0), fun γ l => ?_⟩, fun _ w h1 h2 => ?_, fun gt => ?_⟩
  · obtain ⟨G, m, e⟩ := mem_specialization_iff_exists_transfer.1 (hγ γ l)
    refine (m0 _ _).2 ⟨j (c ^ n) * G, mul_mem_of_mem_span_1 _ ?_ m, ?_⟩
    · rintro _ ⟨g, p, rfl⟩
      exact subset_span ⟨_, (hc0 n g).1 p, map_mul _ _ _⟩
    · rw [map_mul, mul_assoc]
      exact mul_mem (gj (c ^ n)) e
  · obtain ⟨G, m, e⟩ := (m0 _ _).1 h1
    choose G' m' e' using fun i => (m0 _ _).1 (h2 i)
    have ne : ThetaAdditionLaw D' w ≠ ⊥ := fun q => by
      have : G = 0 := by simpa [q] using m
      exact one_ne_zero (mem_transfer_zero_iff_smul_eq_zero (this ▸ e))
    refine (uniform_algebra_bounds_of_dehomogenization k K f.fg _ _ D' f' w).2.2.2.1.2 ⟨ne, transcendence_basis_embedding_comparison j _ f'.tb (up (φ := φ) (E := K) (fun c b h => ?_) (r' := coordinate_values) (fun i => ?_) definable_formula_forall_of_reindex) (fun i => tangent_minor_cross_identity j ne (m' i) m) (by simp)⟩
    · obtain ⟨d, rfl⟩ := hF.ge (mem_specialization_iff_exists_transfer.2 ⟨_, ⟨c, rfl⟩, h⟩)
      exact ⟨_, (IsScalarTower.algebraMap_apply F K S d).symm⟩
    · simpa using mul_mem (e' i) (inv_mem_transfer_relation e one_ne_zero)
  · obtain ⟨m, -, g, symmetric_shear_conjugation, hg⟩ := (exi_138 k K f.fg _ _ D' f' _ x).1 gt
    have hg' : PairedRepresentationBounds lie_word_valuation_family m (fun O => (ht (j ∘ x) O)⁻¹) (j g) := coordinate_pow_mem_of_homogeneous_system.2 fun o => by
      rw [R]
      refine subset_span ⟨_, coordinate_pow_mem_of_homogeneous_system.1 hg o, ?_⟩
      cases o <;> simp
    refine ⟨m, fun w c' => ⟨(c ^ (w + c' * m))⁻¹ * g ^ c', mul_ne_zero (inv_ne_zero (pow_ne_zero _ c0)) (pow_ne_zero _ symmetric_shear_conjugation), fun u p => ?_⟩⟩
    obtain ⟨G, q, e⟩ := (h_iff_17 _ _ _).1 p
    have r := map_coefficients_of_algebra_compatibility hg' q
    rw [R] at r
    have e' : (j g ^ c' * G, algebraMap K S (g ^ c' * u)) ∈ transfer_invariant_valuation_predicate φ := by
      rw [map_mul, ← map_pow]
      exact mul_mem (gj (g ^ c')) e
    rw [mul_assoc]
    refine mul_mem_of_mem_span_1 _ (fun v p => subset_span ((hc0 _ _).2 ?_)) (bounded_generated_family_transfer definable_formula_forall_of_reindex (hV _ (mem_specialization_iff_exists_transfer.2 ⟨_, r, e'⟩)))
    rwa [mul_inv_cancel_left₀ (pow_ne_zero _ c0)]

theorem finite_algebra_of_prime_polynomial : UniformBounds_1.theta_addition_bound_of_valuation_descent := by
  intro exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd _ exi_138 _ uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization psi valuation_descent_condition_holds finite_bound_of_valuation_extension uniform_submodule_bound_of_stronger_bound valuation_finiteness_of_ideal_condition k F K _ _ _ _ _ _ _ _ _ _ _ coordinate_bound_of_growth fg ge σ _ _ z D lam W f eventually_zero_of_wronskian_eq_zero uniform_arithmetic_bounds
  classical
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  have arithmetic_parameter_bound_3 : extension_valuation_condition k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := uniform_arithmetic_bounds
    exact T.fg
  obtain ⟨β, _, s, residue_approximation_of_discrete_norm⟩ := GeneratedSubfields.exists_finite_transcendence_basis (coordinate_bound_of_growth.trans arithmetic_parameter_bound_3)
  have := Fintype.ofFinite β
  refine ⟨fun exists_injective_matrix_extension => ?_, fun gt m m0 d lv total_degree_aeval_le_sq => ?_⟩
  · let y : Empty → K := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) K := ⟨fun a => by
      obtain ⟨c, rfl⟩ := exists_injective_matrix_extension a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range y)) c)⟩
    have ty : IsTranscendenceBasis F y := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F y (by simp)
    obtain ⟨derivation_y_eq, exists_map_of_commuting_action, -⟩ := (exists_homogeneous_of_bounded_polynomial F K (extension_valuation_condition.top F fg) _ _ ty).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, h_finite_45, a0, H⟩ := exists_normal_closure_valuations exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd exi_138 uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization psi valuation_finiteness_of_ideal_condition coordinate_bound_of_growth ge f uniform_arithmetic_bounds residue_approximation_of_discrete_norm ty
    obtain ⟨Ψ, norm_bound_operator_action, symplectic_comparison_of_auxiliary_bounds, H, -⟩ := H 2 ![1, a]
    have sc : ∀ (u : K) w b, b ∈ Ψ w 0 → algebraMap K S u * b ∈ Ψ w 0 := fun u w b p => by
      obtain ⟨c, rfl⟩ := exists_injective_matrix_extension u
      rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ p
    have sc' : ∀ (u : K) w b, algebraMap K S u * b ∈ Ψ w 0 → u ≠ 0 → b ∈ Ψ w 0 := fun u w b p n => by
      have := sc u⁻¹ _ _ p
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul] at this
    have derivation_coordinate_eq_sum : eval_complexity_bound derivation_y_eq y = 1 := Matrix.det_isEmpty
    have st := valuation_descent_condition_holds F K S β τ Empty s ξ y derivation_y_eq Δ residue_approximation_of_discrete_norm exists_map_of_commuting_action h_finite_45 2 ![1, a] Ψ a 1 1 (fun _ => a) y (fun _ => 1) lam W 1 0 0 0 norm_bound_operator_action (by
        rintro _ (rfl | ⟨i, -⟩)
        exacts [⟨0, rfl⟩, i.elim]) (top_le_iff.1 fun u _ => (exists_injective_matrix_extension u).elim fun c e => e ▸ IntermediateField.algebraMap_mem _ c)
      ⟨⟨one_ne_zero, fun _ => a0⟩, ⟨⟨0, rfl⟩, fun _ => ⟨1, by simp⟩⟩, ⟨by simp, fun i => i.elim⟩⟩ (derivation_coordinate_eq_sum.trans_ne one_ne_zero) eventually_zero_of_wronskian_eq_zero symplectic_comparison_of_auxiliary_bounds
      (fun v _ => by simpa using sc v _ _ norm_bound_operator_action.one.1)
    have st' : ∀ γ : τ → ℕ, (∀ i, γ i ≤ 1) → ∏ i, ξ i ^ γ i ∈ Ψ (lam + 1) 0 := fun γ l => by
      have := sc' _ _ _ (st γ l 1 (by simp)) (by simp [eta_100, derivation_coordinate_eq_sum, a0, zpow_ne_zero])
      rwa [zero_add] at this
    refine H inferInstance _ (by simpa using st' 0 fun _ => Nat.zero_le _) fun i => ?_
    have := st' (Pi.single i 1) fun j => by rw [Pi.single_apply]; split_ifs <;> simp
    rwa [Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one] at this
  · obtain ⟨κ, _, _, y, derivation_y_eq, exists_map_of_commuting_action, g, symmetric_shear_conjugation, hg⟩ := lv
    obtain rfl : Fintype.card κ = d := by
      rw [← exists_map_of_commuting_action.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at total_degree_aeval_le_sq
      exact_mod_cast total_degree_aeval_le_sq
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, h_finite_45, a0, H⟩ := exists_normal_closure_valuations exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd exi_138 uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization psi valuation_finiteness_of_ideal_condition coordinate_bound_of_growth ge f uniform_arithmetic_bounds residue_approximation_of_discrete_norm exists_map_of_commuting_action.tb
    let e := (Fintype.equivFin (Option κ)).symm
    obtain ⟨M, x, analytic_estimate_of_homogeneous_cone⟩ := finite_bound_of_valuation_extension F K exists_map_of_commuting_action.fg κ y derivation_y_eq exists_map_of_commuting_action m m0 a a0 _ (fun i => g * (e i).elim 1 y) fun i => coordinate_pow_mem_of_homogeneous_system.1 hg _
    obtain ⟨Ψ, norm_bound_operator_action, symplectic_comparison_of_auxiliary_bounds, -, H⟩ := H M x
    obtain ⟨c, hc⟩ := uniform_submodule_bound_of_stronger_bound F K S β τ κ s ξ y derivation_y_eq Δ residue_approximation_of_discrete_norm exists_map_of_commuting_action h_finite_45 M x Ψ a m _ _ lam W norm_bound_operator_action analytic_estimate_of_homogeneous_cone eventually_zero_of_wronskian_eq_zero symplectic_comparison_of_auxiliary_bounds
    obtain ⟨m', H⟩ := H gt
    refine ⟨c * m', fun J => ?_⟩
    obtain ⟨θ, t0, H⟩ := H ((lam + 1) * m * W * J) c
    obtain ⟨T, hT⟩ := (uniform_algebra_bounds_of_dehomogenization k K fg σ z D f ((lam + 1) * m * W * J + c * m')).1
    refine count_1 exists_map_of_commuting_action.tb.1 symmetric_shear_conjugation (mul_ne_zero t0 (pow_ne_zero (m * J) a0)) ⟨T, by rw [← hT, span_span_of_tower]⟩ (U := map_aeval_eq_zero_of_ker_le F fun i => g * (e i).elim 1 y)
      (fun o => subset_span ⟨e.symm o, by simp⟩) fun u p => ?_
    rw [mul_assoc θ]
    exact H _ (hc J u p)

end UniformBounds_1.ValuationSupport_2
