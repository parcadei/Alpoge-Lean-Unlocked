import P.DerivationEmbeddingInvariance_M29818
import P.NumberFieldCoordinateConditions_M69038
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.ExistsResidueSpecialization_M50603
import P.ExistsFiniteTranscendenceBasis_M54753
import P.FactorialMemPrimeOfLogNormBound_M66226
import P.ExistsColumnChoiceForDetProduct_M99890
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.DedekindIdeal.P
open UniformBounds_1 UniformBounds_1.ValuationFamily ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedFieldExtensions_6 Set IsDedekindDomain
variable {k K N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]

theorem fraction_field_polynomial_transport (h_loc_21430 : ValuationSubring K) [IsDiscreteValuationRing h_loc_21430] {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B N] [IsFractionRing B N] (φ : h_loc_21430 →+* B)
    (e : ∀ a, algebraMap B N (φ a) = algebraMap K N a) (P : Ideal B) (m : P.IsPrime) (h : P.comap φ = IsLocalRing.maximalIdeal h_loc_21430) :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = h_loc_21430 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible h_loc_21430
  have p : φ π ∈ P := h.ge hπ.not_isUnit
  have p0 : algebraMap K N π ≠ 0 := (map_ne_zero _).2 fun z => hπ.ne_zero (Subtype.ext z)
  obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum B, v.asIdeal = P := ⟨⟨P, m, fun z => p0 (by rw [← e, Ideal.mem_bot.1 (z.le p), map_zero])⟩, rfl⟩
  have l : h_loc_21430 ≤ (v.valuation N).valuationSubring.comap (algebraMap K N) := fun a u => (congrArg _ (e ⟨a, u⟩)).ge.trans (v.valuation_le_one (φ ⟨a, u⟩))
  refine ⟨(v.valuation N).valuationSubring, inferInstance, (h_loc_21430.eq_of_le_of_ne_top l fun z => ?_).symm⟩
  have a : v.valuation N (algebraMap K N (π : K)⁻¹) ≤ 1 := z.ge (ValuationSubring.mem_top (π : K)⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0), ← e] at a
  exact a.not_gt ((v.valuation_lt_one_iff_mem _).2 p)

theorem exists_field_extension_of_integral [FiniteDimensional K N] [Algebra.IsSeparable K N] (h_loc_21430 : ValuationSubring K) [IsDiscreteValuationRing h_loc_21430] :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = h_loc_21430 := by
  have := IsIntegralClosure.isDedekindDomain h_loc_21430 K N (integralClosure h_loc_21430 N)
  have := IsIntegralClosure.isFractionRing_of_finite_extension h_loc_21430 K N (integralClosure h_loc_21430 N)
  obtain ⟨P, m, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure h_loc_21430 N) (IsLocalRing.maximalIdeal h_loc_21430) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  exact fraction_field_polynomial_transport h_loc_21430 (algebraMap h_loc_21430 (integralClosure h_loc_21430 N)) (fun a => rfl) P m.isPrime h

theorem combine_projector_height_bounds [Algebra.IsAlgebraic K N] {O : ValuationSubring N} (h : DualDerivationBasis k O) : DualDerivationBasis k (O.comap (algebraMap K N)) := by
  refine ⟨(IntermediateFieldBases_1.comap_dvr_or_range_integral O h.1 _).resolve_left fun q => ?_, fun c => (IsScalarTower.algebraMap_apply k K N c ▸ h.2 c : algebraMap K N (algebraMap k K c) ∈ O)⟩
  obtain ⟨π, p0, p1, -⟩ := ValuationCoordinates.compatible_lattice_coefficients.eventually_norm_sub_fderiv_le_second_variable h.1
  let _ := ((algebraMap K N).codRestrict O q).toAlgebra
  have : IsScalarTower K O N := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((Algebra.IsIntegral.isIntegral (R := K) π⁻¹).tower_top (A := O))
  have a := O.valuation_le_one y
  rw [show (y : N) = π⁻¹ from e, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0)] at a
  exact a.not_gt p1

theorem valuation_eq_uniformizer_pow_2 {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : siegel_uniformization_1 O π) (x0 : x ≠ 0) (x1 : O.valuation x < 1) : ∃ e : ℕ, 0 < e ∧ O.valuation x = O.valuation π ^ e := by
  obtain ⟨e, ε, a, b⟩ := IntermediateFieldBases_1.factorial_mem_prime_of_log_norm_bound O h u.2.1 u.2.2 x0 x1
  exact ⟨e + 1, e.succ_pos, by rw [b, map_mul, a, one_mul, map_pow]⟩
theorem residue_factors_through_zmod {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : siegel_uniformization_1 O π) (x0 : x ≠ 0) : ∃ n : ℤ, O.valuation x = O.valuation (π ^ n) := by
  rcases lt_trichotomy (O.valuation x) 1 with l | l | l
  · exact (valuation_eq_uniformizer_pow_2 h u x0 l).elim fun e q => ⟨e, by rw [q.2, zpow_natCast, map_pow]⟩
  · exact ⟨0, by rw [l, zpow_zero, map_one]⟩
  · refine (valuation_eq_uniformizer_pow_2 h u (inv_ne_zero x0) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)).elim fun e q => ⟨-e, ?_⟩
    rw [zpow_neg, zpow_natCast, map_inv₀, map_pow, ← q.2, map_inv₀, inv_inv]
theorem recursive_weight_bound {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {p J : Γ} (p0 : 0 < p) (p1 : p < 1) (complex_block_matrix : 0 < J) (m : ℕ) (a b : ℤ) : J ^ m * p ^ a ≤ 1 * (J * p ^ b) ^ m ↔ b * m ≤ a := by
  rw [one_mul, mul_pow, mul_le_mul_iff_right₀ (pow_pos complex_block_matrix m), ← zpow_natCast (p ^ b), ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ p0 p1]
theorem exists_uniform_integral_span_bound {e : ℕ} (e0 : 0 < e) (m : ℕ) (n : ℤ) : (1 - e : ℤ) * m ≤ e * n ↔ (0 : ℤ) * m ≤ n + (m - m ⌈/⌉ e : ℕ) := by
  have a : ∀ t, m ⌈/⌉ e ≤ t ↔ m ≤ e * t := fun t => ceilDiv_le_iff_le_mul e0
  have b := (a m).2 (Nat.le_mul_of_pos_left m e0)
  have c := (a _).1 le_rfl
  rw [Nat.cast_sub b]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + m from le_of_mul_le_mul_left (a := (e : ℤ)) (by linarith [Int.natCast_nonneg m]) (Int.natCast_pos.2 e0))
    have := (a t).2 (by zify; nlinarith)
    omega
  · intro h
    zify at c e0
    nlinarith

variable [Fintype σ] [DecidableEq σ]
theorem etale_solution_iff_normalized {D : σ → Derivation k K K} {O : ValuationSubring K} {m : ℕ} {g b : K} (exi_122 : b ≠ 0) : EtaleSolution D O m g (O.valuation b) ↔ EtaleSolution D O m (b⁻¹ * g) 1 :=
  ⟨fun h => h.smul (by rw [← map_mul, inv_mul_cancel₀ exi_122, map_one]), fun h => mul_inv_cancel_left₀ exi_122 g ▸ h.smul (mul_one _).le⟩

variable [CharZero k] [Algebra.IsAlgebraic K N] {z : σ → K} {D₀ : σ → Derivation k K K} {D : σ → Derivation k N N}
theorem exists_column_choice_for_det_product (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : etale_solution_closure_laws) (eta_100 : polynomial_relation_condition_18) (f₀ : OrthogonalTripotentDecomposition z D₀) (f : OrthogonalTripotentDecomposition (algebraMap K N ∘ z) D) {O : ValuationSubring N} {h_loc_21430 : ValuationSubring K}
    (o : O.comap (algebraMap K N) = h_loc_21430) (d : DualDerivationBasis k O) {π : N} {π₀ : K} (u : siegel_uniformization_1 O π) (u₀ : siegel_uniformization_1 h_loc_21430 π₀) {e : ℕ} (e0 : 0 < e) (he : O.valuation (algebraMap K N π₀) = O.valuation π ^ e)
    (m : ℕ) (g : K) : EtaleSolution D O m (algebraMap K N g) 1 ↔ EtaleSolution D₀ h_loc_21430 m (g * π₀ ^ (m - m ⌈/⌉ e)) 1 := by
  have d₀ : DualDerivationBasis k h_loc_21430 := o ▸ combine_projector_height_bounds d
  have sec_103 : ∀ w, eval_complexity_bound D (algebraMap K N ∘ w) = algebraMap K N (eval_complexity_bound D₀ w) := fun w => by
    rw [eval_complexity_bound, eval_complexity_bound, RingHom.map_det]
    exact congrArg _ (Matrix.ext fun a b => exists_residue_specialization f₀.tb f₀.dual D f.dual a (w b))
  rcases dvd_of_locally_bounded_ratio k K f₀.fg σ z D₀ f₀ h_loc_21430 d₀ with h | ⟨w, i, s₀, w₀⟩
  · cases m with
    | zero =>
      rw [vanishing_of_opposite_linear_forms, vanishing_of_opposite_linear_forms, Nat.zero_sub, pow_zero, mul_one]
      exact (map_sub_sum_zsmul o).le_one_iff_le_one
    | succ m =>
      have a : ∀ g, EtaleSolution D₀ h_loc_21430 (m + 1) g 1 := fun g => by simpa using ((h 1).pow m).mul (h g)
      obtain ⟨w, tez_100, twm_100⟩ := a g
      refine iff_of_true ⟨algebraMap K N ∘ w, fun i => (pow_mul_mem_of_span_mul_le o).2 (tez_100 i), ?_⟩ (a _)
      rw [one_mul, ← map_pow] at twm_100
      rw [one_mul, sec_103, ← map_pow, ← map_pow]
      exact (map_sub_sum_zsmul o _ _).2 twm_100
  have s : is_valuation_minimal k O (algebraMap K N ∘ w) i := ⟨up s₀.1, valuation_eval_var_lt_one o s₀.2.1, fun P a b => valuation_aeval_eq_one_map o (s₀.2.2 P a b)⟩
  have s' := (dvd_of_frequently_pow_dvd k N f.fg σ O _ i s).2.2.2.1 π u
  obtain ⟨D₁, f₁, -⟩ := (exists_homogeneous_of_bounded_polynomial k N f.fg σ _ s.1).1
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial k N f.fg σ _ s'.1).1
  obtain ⟨c, c0, hc⟩ := (eta_100 k N f.fg σ _ D₁ f₁ O i π D' s u f').1
  have c1 : O.valuation (c : N) = 1 := by
    have n : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    have a := (O.valuation_le_one_iff _).2 (d.2 (c : k)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 n)), map_natCast] at a
    exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O c)) a
  have p0 := (Valuation.pos_iff O.valuation).2 u.1
  have eventually_eq_of_equal_invariants := ((exists_homogeneous_of_bounded_polynomial k K f₀.fg σ w s₀.1).2 z D₀ f₀).1
  have v1 := (O.valuation.map_eq_of_sub_lt (hc.trans_eq c1.symm)).trans c1
  have v2 : O.valuation ((algebraMap K N ∘ w) i) = O.valuation π ^ e := ((map_sub_sum_zsmul o).eq_iff.2 (le_antisymm (u₀.2.2 _ w₀.2.1) (w₀.2.2 _ u₀.2.1))).trans he
  rw [map_div₀, map_mul, v2, div_eq_one_iff_eq (pow_pos p0 e).ne'] at v1
  have v3 : O.valuation (eval_complexity_bound D (Function.update (algebraMap K N ∘ w) i π)) = O.valuation (algebraMap K N (eval_complexity_bound D₀ w)) * O.valuation π ^ (1 - e : ℤ) := by
    rw [← sec_103, ((exists_homogeneous_of_bounded_polynomial k N f.fg σ _ s'.1).2 _ D f).2 D' f' (algebraMap K N ∘ w), map_mul, zpow_sub₀ p0.ne', zpow_one, zpow_natCast, mul_assoc, ← mul_div_assoc, v1,
      div_self (pow_pos p0 e).ne', mul_one]
  rw [(finite_bound_of_analytic_condition k N f.fg σ _ D f O d).2.1 _ i m _ _ s' (by rwa [Function.update_self]), (finite_bound_of_analytic_condition k K f₀.fg σ z D₀ f₀ h_loc_21430 d₀).2.1 w i m _ _ s₀ w₀, v3]
  rcases eq_or_ne g 0 with rfl | symmetric_shear_conjugation
  · simp
  obtain ⟨n, hn⟩ := residue_factors_through_zmod d₀.1 u₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero m eventually_eq_of_equal_invariants)) symmetric_shear_conjugation)
  have g1 : h_loc_21430.valuation g = h_loc_21430.valuation (eval_complexity_bound D₀ w ^ m * π₀ ^ n) := by rw [map_mul, ← hn, ← map_mul, mul_inv_cancel_left₀ (pow_ne_zero m eventually_eq_of_equal_invariants)]
  have g2 : O.valuation (algebraMap K N g) = O.valuation (algebraMap K N (eval_complexity_bound D₀ w ^ m * π₀ ^ n)) := (map_sub_sum_zsmul o).eq_iff.2 g1
  have q0 := (Valuation.pos_iff h_loc_21430.valuation).2 u₀.1
  rw [g2, map_mul, map_mul, map_pow, map_pow, map_zpow₀, map_zpow₀, he, ← zpow_natCast _ e, ← zpow_mul, recursive_weight_bound p0 u.2.1 ((Valuation.pos_iff _).2 ((map_ne_zero _).2 eventually_eq_of_equal_invariants)), exists_uniform_integral_span_bound e0,
    ← recursive_weight_bound q0 u₀.2.1 ((Valuation.pos_iff _).2 eventually_eq_of_equal_invariants), zpow_zero, mul_one, map_mul, g1, map_mul, map_pow, map_pow, map_zpow₀, zpow_add₀ q0.ne', zpow_natCast, mul_assoc]

theorem prime_specialization_of_uniformizer (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : etale_solution_closure_laws) (eta_100 : polynomial_relation_condition_18) (f : OrthogonalTripotentDecomposition (algebraMap K N ∘ z) D) : ∃ D₀ μ, OrthogonalTripotentDecomposition (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧
    ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g, ConvexEquivariantParametrization D₀ μ m (fun O => ht x O ^ c) g ↔ PairedRepresentationBounds D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g) := by
  have tb : IsTranscendenceBasis k z := IsTranscendenceBasis.of_comp_algebraMap f.tb
  have := tb.isAlgebraic_field
  obtain ⟨D₀, f₀, -⟩ := (exists_homogeneous_of_bounded_polynomial k K (fg_of_algebraic_extension z f.fg) σ z tb).1
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k K
  have : FiniteDimensional K N := extension_valuation_condition.fin (extension_valuation_condition.top K f.fg)
  let E : ValuationSubring K → Set ℕ := fun h_loc_21430 => {e | 0 < e ∧ ∃ O π π₀, O.comap (algebraMap K N) = h_loc_21430 ∧ DualDerivationBasis k O ∧ siegel_uniformization_1 O π ∧ siegel_uniformization_1 h_loc_21430 π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e}
  have ex : ∀ O, DualDerivationBasis k O → ∃ e π π₀, 0 < e ∧ siegel_uniformization_1 O π ∧ siegel_uniformization_1 (O.comap (algebraMap K N)) π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e := fun O d => by
    obtain ⟨π, u⟩ := ValuationCoordinates.compatible_lattice_coefficients.eventually_norm_sub_fderiv_le_second_variable d.1
    obtain ⟨π₀, u₀⟩ := ValuationCoordinates.compatible_lattice_coefficients.eventually_norm_sub_fderiv_le_second_variable (combine_projector_height_bounds (K := K) d).1
    obtain ⟨e, e0, he⟩ := valuation_eq_uniformizer_pow_2 d.1 u ((map_ne_zero (algebraMap K N)).2 u₀.1) (valuation_eval_var_lt_one rfl u₀.2.1)
    exact ⟨e, π, π₀, e0, u, u₀, he⟩
  refine ⟨D₀, fun h_loc_21430 => max 1 (sInf (E h_loc_21430)), f₀, fun _ => lt_max_of_lt_left one_pos, fun ι _ x c m g => ?_⟩
  have lc : ∀ {O h_loc_21430 π π₀ e}, O.comap (algebraMap K N) = h_loc_21430 → DualDerivationBasis k O → siegel_uniformization_1 O π → siegel_uniformization_1 h_loc_21430 π₀ → 0 < e → O.valuation (algebraMap K N π₀) = O.valuation π ^ e →
      (EtaleSolution D O m (algebraMap K N g) (ht (algebraMap K N ∘ x) O ^ c) ↔ EtaleSolution D₀ h_loc_21430 m (g * π₀ ^ (m - m ⌈/⌉ e)) (ht x h_loc_21430 ^ c)) := fun {O h_loc_21430 π π₀ e} o d u u₀ e0 he => by
    obtain ⟨b, exi_122, evr_100, blm_100⟩ := top N h_loc_21430 x
    have def_100 : O.valuation (algebraMap K N b) = ht (algebraMap K N ∘ x) O := (blm_100 O).antisymm (pointed_extension_bound
      (by simpa using (map_sub_sum_zsmul o 1 b).2 ((map_one _).trans_le ((one_le_height x h_loc_21430).trans_eq evr_100.symm))) fun i => (map_sub_sum_zsmul o (x i) b).2 ((log_height_le_of_comparison x h_loc_21430 i).trans_eq evr_100.symm))
    rw [← def_100, show ht x h_loc_21430 = _ from evr_100.symm, ← map_zpow₀, ← map_zpow₀, ← map_zpow₀, etale_solution_iff_normalized ((map_ne_zero _).2 (zpow_ne_zero c exi_122)), etale_solution_iff_normalized (zpow_ne_zero c exi_122), ← map_inv₀, ← map_mul, ← mul_assoc]
    exact exists_column_choice_for_det_product exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition eta_100 f₀ f o d u u₀ e0 he m _
  refine ⟨fun h O d => ?_, fun h h_loc_21430 d₀ π₁ u₁ => ?_⟩
  · obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O d
    have l : max 1 (sInf (E (O.comap (algebraMap K N)))) ≤ e := max_le e0 (Nat.sInf_le ⟨e0, O, π, π₀, rfl, d, u, u₀, he⟩)
    have a := h _ (combine_projector_height_bounds d) π₀ u₀
    have mu_ne_zero : 0 < max 1 (sInf (E (O.comap (algebraMap K N)))) := lt_max_of_lt_left one_pos
    beta_reduce at a
    generalize max 1 (sInf (E (O.comap (algebraMap K N)))) = μ at l a mu_ne_zero
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.sub_le_sub_left ((ceilDiv_le_iff_le_mul e0).2 (((ceilDiv_le_iff_le_mul mu_ne_zero).1 le_rfl).trans (Nat.mul_le_mul_right (m ⌈/⌉ μ) l))) m)
    refine (lc rfl d u u₀ e0 he).2 ?_
    rw [hr, pow_add, ← mul_assoc, mul_comm]
    exact a.smul (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' u₀.2.1.le r))
  · have := d₀.1
    obtain ⟨O, d, rfl⟩ := exists_field_extension_of_integral (N := N) h_loc_21430
    obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩
    obtain ⟨e0, O', π, π₀, o, d', u, u₀, he⟩ := Nat.sInf_mem (s := E (O.comap (algebraMap K N))) ⟨e, e0, O, π, π₀, rfl, ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩, u, u₀, he⟩
    beta_reduce
    rw [max_eq_right e0]
    exact (lc o d' u u₁ e0 (((map_sub_sum_zsmul o).eq_iff.2 (le_antisymm (u₀.2.2 _ u₁.2.1) (u₁.2.2 _ u₀.2.1))).trans he)).1 (h O' d')
end UniformPoints_1.DedekindIdeal.P
