import P.ArithmeticAction_M11442

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.A
open Matrix Filter Topology IsUltrametricDist finite_scale_index.L finite_scale_index.E.comm_ring_condition Module
open NormedSpace (exp)
open E (complex_linear_map_of_rational PeriodIsogenyData rational_matrix_point_condition)
open indexed_polynomial_row (polynomial_base number_field_valuation_bounds_1)
open E.ContinuousPrimeFamilies (exists_generic_point_of_prime normalized_inverse_of_generic_point ThetaOrbitSeparation)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
variable {n l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n}

theorem analytic_growth_estimate_1 (mk : extended_lie_algebra n) {Q : transform_compatible n ℤ} (hQ : (local_parameter ℝ Q).PosDef) {s s' : transform_compatible n ℚ_[l]} (i : s' * s = 1)
    (q : sᵀ * local_parameter ℚ_[l] Q * s = local_parameter ℚ_[l] Q) {ι : Type} [Finite ι] (F : ∀ (R : Type) [CommRing R], transform_compatible n R → transform_compatible n R → ι → R)
    (f1 : ∀ (R : Type) [CommRing R] (S : Subring R) e e', GeneratedFunctionAlgebra S e → GeneratedFunctionAlgebra S e' → ∀ p, F R e e' p ∈ S)
    (f2 : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') e e' p, f (F R e e' p) = F R' (f.mapMatrix e) (f.mapMatrix e') p)
    (map_ring_bifiltration_exp_mul_exp : ∀ (k : ℕ) u u', F ℚ_[l] (s ^ k * u) (u' * s' ^ k) = F ℚ_[l] u u') {ε : ℝ} (h : 0 < ε) :
    ∃ (e e' g g' : transform_compatible n ℚ) (k j : ℕ), 0 < j ∧ e * e' = 1 ∧ g * g' = 1 ∧ GeneratedFunctionAlgebra (lie_functional_bound l) (g * e') ∧ GeneratedFunctionAlgebra (lie_functional_bound l) (e * g') ∧
      F ℚ e e' = F ℚ g g' ∧ ‖s' ^ (k + j) * intermediate_field_of_polynomial_hypotheses ℚ_[l] (g * e') * s ^ k - 1‖ < ε := by
  obtain ⟨C, H⟩ := dist_le_of_rare_residue_error (l := l) mk hQ
  have integrable_fderiv_smul : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' G b using fun k : ℕ => H _ _ (integrable_fderiv_smul k) (inv_pow' q k)
  obtain ⟨X, -, φ, local_congruence_of_intertwining, tt⟩ := (isCompact_closedBall (0 : transform_compatible n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * intermediate_field_of_polynomial_hypotheses ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (G k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using f1 _ AnalyticParametrization (of fun i j k => e k i j) (of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, F ℚ (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := exists_int_of_padic_norm_le_one (f1 _ _ _ _ (G k).s (G k).s' p) (by
      have m := f1 _ _ _ _ (norm_le_one_iff_integral.1 (G k).b) (norm_le_one_iff_integral.1 (G k).b') p
      rw [← map_ring_bifiltration_exp_mul_exp k, ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (integrable_fderiv_smul k), one_mul, mul_one, ← f2] at m
      exact m)
    have v := hB p k
    rw [show F (ℕ → ℚ) (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = F ℚ (e k) (e' k) p from
      f2 _ _ (Pi.evalRingHom (fun _ : ℕ => ℚ) k) _ _ p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => F ℚ (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (local_congruence_of_intertwining (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  refine ⟨e k, e' k, e k', e' k', k, j + 1, j.succ_pos, (G k).inv, (G k').inv, (G k').s.mul (G k).s', (G k).s.mul (G k').s', eq,
    lt_of_eq_of_lt ?_ ((galois_valuation_estimate (G k).b' _).trans_lt d)⟩
  rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (intermediate_field_of_polynomial_hypotheses _ (e k)), ← map_mul, (G k).inv, map_one, one_mul, integrable_fderiv_smul, ← add_assoc, ← hj, map_mul]
  simp only [mul_assoc]

theorem mem_of_tendsto_scaled_difference (𝒩 : Submodule ℚ_[l] (transform_compatible n ℚ_[l])) {t : ℕ → ℚ_[l]} {a : ℕ → transform_compatible n ℚ_[l]} {X} (h : ∀ i, t i ≠ 0 ∧ 1 + t i • a i - 1 ∈ 𝒩)
    (ha : Tendsto a atTop (𝓝 X)) : X ∈ 𝒩 := 𝒩.closed_of_finiteDimensional.mem_of_tendsto ha (.of_forall fun i =>
  (𝒩.smul_mem_iff (h i).1).1 (add_sub_cancel_left 1 (t i • a i) ▸ (h i).2))

theorem exists_padic_ad_approximation {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {w : transform_compatible n ℚ_[l]} (a : SurjectiveParabolicLieEndomorphism L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ y, (∀ 𝒩 : Submodule ℚ_[l] (transform_compatible n ℚ_[l]), (∀ m : ℕ, w ^ m - 1 ∈ 𝒩) → ad L ℚ_[l] y ∈ 𝒩) ∧
      (∀ G : Submonoid (transform_compatible n ℚ_[l]), w ∈ G → automorphy_factor_submodule l G (ad L ℚ_[l] y)) ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, SurjectiveParabolicLieEndomorphism L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := eta_100 (l := l) d
  obtain ⟨y, rfl⟩ := E.ContinuousPrimeFamilies.aev_100 blo_104 X _ b (fun k => ⟨pow_ne_zero k analytic_at_of_local_condition, by rw [a1]; exact parabolic_lie_automorphism_pow a _⟩) weight_lt_of_forall_direction_lt a2
  refine ⟨y, fun 𝒩 h => mem_of_tendsto_scaled_difference 𝒩 (fun k => ⟨pow_ne_zero k analytic_at_of_local_condition, by rw [a1]; exact h _⟩) a2,
    fun G m => automorphy_factor_submodule.limit_mem_automorphy_submodule (fun k => by rw [a1]; exact pow_mem m _) a2, fun z hz => ?_, fun s hs e => commute_of_commute_padic_limit d a1 a2 (by rw [hs y, e])⟩
  have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
  have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem exists_bounded_preimage_mod_kernel {V : polynomial_base n ℚ_[l]} {A : transform_compatible n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := by rintro _ ⟨x, m, rfl⟩; exact s x m
  have inj : ∀ x ∈ V.map A.mulVecLin, A *ᵥ x = 0 → x = 0 := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have e := Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (f := A.mulVecLin) le) (finrank_map_mul_vec_of_injective_on inj)
  obtain ⟨C, -, hC⟩ := ((A * A).mulVecLin.domRestrict (V.map A.mulVecLin)).exists_antilipschitzWith
    (eq_bot_iff.2 fun x m => Subtype.ext (inj _ x.2 (h _ (le x.2) ((mulVec_mulVec _ _ _).trans m))))
  refine ⟨max 1 (C * ‖A‖), le_max_left _ _, fun x m => ?_⟩
  obtain ⟨y, my, specialize_coefficients⟩ := e.ge ⟨x, m, rfl⟩
  obtain ⟨z, prime_ideal_matrix_lift, rfl⟩ := e.ge my
  replace specialize_coefficients : A *ᵥ A *ᵥ z = A *ᵥ x := specialize_coefficients
  have d : dist z 0 ≤ C * dist ((A * A) *ᵥ z) ((A * A) *ᵥ 0) := hC.le_mul_dist ⟨z, prime_ideal_matrix_lift⟩ 0
  rw [mulVec_zero, dist_zero_right, dist_zero_right, ← mulVec_mulVec, specialize_coefficients] at d
  exact ⟨z, le prime_ideal_matrix_lift, d.trans ((mul_le_mul_of_nonneg_left (padic_norm_mul_vec_le A x) C.2).trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))), by rw [mulVec_sub, specialize_coefficients, sub_self]⟩

section
variable {π π' : transform_compatible n ℚ_[l]}
theorem admissible_matrix_of_ad_mem {W : polynomial_base n ℚ_[l]} {v : transform_compatible n ℚ_[l]} (h : padic_matrix_condition L W v) (k : ∀ x ∈ W, ad L ℚ_[l] x ∈ coordinate_linear_map_2 π π') : is_admissible_matrix L π π' v :=
  admissible_matrix_iff.2 ⟨h.1, NonUnitalAlgebra.adjoin_le (S := coordinate_linear_map_2 π π') (by rintro _ ⟨x, m, rfl⟩; exact k x m) h.2.2⟩
variable (L π π') in
def hypersurface_coefficient_family (ζ : transform_compatible n ℚ_[l]) : Prop := is_admissible_matrix L π π' ζ ∧ ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 ∧ ∀ g, is_admissible_matrix L π π' g → g * ζ = ζ * g
theorem hypersurface_coefficient_family.exi_104 {ζ : transform_compatible n ℚ_[l]} (h : hypersurface_coefficient_family L π π' ζ) : ‖ζ‖ ≤ 1 ∧ ∃ ζ', hypersurface_coefficient_family L π π' ζ' ∧ ζ * ζ' = 1 := by
  obtain ⟨ζ', i, b, b'⟩ := square_corner_bounds_inv (h.2.1.trans_lt (pow_lt_one₀ tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom two_ne_zero))
  refine ⟨b, ζ', ⟨h.1.exi_104 i, ?_, fun g a => ?_⟩, i⟩
  · rw [norm_sub_rev, show 1 - ζ' = (ζ - 1) * ζ' by rw [sub_mul, i, one_mul]]
    exact (galois_valuation_estimate b' _).trans h.2.1
  · rw [← mul_one (ζ' * g), ← i, ← mul_assoc, mul_assoc ζ', h.2.2 g a, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
theorem hypersurface_coefficient_family.tendsto_of_flat_valuation_transfer : hypersurface_coefficient_family L π π' 1 := ⟨is_admissible_matrix.tendsto_of_flat_valuation_transfer, by simp, by simp⟩
variable (L π π') in
def prime_ideal_matrix_lift (H : Submonoid (transform_compatible n ℚ_[l])) : Submonoid (transform_compatible n ℚ_[l]) where
  carrier := {g | ∃ α ∈ H, is_admissible_matrix L π π' α ∧ ∃ ζ, hypersurface_coefficient_family L π π' ζ ∧ g = α * ζ}
  one_mem' := ⟨1, one_mem _, is_admissible_matrix.tendsto_of_flat_valuation_transfer, 1, hypersurface_coefficient_family.tendsto_of_flat_valuation_transfer, (one_mul 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, a, ζ, z, rfl⟩ ⟨β, m', a', ξ, z', rfl⟩
    refine ⟨_, mul_mem m m', a.mul a', ζ * ξ, ⟨z.1.mul z'.1, ?_, fun g b => by
      rw [← mul_assoc, z.2.2 g b, mul_assoc, z'.2.2 g b, mul_assoc]⟩, by
      rw [mul_assoc, ← mul_assoc ζ, ← z.2.2 β a', mul_assoc, mul_assoc]⟩
    rw [show ζ * ξ - 1 = ζ * (ξ - 1) + (ζ - 1) by noncomm_ring]
    exact norm_add_le_of_ultrametric ((padic_value_prime_zpow z.exi_104.1 _).trans z'.2.1) z.2.1
theorem adjoint_mem_padic_lift_submodule (H : Submonoid (transform_compatible n ℚ_[l])) {c : complex_coordinate_condition n ℚ_[l]} (li : ad L ℚ_[l] c ∈ coordinate_linear_map_2 π π') (f : π' *ᵥ c = c) :
    automorphy_factor_submodule l (prime_ideal_matrix_lift L π π' H) (ad L ℚ_[l] c) := fun ε e => by
  have p2 := pow_pos (tendsto_inv_pow_at_top_zero (l := l)) 2
  filter_upwards [aeval_map_subring (l := l) ‖c‖ p2, aeval_map_subring (l := l) (‖c‖ ^ 2) (mul_pos e p2)] with k shifted_commutator_sandwich_eq_zero mul_106
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k analytic_at_of_local_condition
  obtain ⟨h, -, r, eval_append_rename_right, b⟩ := exp_ad_remainder_bound (L := L) (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) (Submodule.mem_span_singleton_self c))
    (by rw [norm_smul, norm_pow]; exact shifted_commutator_sandwich_eq_zero.le)
  have transfer_of_algebraic_independent_images : ∀ {p p' : transform_compatible n ℚ_[l]}, ad L ℚ_[l] c ∈ coordinate_linear_map_2 p p' → is_admissible_matrix L p p' _ := fun m => admissible_matrix_of_ad_mem h fun x a => by
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [ad_smul_of_comm_ring]; exact SMulMemClass.smul_mem d m
  refine ⟨ad L ℚ_[l] c + ((l : ℚ_[l]) ^ k)⁻¹ • r, ⟨1, one_mem _, is_admissible_matrix.tendsto_of_flat_valuation_transfer, _, ⟨transfer_of_algebraic_independent_images li, padic_norm_sub_one_le h, fun g a =>
    (transfer_of_algebraic_independent_images (p := g) (p' := 0) ⟨by rw [a.1 c, a.exists_base_coordinates_of_galois_stable_line f], mul_zero _⟩).2.1.symm⟩, ?_⟩, ?_⟩
  · rw [one_mul, eval_append_rename_right, smul_add, smul_inv_smul₀ t0, ad_smul_of_comm_ring, add_assoc]
  · rw [add_sub_cancel_left, norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 t0)]
    rw [norm_smul, mul_pow, pow_two ‖(l : ℚ_[l]) ^ k‖, mul_assoc] at b
    rw [← norm_pow] at mul_106
    exact lt_of_mul_lt_mul_right (b.trans_lt ((mul_lt_mul_of_pos_left mul_106 (norm_pos_iff.2 t0)).trans_eq (mul_assoc _ _ _).symm)) p2.le
end

theorem norm_prime_power_sub_one_le_1 {ζ : transform_compatible n ℚ_[l]} (h : ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (N : ℕ) : ‖ζ ^ l ^ N - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (N + 1) := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  induction N with
  | zero => simpa using h.trans (pow_le_of_le_one p0.le intertwine_and_conjugate_hom.le two_ne_zero)
  | succ N ih =>
    obtain ⟨c, d, e⟩ := exists_binomial_remainder (ih.trans (pow_le_one₀ p0.le intertwine_and_conjugate_hom.le)) l
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at e
    rw [e, add_assoc, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ_[l], pow_succ' _ (N + 1)]
    exact norm_add_le_of_ultrametric ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ih p0.le)) ((norm_mul_le _ _).trans (mul_le_mul
      (d.trans (ih.trans (pow_le_of_le_one p0.le intertwine_and_conjugate_hom.le N.succ_ne_zero))) ih (norm_nonneg _) p0.le))

omit [Fact l.Prime] in
theorem mem_congruence_image_iff {D : IsHypersurfacePresentation} {M : ℕ} {γ : matrix_transformation_group D.n} : γ ∈ D.norm_kronecker_eq_mul M ↔ γ ∈ D.norm_kronecker_eq_mul 1 ∧ local_parameter (ZMod M) γ.1 = 1 := by
  rw [(canonical_heights D M).1, (canonical_heights D 1).1, ← sub_eq_zero, ← map_one (local_parameter (ZMod M)), ← map_sub, ← Matrix.ext_iff]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ => one_dvd _⟩, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (h.2 i j)⟩,
    fun h => ⟨h.1.1, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (h.2 i j)⟩⟩

variable {D : IsHypersurfacePresentation} {π π' : transform_compatible D.n ℚ} (r : Bou_100 D.L π π')
include r
theorem padic_projector_of_level_span {M : ℕ} (M0 : 0 < M) (sp : ∀ x, π *ᵥ x = x → ad D.L ℚ x ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.norm_kronecker_eq_mul 3, is_admissible_matrix D.L π π' (exists_congruent_lift_of_small_coordinates ℚ γ) ∧ A = exists_congruent_lift_of_small_coordinates ℚ γ - 1}) :
    ∃ ε > 0, ∀ g, is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') g → ‖g - 1‖ ≤ ε → ∀ ε' > 0,
      ∃ g' ∈ prime_ideal_matrix_lift D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') (exists_generic_point_of_prime l (D.norm_kronecker_eq_mul M)), ‖g' - g‖ < ε' := by
  have h_exists_141 : ∀ S : Submodule ℚ_[l] (transform_compatible D.n ℚ_[l]), (∀ γ ∈ D.norm_kronecker_eq_mul 3, is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') (exists_congruent_lift_of_small_coordinates ℚ_[l] γ) → exists_congruent_lift_of_small_coordinates ℚ_[l] γ - 1 ∈ S) →
      ∀ x, ad D.L ℚ_[l] (intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ x) ∈ S := fun S hS x =>
    (Submodule.span_le (p := S.comap (matrix_to_derivation_polynomial D.L ℚ_[l] ∘ₗ (intermediate_field_of_polynomial_hypotheses ℚ_[l] π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad D.L ℚ_[l] (intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ _) ∈ S
      rw [cast_matrix_mul_vec, ← map_rat_ad]
      have m := sp _ (r.pp x)
      generalize ad D.L ℚ (π *ᵥ x) = A at m
      induction m using Submodule.span_induction with
      | mem A m =>
        obtain ⟨γ, m, a, rfl⟩ := m
        have e : intermediate_field_of_polynomial_hypotheses ℚ_[l] (exists_congruent_lift_of_small_coordinates ℚ γ) = exists_congruent_lift_of_small_coordinates ℚ_[l] γ := local_parameter_base_change γ.1
        rw [map_sub, map_one, e]
        exact hS γ m (e ▸ a.map ℚ_[l])
      | zero => rw [map_zero]; exact S.zero_mem
      | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
      | smul c A _ a => rw [complexify_matrix_rat_smul]; exact S.smul_mem _ a) ((mem_rat_span_iff_forall_linear (U := ⊤)).2 fun _ => trivial)
  replace r := r.map ℚ_[l]
  generalize intermediate_field_of_polynomial_hypotheses ℚ_[l] π = P at r h_exists_141 ⊢
  generalize intermediate_field_of_polynomial_hypotheses ℚ_[l] π' = P' at r h_exists_141 ⊢
  have u := killing_det_ne_zero (R := ℚ_[l]) D.mem
  have def_100 := normalized_inverse_of_generic_point (l := l) (D.norm_kronecker_eq_mul 3)
  have weighted_projectors_mul_inverse : ∀ g ∈ prime_ideal_matrix_lift D.L P P' (exists_generic_point_of_prime l (D.norm_kronecker_eq_mul M)), is_admissible_matrix D.L P P' g := by rintro _ ⟨α, -, a, ζ, z, rfl⟩; exact a.mul z.1
  have norm_sq_mul_pow_le_sum_of_squares : has_normalized_inverse_data (prime_ideal_matrix_lift D.L P P' (exists_generic_point_of_prime l (D.norm_kronecker_eq_mul M))) := by
    rintro _ ⟨α, m, a, ζ, z, rfl⟩
    obtain ⟨b, α', m', i, -⟩ := normalized_inverse_of_generic_point _ α m
    obtain ⟨b', ζ', z', i'⟩ := z.exi_104
    have e : α * ζ * (α' * ζ') = 1 := by rw [mul_assoc, z'.2.2 α' (a.exi_104 i), ← mul_assoc ζ, i', one_mul, i]
    exact ⟨(padic_value_prime_zpow b _).trans b', _, ⟨α', m', a.exi_104 i, ζ', z', rfl⟩, e, mul_eq_one_comm.1 e⟩
  obtain ⟨W, hW⟩ : ∃ W : polynomial_base D.n ℚ_[l], ∀ x, x ∈ W ↔ automorphy_factor_submodule l (prime_ideal_matrix_lift D.L P P' (exists_generic_point_of_prime l (D.norm_kronecker_eq_mul M))) (ad D.L ℚ_[l] x) :=
    ⟨(sum_eval_partial_derivatives l _).comap (matrix_to_derivation_polynomial D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ ThetaOrbitSeparation (W : Set (complex_coordinate_condition D.n ℚ_[l])) W := h_exists_141 _ fun γ m a x homogeneous_relation_matrix => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 fun ε he => ?_) homogeneous_relation_matrix
    rw [a.1.adjoint_matrix_eq (lift_mul_inv_and_inv_mul γ).1]
    filter_upwards [(hW x).1 homogeneous_relation_matrix ε he] with k ⟨b, ⟨_, ⟨δ, m', rfl⟩, a', ζ, z, e⟩, d⟩
    have definable_formula_forall_of_reindex := a.exi_104 (lift_mul_inv_and_inv_mul γ).1
    have m1 := generated_le_of_subset (one_dvd 3) m
    refine ⟨exists_congruent_lift_of_small_coordinates ℚ_[l] γ * b * exists_congruent_lift_of_small_coordinates ℚ_[l] γ⁻¹, ⟨_, ⟨γ * δ * γ⁻¹, mem_congruence_image_iff.2 ⟨mul_mem (mul_mem m1 (mem_congruence_image_iff.1 m').1) (inv_mem m1), by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, (mem_congruence_image_iff.1 m').2, mul_one, ← map_mul, γ.mul_inv, map_one]⟩, by
      rw [lift_mul_eq_lift_add, lift_mul_eq_lift_add]⟩, (a.mul a').mul definable_formula_forall_of_reindex, ζ, z, ?_⟩, ?_⟩
    · rw [mul_assoc _ _ ζ, z.2.2 _ definable_formula_forall_of_reindex, ← mul_assoc, mul_assoc _ _ ζ, ← e, mul_add, add_mul, mul_one, (lift_mul_inv_and_inv_mul γ).1, mul_smul_comm,
        smul_mul_assoc]
    · rw [← sub_mul, ← mul_sub]
      exact ((galois_valuation_estimate (def_100 _ ⟨_, inv_mem m, rfl⟩).1 _).trans (padic_value_prime_zpow (def_100 _ ⟨_, m, rfl⟩).1 _)).trans_lt d
  have bounded_weighted_family_estimate : ∀ y, ad D.L ℚ_[l] y ∈ coordinate_linear_map_2 P P' → y - P *ᵥ y ∈ W := fun y li => (hW _).2 (adjoint_mem_padic_lift_submodule _ (by
    rw [ad_sub_1]; exact sub_mem li (r.linear_independent_algebraic_base_change (r.pp y))) (r.fixes_ad_kernel _ (r.arithmeticAction_1 li.1)))
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o (W ⊓ LinearMap.range P.mulVecLin), P *ᵥ b = 0 := fun b combine_algebra_blocks => by
    have mul_106 : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ ThetaOrbitSeparation {P *ᵥ b} ⊥ := h_exists_141 _ fun γ m a x homogeneous_relation_matrix => by
      obtain rfl : x = P *ᵥ b := homogeneous_relation_matrix
      haveI : NeZero M := ⟨M0.ne'⟩
      obtain ⟨i, i0, m768693⟩ : ∃ i, 0 < i ∧ exists_congruent_lift_of_small_coordinates ℚ_[l] γ ^ i ∈ exists_generic_point_of_prime l (D.norm_kronecker_eq_mul M) := ⟨Nat.card (transform_compatible D.n (ZMod M))ˣ, Nat.card_pos, γ ^ _,
        mem_congruence_image_iff.2 ⟨pow_mem (generated_le_of_subset (one_dvd 3) m) _, congrArg Units.val ((map_pow (Units.map (local_parameter (ZMod M)).toMonoidHom) γ _).trans
          pow_card_eq_one')⟩, (map_pow (local_parameter ℚ_[l]) γ.1 _).symm⟩
      obtain ⟨j, eventually_eq_of_equal_invariants, analytic_comparison_of_trace⟩ := exists_uniform_valuation_bound_of_is_algebraic (normalized_inverse_of_generic_point _) m768693 (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) 2)
      have eval_tensor_polynomial := (a.pow i).pow j
      obtain ⟨w, tez_100, twm_100, analytic_tensor_entry, -⟩ := exists_padic_ad_approximation D.mem eval_tensor_polynomial.1 analytic_comparison_of_trace.le
      have li := tez_100 (coordinate_linear_map_2 P P').toSubmodule fun m => (admissible_matrix_iff.1 (eval_tensor_polynomial.pow m)).2
      have monodromy_sup : P *ᵥ w ∈ W := by
        simpa using sub_mem ((hW w).2 (twm_100 _ ⟨_, pow_mem m768693 j, eval_tensor_polynomial, 1, hypersurface_coefficient_family.tendsto_of_flat_valuation_transfer, (mul_one _).symm⟩)) (bounded_weighted_family_estimate w li)
      have e2 := analytic_tensor_entry (P *ᵥ b) (by
        rw [← r.act' li.1 (r.pp b), mulVec_mulVec b, r.sub, ← mulVec_mulVec]
        exact trace_orthogonality_criterion u fun x => by
          rw [← r.killing_pairing_ne_zero, ← neg_eq_zero, ← ad_skew_adjoint, ad_mul_vec_eq_neg_swap, neg_dotProduct, (def_101 _ b).1 combine_algebra_blocks _ ⟨id x _ monodromy_sup, r.exists_simple_lie_retract _ ⟨_, rfl⟩ _ ⟨_, rfl⟩⟩,
            neg_zero])
      choose A hA using (((canonical_heights D 3).1 γ).1 m).2
      have spe_100 : γ.1 - 1 = (3 : ℤ) • (of A : transform_compatible D.n ℤ) := Matrix.ext fun p q => hA p q
      have finite_prime_condition_of_max_valuation_diff := E.ContinuousPrimeFamilies.invariant_subspace_isometry (P *ᵥ b) (i * j) (mul_pos i0 eventually_eq_of_equal_invariants).ne' (of A) (by
        rw [← spe_100, add_sub_cancel, map_sub, map_pow, map_one, sub_mulVec, one_mulVec, pow_mul]; exact sub_eq_zero.2 e2)
      rw [← spe_100, map_sub, map_one] at finite_prime_condition_of_max_valuation_diff
      exact finite_prime_condition_of_max_valuation_diff
    rw [← r.pp, ← r.fixes_ad_kernel (P *ᵥ b) (ext_iff_mulVec.2 fun y => by
      rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap, show _ *ᵥ P *ᵥ b = 0 from mul_106 y _ rfl, neg_zero, zero_mulVec]), mulVec_mulVec, r.o, zero_mulVec]
  refine E.comm_ring_condition.exists_finite_valuation_neighborhood (l := l) norm_sq_mul_pow_le_sum_of_squares {g | is_admissible_matrix D.L P P' g} (fun g m x homogeneous_relation_matrix => (weighted_projectors_mul_inverse g m).mul homogeneous_relation_matrix) fun X t a h1 h2 h3 => ?_
  obtain ⟨y, rfl⟩ := E.ContinuousPrimeFamilies.aev_100 D.mem X t a (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) h2 h3
  have li := mem_of_tendsto_scaled_difference (coordinate_linear_map_2 P P').toSubmodule (fun i => ⟨(h1 i).1, (admissible_matrix_iff.1 (h1 i).2).2⟩) h3
  rw [← hW, ← sub_add_cancel y (P *ᵥ y)]
  refine add_mem (bounded_weighted_family_estimate y li) ((ist_100 (W ⊓ LinearMap.range P.mulVecLin)).le ((def_101 _ _).2 fun x homogeneous_relation_matrix => ?_)).1
  rw [← r.killing_pairing_ne_zero, z x homogeneous_relation_matrix, zero_dotProduct]

theorem adjoint_commutes_with_level_projector (mk : extended_lie_algebra D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : complex_coordinate_condition D.n ℚ} {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X)
    (mul_le_small_rpow : ad D.L ℚ t * π = π * ad D.L ℚ t) (mem_succ_of_bounded_iteration : ad D.L ℝ x * intermediate_field_of_polynomial_hypotheses ℝ π = intermediate_field_of_polynomial_hypotheses ℝ π * ad D.L ℝ x)
    (exists_nonarchimedean_product_approximation : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L fun i => (t i : ℝ))).PosDef)
    {s s' : transform_compatible D.n ℚ_[l]} (i : s * s' = 1) (a : is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') s)
    (h : ∀ z, intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ z' = z' → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ PeriodIsogenyData D l M, ∃ (j : ℕ) (w : transform_compatible D.n ℚ_[l]), 0 < j ∧ is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧
      intermediate_field_of_polynomial_hypotheses ℚ_[l] τ = s ^ j * w := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  obtain ⟨c₁, P, c1, component_mul_projection_apply⟩ := exists_integer_matrix_clear_denominators π
  obtain ⟨c₂, P', c2, h_loc_12186⟩ := exists_integer_matrix_clear_denominators π'
  have aeval_sum_eq_zero_iff : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have h_loc_22139 : ∀ (K : Type) [Field K] [CharZero K], local_parameter K (-(scaled_mul_mem_filtration D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(scaled_mul_mem_filtration D.L K * affine_map_intertwines D.L fun i => (t i : K)) := fun K _ _ => by
    have := map_matrix_ad (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, local_parameter_nsmul_1, local_parameter_nsmul_1, map_one, map_pow, map_scaled_matrix, this, aeval_sum_eq_zero_iff, ad_smul_of_comm_ring, affine_map_intertwines, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have valuation_specialization_of_integral_generator : ∀ (K : Type) [Field K] [CharZero K] z, (ad D.L K fun i => (t i : K)) *ᵥ z = 0 →
      (ad D.L K fun i => (t i : K)) *ᵥ intermediate_field_of_polynomial_hypotheses K π *ᵥ z = 0 := fun K _ _ z hz => by
    rw [mulVec_mulVec, ← map_rat_ad, ← map_mul, mul_le_small_rpow, map_mul, map_rat_ad, ← mulVec_mulVec, hz, mulVec_zero]
  have fx : ∀ (K : Type) [Field K] [CharZero K] g z, is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses K π) (intermediate_field_of_polynomial_hypotheses K π') g → ad D.L K z * intermediate_field_of_polynomial_hypotheses K π = intermediate_field_of_polynomial_hypotheses K π * ad D.L K z →
      g *ᵥ intermediate_field_of_polynomial_hypotheses K π *ᵥ z = intermediate_field_of_polynomial_hypotheses K π *ᵥ z → g *ᵥ z = z := fun K _ _ g z a c f => by
    have := a.exists_base_coordinates_of_galois_stable_line ((r.map K).fixes_ad_kernel _ ((r.map K).arithmeticAction_1 c))
    rwa [mulVec_sub, f, sub_left_inj] at this
  have partial_derivative_relations := r.map ℚ_[l]
  have st := fx _ s (fun i => (t i : ℚ_[l])) a (by rw [← map_rat_ad, ← map_mul, mul_le_small_rpow, map_mul]) (h _ (partial_derivative_relations.pp _) (valuation_specialization_of_integral_generator _ _ (ad_mul_vec_self_1 _))).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos tendsto_inv_pow_at_top_zero 2
  obtain ⟨E, E', G, G', k, j, eventually_eq_of_equal_invariants, h_loc_17204, h_mem_2255, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, upper_half_plane_twist, iterated_directional_deriv⟩ := analytic_growth_estimate_1 (l := l) mk
    (Q := -(scaled_mul_mem_filtration D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [h_loc_22139]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) i' (by
      have e1 := SurjectiveParabolicLieEndomorphism.affine_map_intertwines (y := fun i => (t i : ℚ_[l])) a.1 i
      rw [st] at e1
      rw [h_loc_22139, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.1.scaled_mul_mem_filtration i])
    (fun R _ e e' => Sum.elim (exists_limit_polynomial_system D.L T e e') (Sum.elim (fun p : _ × _ => (e' * local_parameter R P * e) p.1 p.2)
      fun p : _ × _ => (e' * local_parameter R P') p.1 p.2))
    (by
      rintro R _ S e e' m m' (p | p | p)
      exacts [limit_polynomial_mem_algebra m m' p, ((m'.mul (GeneratedFunctionAlgebra.int P)).mul m) _ _, (m'.mul (GeneratedFunctionAlgebra.int P')) _ _])
    (by
      rintro R R' _ _ f e e' (p | p | p)
      exacts [limit_system_map_matrix f p, by simp [mul_apply], by simp [mul_apply]])
    (fun k u u' => by
      have integrable_fderiv_smul := pow_mul_pow_eq_one k i'
      have b := (a.exi_104 i).pow k
      have e1 : u' * s' ^ k * local_parameter ℚ_[l] P * (s ^ k * u) = u' * local_parameter ℚ_[l] P * u := by
        rw [← local_parameter_base_change, component_mul_projection_apply, complexify_matrix_rat_smul, mul_assoc u' (s' ^ k), mul_smul_comm, b.2.1, ← smul_mul_assoc, ← mul_assoc u', mul_assoc _ (s' ^ k),
          ← mul_assoc (s' ^ k), integrable_fderiv_smul, one_mul]
      have e2 : u' * s' ^ k * local_parameter ℚ_[l] P' = u' * local_parameter ℚ_[l] P' := by
        rw [← local_parameter_base_change, h_loc_12186, complexify_matrix_rat_smul, mul_assoc u', mul_smul_comm, b.2.2]
      funext p
      rcases p with p | p | p
      exacts [congrFun (limit_system_invariant (parabolic_lie_automorphism_pow a.1 k) integrable_fderiv_smul (fixed_ideal_epsilon_pow (by rw [aeval_sum_eq_zero_iff, mulVec_smul, st]) k)) p, congrFun (congrFun e1 p.1) p.2,
        congrFun (congrFun e2 p.1) p.2]) (lt_min e p2)
  obtain ⟨h_loc_17664, h_le_4636⟩ := exists_parabolic_map_fixing_vector (L := D.L) (T := T) h_loc_17204 h_mem_2255 (funext fun p => congrFun upper_half_plane_twist (.inl p))
  have e1 : E' * local_parameter ℚ P * E = G' * local_parameter ℚ P * G := Matrix.ext fun p q => congrFun upper_half_plane_twist (.inr (.inl (p, q)))
  have e2 : E' * local_parameter ℚ P' = G' * local_parameter ℚ P' := Matrix.ext fun p q => congrFun upper_half_plane_twist (.inr (.inr (p, q)))
  have exists_uniform_adjoint_residual_bound : G * E' * (E * G') = 1 := by rw [mul_assoc, ← mul_assoc E', mul_eq_one_comm.1 h_loc_17204, one_mul, h_mem_2255]
  have eval_det_shift_mul_pow : is_admissible_matrix D.L π π' (G * E') := by
    refine ⟨h_loc_17664, smul_right_injective _ (Int.cast_ne_zero.2 c1 : (c₁ : ℚ) ≠ 0) ?_, smul_right_injective _ (Int.cast_ne_zero.2 c2 : (c₂ : ℚ) ≠ 0) ?_⟩
    · have := congrArg (fun X => G * (X * E')) e1
      simp only [mul_assoc, h_loc_17204, mul_one] at this
      simp only [← mul_smul_comm _ (G * E'), ← smul_mul_assoc _ π, ← component_mul_projection_apply]
      rw [mul_assoc, this, ← mul_assoc, h_mem_2255, one_mul]
    · simp only [← mul_smul_comm, ← h_loc_12186]
      rw [mul_assoc, e2, ← mul_assoc, h_mem_2255, one_mul]
  generalize G * E' = τ at *
  generalize E * G' = τ' at *
  obtain ⟨w, weighted_idempotent_presentation⟩ : ∃ w, w = s' ^ (k + j) * intermediate_field_of_polynomial_hypotheses ℚ_[l] τ * s ^ k := ⟨_, rfl⟩
  rw [← weighted_idempotent_presentation] at iterated_directional_deriv
  have h_loc_12575 : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have h_loc_20920 : τ *ᵥ t = t := by
    rw [aeval_sum_eq_zero_iff, mulVec_smul] at h_le_4636
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) h_le_4636
  have localize_at_element : is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') w := weighted_idempotent_presentation ▸ (((a.exi_104 i).pow _).mul (eval_det_shift_mul_pow.map _)).mul (a.pow _)
  have wt : (w *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    rw [weighted_idempotent_presentation, ← mulVec_mulVec, ← mulVec_mulVec, fixed_ideal_epsilon_pow st, cast_matrix_mul_vec, h_loc_20920, fixed_ideal_epsilon_pow h_loc_12575]
  obtain ⟨y, frame_residual, -, y2, h_le_4472⟩ := exists_padic_ad_approximation D.mem localize_at_element.1 (iterated_directional_deriv.trans_le (min_le_right _ _)).le
  have li := frame_residual (coordinate_linear_map_2 _ _).toSubmodule fun m => (admissible_matrix_iff.1 (localize_at_element.pow m)).2
  have mixed_anticommutator_eq_scaled_delta := h _ (partial_derivative_relations.pp y) (valuation_specialization_of_integral_generator _ _ ((ad_mul_vec_eq_neg_swap _ y).trans (neg_eq_zero.2 (frame_residual (ThetaOrbitSeparation {fun i => (t i : ℚ_[l])} ⊥) (fun m z prime_ideal_matrix_lift => by
    rw [Set.mem_singleton_iff.1 prime_ideal_matrix_lift, sub_mulVec, fixed_ideal_epsilon_pow wt, one_mulVec, sub_self]; rfl) _ rfl))))
  have cm : Commute s w := (h_le_4472 s a.1 (fx _ s y a li.1 mixed_anticommutator_eq_scaled_delta.1)).symm
  have h_loc_8968 : intermediate_field_of_polynomial_hypotheses ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = intermediate_field_of_polynomial_hypotheses ℚ_[l] τ := by
      rw [weighted_idempotent_presentation, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := exists_left_factor_of_ker_le (A := ad D.L ℚ t) (B := (τ - 1) * π) fun z hz => by
    have shifted_commutator_sandwich_eq_zero := valuation_specialization_of_integral_generator ℚ_[l] (fun i => (z i : ℚ_[l])) (by rw [← map_rat_ad, cast_matrix_mul_vec, hz]; exact funext fun _ => Rat.cast_zero)
    have mul_106 := cast_matrix_mul_vec (K := ℚ_[l]) τ (π *ᵥ z)
    rw [← cast_matrix_mul_vec, h_loc_8968, ← mulVec_mulVec, y2 _ ((partial_derivative_relations.act' li.1 (partial_derivative_relations.pp _)).symm.trans (mixed_anticommutator_eq_scaled_delta.2 _ (partial_derivative_relations.pp _) shifted_commutator_sandwich_eq_zero)),
      fixed_ideal_epsilon_pow (h _ (partial_derivative_relations.pp _) shifted_commutator_sandwich_eq_zero).1, cast_matrix_mul_vec] at mul_106
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => Rat.cast_injective (congrFun mul_106 i).symm
  have h_loc_20110 : intermediate_field_of_polynomial_hypotheses ℝ τ *ᵥ x = x := fx ℝ _ x (eval_det_shift_mul_pow.map ℝ) mem_succ_of_bounded_iteration (by
    have := congrArg (fun A => intermediate_field_of_polynomial_hypotheses ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, map_rat_ad, ← mulVec_mulVec, sub_mulVec, one_mulVec, exists_nonarchimedean_product_approximation, mulVec_zero] at this
    exact sub_eq_zero.1 this)
  obtain ⟨m, m0, hm⟩ := exists_positive_power_equiv_one M0 c exists_uniform_adjoint_residual_bound map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  have im := pow_mul_pow_eq_one m exists_uniform_adjoint_residual_bound
  have fx' : intermediate_field_of_polynomial_hypotheses ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact fixed_ideal_epsilon_pow h_loc_20110 m
  refine ⟨τ ^ m, ⟨⟨parabolic_lie_automorphism_pow h_loc_17664 m, fun z hz => ?_⟩, ideal_point_of_divisibility (Fact.out : l.Prime).pos im (generated_algebra_pow map_zeta_ratio_inv_action m) (generated_algebra_pow determinant_product_equations_of_fintype m), hm⟩, j * m, w ^ m,
    mul_pos eventually_eq_of_equal_invariants m0, localize_at_element.pow m, (norm_pow_sub_one_le_2 ((iterated_directional_deriv.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom.le)) m).trans_lt
      (iterated_directional_deriv.trans_le (min_le_left _ _)), by rw [map_pow, h_loc_8968, (cm.pow_left j).mul_pow, ← pow_mul]⟩
  exact R.mul_vec_mem_of_preserves_relations (parabolic_automorphism_map (Rat.castHom ℝ) (parabolic_lie_automorphism_pow h_loc_17664 m)) (g' := intermediate_field_of_polynomial_hypotheses ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
    (connectedComponentIn_subset _ _ hx) (fx'.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)

end finite_scale_index.integral_polynomial_hypothesis.A
