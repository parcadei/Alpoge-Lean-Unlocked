module
public import P.Positivity_M36938
public import P.EvalDualNumber_M79910
public import P.FramedConeData_M42305
public import P.ThetaCoordinateApply_M16806
public import P.DerivativePermutationIff_M23106

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open MvPolynomial TrivSqZeroExt Complex w_arith.AnalyticHypotheses

namespace intermediate_field_integrality_condition_3

variable {g M : ℕ}

def dual_number_eval_1 (p : complex_coordinate_domain g) (t : polynomial_grid g → ℂ) : polynomial_index_space_1 g →+* DualNumber ℂ where
  toFun F := inl (holomorphic_subalgebra.value_1 p F) + inr (holomorphic_subalgebra.value_1 p (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) t F))
  map_one' := by ext <;> simp
  map_mul' F G := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' F G := by ext <;> simp

theorem dual_number_eval_fst (p : complex_coordinate_domain g) (t : polynomial_grid g → ℂ) (F : polynomial_index_space_1 g) :
    (dual_number_eval_1 p t F).fst = holomorphic_subalgebra.value_1 p F := by
  simp [dual_number_eval_1]

theorem period_derivation_evaluation (p : complex_coordinate_domain g) (t : polynomial_grid g → ℂ) (F : polynomial_index_space_1 g) :
    (dual_number_eval_1 p t F).snd = holomorphic_subalgebra.value_1 p (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) t F) := by
  simp [dual_number_eval_1]

theorem theta_coordinate_derivative_formula (p : complex_coordinate_domain g) (c : Der_100 g M) (t : polynomial_grid g) :
    holomorphic_subalgebra.value_1 p (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M c)) =
      t.elim (theta_value_at_level M (matrix_of_coordinates p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * theta_partial_derivative {q.1.1, q.1.2} M (matrix_of_coordinates p.1) 0 c := by
  rw [theta_constant, Derivation.leibniz, single_distinguished_apply]
  cases t with
  | none =>
    rw [polynomial_index_none_eq_zero, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show theta_partial_derivative 0 M (matrix_of_coordinates p.1) 0 c = theta_value_at_level M (matrix_of_coordinates p.1) c
    rw [theta_value_at_level, theta_value_eq_zero_shift]
  | some q =>
    rw [polynomial_index_pair_insert, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * theta_partial_derivative (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrix_of_coordinates p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * theta_partial_derivative (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrix_of_coordinates p.1) 0 c
    ring

end intermediate_field_integrality_condition_3

open intermediate_field_integrality_condition_3 in
public theorem integral_polynomial_model : intermediate_field_integrality_condition_3 := by
  classical
  rintro g M T τ κ hτ hκ ⟨E₀, h_loc_16118⟩
  obtain ⟨p₀, h_arg_2361, h_arg_11087⟩ := exists_siegel_lift_with_value hτ κ
  have hθ : ∀ c, holomorphic_subalgebra.value_1 p₀ (theta_constant M c) = κ * theta_value_at_level M τ c := fun c => by
    rw [← h_arg_2361, ← h_arg_11087]
    exact theta_coordinate_apply M c p₀
  obtain ⟨h_arg_12716, ⟨α₀, hα₀⟩, ⟨f₀, hf₀⟩, h_loc_22649⟩ := T.dense_rational_place_criterion τ hτ
  obtain ⟨k, _, _, -, -, hdvd⟩ := T.exists_product_dvd_delta α₀
  have h_ne_zero_831 : aeval (T.cone.combined_theta_values T.index_equiv_3 T.value τ) (T.ch k) ≠ 0 := by
    intro h0
    apply hα₀
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    simp [h0]
  obtain ⟨n, -, hn⟩ := T.exists_integer_weights k
  have trace_bound_of_entry_bounds : ∀ σ, ((rank_reindex_matrix M σ).1 : polynomial_index_space_1 g) = ∏ s, theta_constant M (σ s) := fun σ => by
    simp [rank_reindex_matrix]
  obtain ⟨CoordinateComplexityBounds, h_arg_11810⟩ : ∃ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      P = ∑ σ, C (n σ) * ∏ s, X (Sum.inl (T.index_equiv_3.symm (σ s))) := ⟨_, rfl⟩
  have h_loc_6576 : T.ρ CoordinateComplexityBounds = T.ρ (T.ch k) := by
    rw [hn, h_arg_11810, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, trace_bound_of_entry_bounds, map_prod]
    congr 1
    · exact eq_intCast (T.ρ.comp C) (n σ)
    · exact Finset.prod_congr rfl fun s _ => by rw [T.map_X_inl, Equiv.apply_symm_apply]
  have h_mem_1724 : T.ch k - CoordinateComplexityBounds ∈ T.cone.I := by
    rw [← T.evaluation_identity_1, RingHom.mem_ker, map_sub, h_loc_6576, sub_self]
  have h_loc_6280 : ∀ y : T.cone.θ ⊕ T.cone.η → ℂ, (∀ G ∈ T.cone.I, aeval y G = 0) →
      aeval y (T.ch k) = ∑ σ, (n σ : ℂ) * ∏ s, y (Sum.inl (T.index_equiv_3.symm (σ s))) := by
    intro y hy
    have h := hy _ h_mem_1724
    rw [map_sub, sub_eq_zero] at h
    rw [h, h_arg_11810]
    simp
  have hS : (∑ σ, (n σ : ℂ) * ∏ s, theta_value_at_level M τ (σ s)) ≠ 0 := by
    rw [h_loc_6280 _ h_arg_12716] at h_ne_zero_831
    simpa [Cone.combined_theta_values, Cone.period_coordinate_family] using h_ne_zero_831
  obtain ⟨h, h_arg_10915⟩ : ∃ h : polynomial_index_space_1 g, h = ∑ σ, (n σ : polynomial_index_space_1 g) * ∏ s, theta_constant M (σ s) := ⟨_, rfl⟩
  have hh : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) h = T.ρ (T.ch k) := by
    rw [hn, h_arg_10915, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, trace_bound_of_entry_bounds]
  have h_loc_18591 : holomorphic_subalgebra.value_1 p₀ h =
      κ ^ Fintype.card (Der_100 g 2) * ∑ σ, (n σ : ℂ) * ∏ s, theta_value_at_level M τ (σ s) := by
    rw [h_arg_10915, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, map_prod]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have h_ne_zero_490 : holomorphic_subalgebra.value_1 p₀ h ≠ 0 := by
    rw [h_loc_18591]
    exact mul_ne_zero (pow_ne_zero _ hκ) hS
  have hρ : ∀ G, ∃ (m : ℕ) (F : polynomial_index_space_1 g), T.ρ G * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) h ^ m =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F := by
    intro G
    obtain ⟨m, F, -, hF⟩ := T.exists_mul_pow_mem_of_mem_minimal_prime G k
    exact ⟨m, F, by rw [hh]; exact hF⟩
  obtain ⟨Φ₀, h_mem_2415⟩ := clear_fraction_ring_denominators T.ρ h hρ (holomorphic_subalgebra.value_1 p₀).toRingHom
    (isUnit_iff_ne_zero.2 h_ne_zero_490)
  have h_loc_11178 : ∀ G F, T.ρ G = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F → Φ₀ G = holomorphic_subalgebra.value_1 p₀ F := by
    intro G F hG
    simpa using h_mem_2415 G 0 F (by simpa using hG)
  let x : T.cone.θ ⊕ T.cone.η → ℂ := fun l => Φ₀ (X l)
  have h_loc_23044 : ∀ l, x l = Φ₀ (X l) := fun _ => rfl
  have hx : ∀ G, aeval x G = Φ₀ G := by
    intro G
    have h1 : (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom = Φ₀ :=
      MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun
        (RingHom.ext_int (((aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom).comp C)
          (Φ₀.comp C)) z) (fun l => by simp [h_loc_23044])
    exact RingHom.congr_fun h1 G
  have h_lt_505 : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.evaluation_identity_1]
    exact hG
  have hxI : ∀ G ∈ T.cone.I, aeval x G = 0 := by
    intro G hG
    rw [hx, h_loc_11178 G 0 (by rw [h_lt_505 G hG, map_zero]), map_zero]
  have h_loc_6906 : ∀ a, x (Sum.inl a) = κ * theta_value_at_level M τ (T.index_equiv_3 a) := fun a => by
    rw [h_loc_23044, h_loc_11178 _ _ (T.map_X_inl a), hθ]
  have h_loc_13230 : aeval x T.root = residue_character_component M := by
    rw [hx, h_loc_11178 _ (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M))
      (by rw [T.map_root_1, IsScalarTower.algebraMap_apply ℂ (polynomial_index_space_1 g) (relative_polynomial g)]), AlgHom.commutes]
    rfl
  have hxW : ∀ f, aeval x (T.cone.W f) = T.c * κ ^ matrix_size_bound_3 g * derivation_divergence M τ (T.frame_equiv f) := by
    intro f
    rw [hx, h_loc_11178 _ ((T.c : polynomial_index_space_1 g) * frame_index M (T.frame_equiv f)) (by rw [T.map_cone_weight, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show holomorphic_subalgebra.value_1 p₀ (frame_index M (T.frame_equiv f)) =
        p₀.1 none ^ matrix_size_bound_3 g * derivation_divergence M (matrix_of_coordinates p₀.1) (T.frame_equiv f) from
      frame_index_apply M (T.frame_equiv f) p₀, h_arg_2361, h_arg_11087]
    ring
  have hxD : ∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * theta_matrix_value M τ E := by
    intro E
    rw [hx, h_loc_11178 _ ((T.c : polynomial_index_space_1 g) * rank_index_polynomial M E) (by rw [T.map_matrix_element, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show holomorphic_subalgebra.value_1 p₀ (rank_index_polynomial M E) =
        p₀.1 none ^ (g + 2) * theta_matrix_value M (matrix_of_coordinates p₀.1) E from theta_matrix_polynomial_eval M E p₀,
      h_arg_2361, h_arg_11087]
    ring
  have hJ₀ : derivation_divergence M τ (T.frame_equiv f₀) ≠ 0 := by
    intro h0
    apply hf₀
    rw [h_loc_22649 f₀, h0, mul_zero]
  have hc : (T.c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 T.constant_coeff_pos_of_quadratic.ne'
  have h_loc_19809 : aeval x (T.cone.W f₀) ≠ 0 := by
    rw [hxW]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) hJ₀
  have h_loc_8654 : aeval x (T.D E₀) ≠ 0 := by
    rw [hxD]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) h_loc_16118
  have hxk : aeval x (T.ch k) ≠ 0 := by
    rw [hx, h_loc_11178 _ h hh.symm]
    exact h_ne_zero_490
  have hN : aeval x (C (T.N₀ : ℤ) * T.ch k) ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ hxk
    simpa using T.initial_index_pos.ne'
  have hΔ : ∃ α, aeval x (T.cone.Δ α) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hle : T.cone.I ⊔ Ideal.span (Set.range T.cone.Δ) ≤
        RingHom.ker (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom := by
      refine sup_le (fun G hG => RingHom.mem_ker.2 (hxI G hG)) (Ideal.span_le.2 ?_)
      rintro _ ⟨α, rfl⟩
      exact RingHom.mem_ker.2 (hno α)
    obtain ⟨m, hm⟩ := T.mem_radical_span_of_basic_open_cover k f₀ E₀
    have h0 := RingHom.mem_ker.1 (hle hm)
    rw [map_pow] at h0
    have h1 : aeval x (C (T.N₀ : ℤ) * T.ch k * T.D E₀ * T.cone.W f₀) = 0 := IsNilpotent.eq_zero ⟨m, h0⟩
    exact (mul_ne_zero (mul_ne_zero hN h_loc_8654) h_loc_19809) (by simpa only [map_mul] using h1)
  have h_loc_16134 : ∀ t : polynomial_grid g, ∃ V : T.cone.θ ⊕ T.cone.η → ℂ, ConePolynomialSystem.HomogeneousOppositeMap T.cone x V ∧
      ∀ a, V (Sum.inl a) = holomorphic_subalgebra.value_1 p₀
        (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M (T.index_equiv_3 a))) := by
    intro t
    have hu : IsUnit (dual_number_eval_1 p₀ (Pi.single t 1) h) := by
      rw [isUnit_iff_isUnit_fst, dual_number_eval_fst]
      exact isUnit_iff_ne_zero.2 h_ne_zero_490
    obtain ⟨Φ, hΦ⟩ := clear_fraction_ring_denominators T.ρ h hρ (dual_number_eval_1 p₀ (Pi.single t 1)) hu
    have hfst : ∀ G, (Φ G).fst = Φ₀ G := by
      intro G
      obtain ⟨m, F, hF⟩ := hρ G
      have h1 := congrArg TrivSqZeroExt.fst (hΦ G m F hF)
      have h2 := h_mem_2415 G m F hF
      rw [fst_mul, fst_pow, dual_number_eval_fst, dual_number_eval_fst] at h1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      exact mul_right_cancel₀ (pow_ne_zero m h_ne_zero_490) (h1.trans h2.symm)
    let V : T.cone.θ ⊕ T.cone.η → ℂ := fun l => (Φ (X l)).snd
    have h_loc_2179 : ∀ G, Φ G = inl (aeval x G) + inr (∑ l, V l * aeval x (pderiv l G)) := by
      intro G
      rw [← eval_dual_number]
      have h1 : (aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom = Φ := by
        refine MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun (RingHom.ext_int
          (((aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom).comp C) (Φ.comp C)) z)
          (fun l => ?_)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        ext
        · simp [h_loc_23044, hfst]
        · simp [V]
      exact (RingHom.congr_fun h1 G).symm
    refine ⟨V, ?_, fun a => ?_⟩
    · intro G hG
      have h1 := hΦ G 0 0 (by rw [h_lt_505 G hG, zero_mul, map_zero])
      rw [pow_zero, mul_one, map_zero, h_loc_2179] at h1
      simpa using congrArg TrivSqZeroExt.snd h1
    · have h1 := hΦ (X (Sum.inl a)) 0 _ (by rw [pow_zero, mul_one]; exact T.map_X_inl a)
      rw [pow_zero, mul_one] at h1
      rw [show V (Sum.inl a) = (Φ (X (Sum.inl a))).snd from rfl, h1, period_derivation_evaluation]
  choose V h_ne_131 h_arg_9208 using h_loc_16134
  let φ : Option (upper_triangular_indices g) → T.cone.θ ⊕ T.cone.η := fun s => Sum.inl (T.index_equiv_3.symm (T.frame_equiv f₀ s))
  let A : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ := Matrix.of fun s t => V t (φ s)
  have hA : A.det ≠ 0 := by
    have h1 : A.det = holomorphic_subalgebra.value_1 p₀ (holomorphic_subalgebra.complement_jacobian fun s => theta_constant M (T.frame_equiv f₀ s)) := by
      rw [holomorphic_subalgebra.complement_jacobian, AlgHom.map_det]
      congr 1
      ext s t
      simp [A, φ, h_arg_9208]
    have h2 := frame_index_apply M (T.frame_equiv f₀) p₀
    change holomorphic_subalgebra.value_1 p₀ (frame_index M (T.frame_equiv f₀)) = _ at h2
    rw [h_arg_2361, h_arg_11087, frame_index, combine_polynomial_indices, map_smul, map_mul] at h2
    rw [h1]
    intro h0
    rw [h0, mul_zero, smul_zero] at h2
    exact mul_ne_zero (pow_ne_zero _ hκ) hJ₀ h2.symm
  have h_loc_17559 : T.cone.W f₀ ∉ T.cone.I := fun hmem => h_loc_19809 (hxI _ hmem)
  let DifferentialGeneratingSystem := T.univariate_coordinate_grading T.N₀ dvd_rfl k f₀ h_loc_17559
  refine ⟨x, hxI, h_loc_6906, h_loc_13230, hxW, hxD, hΔ, fun v wed_100 => ?_⟩
  let y : Option (upper_triangular_indices g) → ℂ := fun s => v (φ s)
  let cf : Option (upper_triangular_indices g) → ℂ := Matrix.mulVec A⁻¹ y
  let w : T.cone.θ ⊕ T.cone.η → ℂ := fun l => v l - ∑ t, cf t * V t l
  have hw : ConePolynomialSystem.HomogeneousOppositeMap T.cone x w := by
    intro G hG
    have h1 : ∑ l, w l * aeval x (pderiv l G) =
        ∑ l, v l * aeval x (pderiv l G) - ∑ t, cf t * ∑ l, V t l * aeval x (pderiv l G) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, wed_100 G hG]
    simp [h_ne_131 _ G hG]
  have h_loc_13737 : Matrix.mulVec A cf = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  have h_loc_16884 : ∀ s, w (φ s) = 0 := by
    intro s
    have h2 := congrFun h_loc_13737 s
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at h2
    show v (φ s) - _ = 0
    rw [sub_eq_zero, show v (φ s) = y s from rfl, ← h2]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hw0 := specialization_of_nonvanishing x w hxI hw (C (T.N₀ : ℤ) * T.ch k) (T.cone.W f₀) hN h_loc_19809 φ DifferentialGeneratingSystem h_loc_16884
  have hv' : ∀ l, v l = ∑ t, cf t * V t l := fun l => sub_eq_zero.1 (congrFun hw0 l)
  refine ⟨cf none / κ, ∑ q, (cf (some q) * κ * (2 * Real.pi * I) / 2) • upper_triangular_basis_matrix q,
    sum_upper_basis_symmetric _, fun a => ?_⟩
  have hsum := upper_basis_contraction (fun q => cf (some q) * κ * (2 * Real.pi * I))
    (fun j k => theta_partial_derivative {j, k} M τ 0 (T.index_equiv_3 a)) (fun j k => by rw [Multiset.pair_comm])
  rw [hsum, hv', Fintype.sum_option, h_loc_6906]
  simp only [h_arg_9208, theta_coordinate_derivative_formula, Option.elim_none, Option.elim_some, h_arg_2361, h_arg_11087]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun _ _ => by ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion
