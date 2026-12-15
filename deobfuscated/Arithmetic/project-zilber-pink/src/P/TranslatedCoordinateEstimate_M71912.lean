import P.NormKroneckerEqMul_M70687
import P.ExistsBoundedCounterexampleCondition_M38479
import P.ExistsRightInverseMinorBound_M98117

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.ArithmeticPlaces
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration PolynomialIdeal_4
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open growth_subalgebra (G T)
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)

variable {n l m m' p c : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {g g' k P P' P'' : transform_compatible n A} {φ : A →+* A}
theorem dyadic_weighted_fiber_estimate (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem product_field_automorphism_mul_1 (a : ProductFieldAutomorphism H.L g) (b : ProductFieldAutomorphism H.L g') : ProductFieldAutomorphism H.L (g * g') := (siegel_arithmetic_action_mul (transform_top_iff_automorphism.2 a) (transform_top_iff_automorphism.2 b)).1
theorem product_field_automorphism_inv_1 (a : ProductFieldAutomorphism H.L g) : ProductFieldAutomorphism H.L g⁻¹ := (eval_fixed_of_mem (transform_top_iff_automorphism.2 a)).1
theorem tor (γ : growth_subalgebra.binary_lie_comparison_property.SeparatedWeightBounds H A) (a : ProductFieldAutomorphism H.L g) (h : ∀ i j, g i j ≠ 0 → H.wt i = H.wt j) : g ∈ T H ⊤ :=
  γ.tor a.2 (mul_nonsing_inv _ (dyadic_weighted_fiber_estimate a.1)) (fun i j e => by_contra fun z => e (sub_eq_zero.2 (h i j z))) fun _ => trivial
theorem weight_eq_of_diagonal_ne_zero {d : Fin n → A} (i j) (h : diagonal d i j ≠ 0) : H.wt i = H.wt j := by_contra fun e => h (diagonal_apply_ne _ fun z => e (z ▸ rfl))
theorem parabolic_lie_automorphism_of_map_injective {f : A →+* B} (i : Function.Injective f) (h : L.SurjectiveParabolicLieEndomorphism H.L (g.map f)) : L.SurjectiveParabolicLieEndomorphism H.L g := fun x => Matrix.map_injective i (by
  simpa only [Matrix.map_mul, ← map_matrix_ad, map_mul_vec_comp_eq_comp_mul_vec] using h (f ∘ x))
theorem conjugate_period_lattice_iff_local {I : Ideal A} : growth_subalgebra.coordinate_integrality_condition_1 I g g' ↔ g.map (Ideal.Quotient.mk I) = g'.map (Ideal.Quotient.mk I) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem map_mul_eq_one_1 (f : A →+* B) : (1 : transform_compatible n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem exists_general_linear_lift (f : A →+* B) [IsLocalHom f] (s : Function.Surjective f) (h2 : IsUnit (2 : A)) :
    G H Λ (⊤ : Subring B) ≤ (G H Λ (⊤ : Subring A)).map f.mapMatrix :=
  sup_le (growth_subalgebra.cubic_splitting_bound fun ν u _ _ => by
    obtain ⟨a, e⟩ := s u
    exact ⟨_, growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem ν (u := (isUnit_of_map_unit f a (e ▸ u.isUnit)).unit) trivial trivial),
      (growth_subalgebra.map_end_pow_apply f ν _).trans (congrArg _ (Units.ext e))⟩) (growth_subalgebra.root_submonoid_le fun i a b r _ => by
    obtain ⟨r, rfl⟩ := s r
    exact ⟨_, growth_subalgebra.root_element_mem_1 a b trivial, growth_subalgebra.map_matrix_generator f h2 i r⟩)
theorem torus_elements_commute_1 {S S' : Subring A} (a : g ∈ T H S) (b : g' ∈ T H S') : g * g' = g' * g := by
  obtain ⟨_, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem a
  obtain ⟨_, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem b
  exact commute_diagonal _ _
theorem ring_bifiltration_diagonal_1 (d : Fin n → A) : RingBifiltration H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem comparison_trans (h : com_120 φ P P' g) (k : com_120 φ P' P'' g') : com_120 φ P P'' (g' * g) := by
  rw [com_120, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem relation_inv (u : g * g' = 1) (h : com_120 φ P P' g) : com_120 φ P' P g' := by
  rw [com_120, ← mul_one (_ * P'), ← u, mul_assoc, ← mul_assoc P', h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 u,
    map_mul_eq_one_1, one_mul]
theorem exists_zero_weight_of_ne_zero (σ : growth_subalgebra.Std H) {i} (h : H.wt i ≠ 0) : ∃ j, H.wt j = 0 := by
  obtain ⟨a, -⟩ := Function.ne_iff.1 h
  obtain ⟨j, e⟩ := Finset.card_pos.1 (σ.rank.symm ▸ a.pos)
  exact ⟨j, (Finset.mem_filter.1 e).2⟩

section
variable {F : Type} [Field F] {O : ValuationSubring F} {s : transform_compatible n F}
theorem exists_torus_element_of_intertwining (κ : CoordinateComplexityBounds H c) (u : IsUnit (c.factorial : O)) (lb : ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → ∃ b ∈ O, b * (η i i - 1) = 1) →
      ∀ g ∈ G H ⊤ (⊤ : Subring F), ∀ k ∈ G H ⊤ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, (t * g) i j ∈ O ∧ (t * g)⁻¹ i j ∈ O)
    (hs : s ∈ G H ⊤ ⊤) {x : transform_compatible n O} (a : ProductFieldAutomorphism H.L x) {d : Fin n → O} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1))
    (e : (diagonal d).map O.subtype * s = s * x.map O.subtype) :
    ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H ⊤ (⊤ : Subring O), k.map O.subtype = t * s ∧ diagonal d * k = k * x := by
  obtain ⟨γ, δ⟩ := κ.exists_factorial_unit_threshold_of_std F (is_unit_factorial_map u O.subtype)
  have as := γ.product_automorphism_of_fixed_vectors hs
  have polynomial_bound_transform : (diagonal d).map O.subtype ∈ T H ⊤ := tor δ (by
    rw [← mul_nonsing_inv_cancel_right s (Matrix.map _ _) (dyadic_weighted_fiber_estimate as.1), e]; exact product_field_automorphism_mul_1 (product_field_automorphism_mul_1 as (product_field_automorphism_map a _)) (product_field_automorphism_inv_1 as)) (by
    rw [diagonal_map (map_zero _)]; exact weight_eq_of_diagonal_ne_zero)
  have h_loc_23127 := κ.loc O u x a F O.subtype (by
    rw [← nonsing_inv_mul_cancel_left s (Matrix.map _ _) (dyadic_weighted_fiber_estimate as.1), ← e]; exact mul_mem (inv_mem_and_mul_inv γ.toPairedRepresentationBounds hs) (mul_mem (growth_subalgebra.mem_group_of_mem_torus polynomial_bound_transform) hs))
  obtain ⟨t, ht, h⟩ := lb _ polynomial_bound_transform (fun i z => let ⟨b, w⟩ := (v i z).exists_left_inv
    ⟨b, b.2, by simpa using congrArg O.subtype w⟩) s hs _ (map_mem_of_maps_to_subring O.subtype (κ.exists_factorial_unit_threshold_of_std O u).1.two (fun a _ => a.2) h_loc_23127) e
  have polynomial_atlas_data := mul_mem (growth_subalgebra.mem_group_of_mem_torus ht) hs
  have is_term_eval_section := γ.product_automorphism_of_fixed_vectors polynomial_atlas_data
  have i := O.subtype_injective
  refine ⟨t, ht, of fun i j => ⟨_, (h i j).1⟩, κ.loc O u _ ⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse
    (B := of fun i j => ⟨_, (h i j).2⟩) (Matrix.map_injective i ?_)), parabolic_lie_automorphism_of_map_injective i is_term_eval_section.2⟩ F O.subtype polynomial_atlas_data, rfl, Matrix.map_injective i ?_⟩
  · exact Matrix.map_mul.trans ((mul_nonsing_inv _ (dyadic_weighted_fiber_estimate is_term_eval_section.1)).trans (map_mul_eq_one_1 _).symm)
  · refine Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)
    change _ * (t * s) = t * s * _
    rw [← mul_assoc, torus_elements_commute_1 polynomial_bound_transform ht, mul_assoc, e, mul_assoc]
end
theorem quotient_lift_of_regular_sequence [IsLocalRing A] [IsDomain B] (κ : CoordinateComplexityBounds H c) (u : IsUnit (c.factorial : A)) {I : Ideal A} (m : I.IsMaximal) {ι : A →+* B}
    (i : Function.Injective ι) {ρ : B →+* A ⧸ I} (r : ρ.comp ι = Ideal.Quotient.mk I)
    (reg : ∀ t₀ ∈ T H (⊤ : Subring A), (∀ i, H.wt i ≠ 0 → IsUnit (t₀ i i - 1)) → ∀ g ∈ G H ⊤ (⊤ : Subring A), growth_subalgebra.coordinate_integrality_condition_1 I g t₀ →
      ∃ k ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring A), growth_subalgebra.coordinate_integrality_condition_1 I k 1 ∧ k * g = t * k)
    (a : ProductFieldAutomorphism H.L g) {d : Fin n → A} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1)) (v' : ∀ i j, H.wt i ≠ H.wt j → IsUnit (d i - d j))
    {k : transform_compatible n B} (hk : k ∈ G H ⊤ ⊤) (e : (diagonal d).map ι * k = k * g.map ι) :
    diagonal d ∈ T H ⊤ ∧ ∃ ε ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring B), ε.map ι = t * k := by
  obtain ⟨γ, δ⟩ := κ.exists_factorial_unit_threshold_of_std A u
  obtain ⟨γ', δ'⟩ := κ.exists_factorial_unit_threshold_of_std B (is_unit_factorial_map u ι)
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalRing.eq_maximalIdeal m ▸ inferInstanceAs (IsLocalHom (IsLocalRing.residue A))
  have ack_lower_bounds := γ'.product_automorphism_of_fixed_vectors hk
  have h_loc_6929 := dyadic_weighted_fiber_estimate ack_lower_bounds.1
  have polynomial_bound_transform : diagonal d ∈ T H ⊤ := tor δ ⟨(isUnit_iff_isUnit_det _).2 (by
    have := congrArg det e
    rw [det_mul, det_mul, mul_comm, h_loc_6929.mul_right_inj] at this
    exact i ((ι.map_det _).trans (this.trans (ι.map_det _).symm)) ▸ dyadic_weighted_fiber_estimate a.1), parabolic_lie_automorphism_of_map_injective i (by
    rw [← mul_nonsing_inv_cancel_right k (Matrix.map _ _) h_loc_6929, e]; exact (product_field_automorphism_mul_1 (product_field_automorphism_mul_1 ack_lower_bounds (product_field_automorphism_map a _)) (product_field_automorphism_inv_1 ack_lower_bounds)).2)⟩ weight_eq_of_diagonal_ne_zero
  obtain ⟨y, hy, (w : y.map _ = _)⟩ := exists_general_linear_lift _ Ideal.Quotient.mk_surjective γ.two (map_mem_of_maps_to_subring ρ γ'.two (fun _ _ => trivial) hk)
  have ay := γ.product_automorphism_of_fixed_vectors hy
  have mm : ∀ z : transform_compatible n A, (z.map ι).map ρ = z.map (Ideal.Quotient.mk I) := fun z => r ▸ rfl
  have e1 : (y * g * y⁻¹).map (Ideal.Quotient.mk I) = (diagonal d).map (Ideal.Quotient.mk I) := by
    rw [Matrix.map_mul, Matrix.map_mul, w, ← mm g, ← Matrix.map_mul, ← e, Matrix.map_mul, mm, ← w, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ (dyadic_weighted_fiber_estimate ay.1), map_mul_eq_one_1, mul_one]
  obtain ⟨z, hz, t, ht, map_zeta_ratio_inv_action, e2⟩ := reg _ polynomial_bound_transform (fun i h => diagonal_apply_eq d i ▸ v i h) _ (by
    letI := Ideal.Quotient.field I
    refine κ.loc A u _ (product_field_automorphism_mul_1 (product_field_automorphism_mul_1 ay a) (product_field_automorphism_inv_1 ay)) _ (Ideal.Quotient.mk I) ?_
    rw [e1]; exact map_mem_of_maps_to_subring _ γ.two (fun _ _ => trivial) (growth_subalgebra.mem_group_of_mem_torus polynomial_bound_transform)) (conjugate_period_lattice_iff_local.2 e1)
  obtain ⟨t, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem ht
  have spe_100 : (z * y).map ι * k⁻¹ * (diagonal d).map ι = (diagonal t).map ι * ((z * y).map ι * k⁻¹) := by
    rw [← mul_assoc, ← Matrix.map_mul, ← mul_assoc, ← e2, mul_assoc z, nonsing_inv_mul_cancel_right _ _ (dyadic_weighted_fiber_estimate ay.1), ← mul_assoc,
      Matrix.map_mul (M := g), mul_assoc, mul_assoc, ← nonsing_inv_mul_cancel_left k (g.map ι) h_loc_6929, ← e, mul_assoc,
      mul_nonsing_inv_cancel_right _ _ h_loc_6929]
  have finite_prime_condition_of_max_valuation_diff : ((z * y).map ι * k⁻¹).map ρ = 1 := by
    rw [Matrix.map_mul, mm, Matrix.map_mul, conjugate_period_lattice_iff_local.1 map_zeta_ratio_inv_action, map_mul_eq_one_1, one_mul, w, ← Matrix.map_mul, mul_nonsing_inv _ h_loc_6929, map_mul_eq_one_1]
  refine ⟨polynomial_bound_transform, _, mul_mem hz hy, _, tor δ' (product_field_automorphism_mul_1 (product_field_automorphism_map (γ.product_automorphism_of_fixed_vectors (mul_mem hz hy)) ι) (product_field_automorphism_inv_1 ack_lower_bounds)) fun a b h => ?_,
    (nonsing_inv_mul_cancel_right _ _ h_loc_6929).symm⟩
  generalize (z * y).map ι * k⁻¹ = M at spe_100 finite_prime_condition_of_max_valuation_diff h
  have integral_polynomial_hypothesis_of_aux_conditions : ∀ a b, M a b ≠ 0 → d b = t a := fun a b h => i (mul_left_cancel₀ h (by
    simpa [diagonal_map (map_zero ι), mul_comm] using congrFun₂ spe_100 a b))
  by_contra f
  have := v' a b f
  rw [integral_polynomial_hypothesis_of_aux_conditions a b h, integral_polynomial_hypothesis_of_aux_conditions a a fun z => by simpa [z] using congrFun₂ finite_prime_condition_of_max_valuation_diff a a, sub_self] at this
  exact not_isUnit_zero this

section
variable {q : Fin m → Fin n} (i : Function.Injective q) (w : ∀ a, -1 ≤ H.wt a ⬝ᵥ μ) (r : ∀ a, a ∈ Set.range q ↔ H.wt a ⬝ᵥ μ = -1)
include i w r
theorem exists_phase_of_lattice_shift (f : RingBifiltration H μ g) (v : complex_coordinate_condition n A) (j) : ∑ a, g (q j) a * v a = ∑ a, g (q j) (q a) * v (q a) :=
  (Fintype.sum_of_injective q i _ _ (fun a h => by
    rw [f _ _ (((r _).1 ⟨j, rfl⟩).trans_lt ((w a).lt_of_ne' (mt (r a).2 h))), zero_mul]) fun _ => rfl).symm
theorem block_diagonal_mul_2 (f : RingBifiltration H μ g) : (g * g').submatrix q q = g.submatrix q q * g'.submatrix q q :=
  Matrix.ext fun a b => exists_phase_of_lattice_shift i w r f (fun c => g' c (q b)) a
theorem is_unit_det_submatrix_sub {d : Fin n → A} (f : RingBifiltration H μ k) (f' : RingBifiltration H μ g) (u : IsUnit (k * g)) (v : ∀ a, H.wt a ≠ 0 → IsUnit (d a - 1))
    (e : k * g' = diagonal d * (k * g)) : IsUnit (g'.submatrix q q - g.submatrix q q).det := by
  refine isUnit_of_mul_isUnit_right (x := (k.submatrix q q).det) ?_
  rw [← det_mul, mul_sub, ← block_diagonal_mul_2 i w r f, ← block_diagonal_mul_2 i w r f, e, block_diagonal_mul_2 i w r (ring_bifiltration_diagonal_1 d), ← sub_one_mul, det_mul,
    submatrix_diagonal _ _ i, ← diagonal_one, diagonal_sub, det_diagonal]
  refine (IsUnit.prod_univ_iff.2 fun a => v _ fun z => ?_).mul (isUnit_det_of_right_inverse (B := (k * g)⁻¹.submatrix q q) ?_)
  · simpa [z] using (r _).1 ⟨a, rfl⟩
  · rw [← block_diagonal_mul_2 i w r (exists_leibniz_correction f f'), mul_nonsing_inv _ (dyadic_weighted_fiber_estimate u), submatrix_one _ i]
end
theorem translated_coordinate_estimate (γ : BoundedLieFiltration.PairedRepresentationBounds H μ A) {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {d x y} (h : differential_transform_compatible H a b d x y g) (u : ProductFieldAutomorphism H.L g) (f : RingBifiltration H μ g) {i}
    (z : H.wt i ⬝ᵥ μ = -1) : (∑ j, d (y (b.t j)) • fun c => y (b.A j c)) i = (g *ᵥ ∑ j, d (x (a.t j)) • fun c => x (a.A j c)) i := by
  rw [differential_transform_compatible, u.2, ← eq_sub_iff_add_eq, ← sub_mul, ← L.ad_sub_1] at h
  by_contra e
  have : 0 ≤ H.wt i ⬝ᵥ μ := γ.sum_mul_map_sub_sum (complex_eigenspace_factorization.1 (ring_bifiltration_of_mul_right f (dyadic_weighted_fiber_estimate u.1).isRegular
    fun a b t => (congrFun₂ h a b).symm.trans ((congrArg d (f a b t)).trans (map_zero d)))) i (sub_ne_zero.2 e)
  omega

end finite_scale_index.period_coordinate_list.ArithmeticPlaces
