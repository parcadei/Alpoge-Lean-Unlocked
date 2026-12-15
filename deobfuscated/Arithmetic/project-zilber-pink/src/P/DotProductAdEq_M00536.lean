import P.MemOfCoordinateExtension_M54671
import P.ExistsBaseCoordinatesOfGaloisStableLin_M54618
import P.CoordinateMapMulVec_M02392
import P.BlockMatrixCommutatorEq_M23711

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra finite_scale_index.L
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials Gal_100)
open finite_scale_index.IntegralValuations

section
variable {P Q : ∀ p, PadicComplexValuation p → Prop} {a : ℂ}
theorem eventually_ring_hom_mono_1 (h : EventuallyRingHom P) (k : ∀ p v, p.Prime → P p v → Q p v) : EventuallyRingHom Q :=
  h.imp fun _ a => ⟨a.1, fun p c d V l l' => k p _ c (a.2 p c d V l l')⟩
theorem valuation_condition_and (h : EventuallyRingHom P) (k : EventuallyRingHom Q) : EventuallyRingHom fun p v => P p v ∧ Q p v :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l l' => ⟨b p i (mt (·.mul_right N) j) V l l', d p i (mt (·.mul_left M) j) V l l'⟩⟩
theorem subgroup_coefficients_large_primes (N : ℕ) : EventuallyRingHom fun p _ => N < p := ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem eventually_ring_hom_forall {ι : Type} [Finite ι] {P : ι → ∀ p, PadicComplexValuation p → Prop} (h : ∀ i, EventuallyRingHom (P i)) : EventuallyRingHom fun p v => ∀ i, P i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l'⟩
theorem mem_of_rational_bound (h : a ∈ Alg_100) : EventuallyRingHom fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := diagonal_exponent_le_add_one (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, valuation_int_eq_one_of_prime_not_dvd a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact mem_of_valuation_le_one_1 this
theorem eventually_ring_hom_of_subalgebra {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : LabelledRowArray Alg_100.toSubalgebra.toSubring A) : EventuallyRingHom fun _ v => LabelledRowArray v.V.toSubring A :=
  eventually_ring_hom_forall fun i => eventually_ring_hom_forall fun j => mem_of_rational_bound (h i j)
theorem labelled_row_array_mul {n : ℕ} {S : Set (transform_compatible n ℚ)} {X} (h : X ∈ Submodule.span ℚ S) : EventuallyRingHom fun _ v => ∀ A B : transform_compatible n ℂ,
    (∀ s ∈ S, LabelledRowArray v.V.toSubring (A * intermediate_field_of_polynomial_hypotheses s * B)) → LabelledRowArray v.V.toSubring (A * intermediate_field_of_polynomial_hypotheses X * B) := by
  induction h using Submodule.span_induction with
  | mem x m => exact eventually_ring_hom_mono_1 (subgroup_coefficients_large_primes 0) fun _ _ _ _ _ _ k => k x m
  | zero => exact eventually_ring_hom_mono_1 (subgroup_coefficients_large_primes 0) fun _ _ _ _ _ _ _ _ _ => by simp
  | add x y _ _ a b =>
    refine eventually_ring_hom_mono_1 (valuation_condition_and a b) fun _ _ _ c A B k => ?_
    rw [show intermediate_field_of_polynomial_hypotheses (x + y) = intermediate_field_of_polynomial_hypotheses x + intermediate_field_of_polynomial_hypotheses y from map_add (Rat.castHom ℂ).mapMatrix x y, mul_add, add_mul]
    exact (c.1 A B k).add (c.2 A B k)
  | smul t x _ a =>
    refine eventually_ring_hom_mono_1 (valuation_condition_and a (mem_of_rational_bound (SubfieldClass.ratCast_mem Alg_100 t))) fun _ _ _ c A B k => ?_
    rw [show intermediate_field_of_polynomial_hypotheses (t • x) = (t : ℂ) • intermediate_field_of_polynomial_hypotheses x from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, smul_mul_assoc]
    exact (c.1 A B k).smul c.2
end

theorem diagonalization_cardinality_estimate {n p : ℕ} [Fact p.Prime] {F : Type} [Field F] [DecidableEq F] (ι : ZMod p →+* F) {ω K : transform_compatible n (ZMod p)} {E E' : transform_compatible n F}
    {a : Fin n → F} (s : F) (i : E' * E = 1) (e : ω.map ι = E * diagonal a * E') (c : Fintype.card {j // a j = s} ≤ 3)
    (auxiliary_polynomial_substitution_1 : ωᵀ * K = K * ω) (k : K.det ≠ 0) : ∃ W : Submodule (ZMod p) (complex_coordinate_condition n (ZMod p)), Module.finrank (ZMod p) W ≤ 3 ∧
      (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ K *ᵥ y = 0) → x = 0) ∧ ∀ x, ι ∘ (ω *ᵥ x) = s • ι ∘ x → x ∈ W := by
  by_cases h : s ∈ ι.fieldRange
  swap
  · refine ⟨⊥, by simp, fun x m _ => m, fun x q => funext fun j => by_contra fun n => h ⟨(ω *ᵥ x) j / x j, ?_⟩⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero ι).2 n)]
    exact congrFun q j
  obtain ⟨t, rfl⟩ := h
  have i' := mul_eq_one_comm.1 i
  have m : ∀ d d' : Fin n → F, E * diagonal d * E' * (E * diagonal d' * E') = E * diagonal (fun j => d j * d' j) * E' := fun d d' => by
    rw [← diagonal_mul_diagonal]; simp only [mul_assoc]; rw [← mul_assoc E', i, one_mul]
  have o : (ω - t • 1).map ι = E * diagonal (fun j => a j - ι t) * E' := by
    rw [← diagonal_sub, mul_sub, sub_mul, ← e, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, i']
    ext x y; simp [one_apply, apply_ite ι]
  have pr : ∀ {l : Type} (X : Matrix (Fin n) l (ZMod p)), (ω - t • 1) * X = 0 →
      E * diagonal (fun j => if a j = ι t then 1 else 0) * E' * X.map ι = X.map ι := fun X z => by
    have := congrArg (fun Y : Matrix _ _ _ => (E * diagonal (fun j => (a j - ι t)⁻¹) * E' : Matrix _ _ _) * (Y.map ι : Matrix _ _ F)) z
    simp only [Matrix.map_mul, o, ← Matrix.mul_assoc _ _ (X.map ι), m, Matrix.map_zero _ (map_zero ι), Matrix.mul_zero] at this
    rw [← add_zero (_ * X.map ι), ← this, ← Matrix.add_mul, ← add_mul, ← mul_add, diagonal_add, show diagonal _ = 1 from congrArg _
      (funext fun j => by by_cases q : a j = ι t <;> simp [q, sub_eq_zero]), mul_one, i', Matrix.one_mul]
  refine ⟨LinearMap.ker (ω - t • 1).mulVecLin, ?_, fun x hx q => ?_, fun x q => ?_⟩
  · set W := LinearMap.ker (ω - t • 1).mulVecLin
    let b := Module.finBasis (ZMod p) W
    obtain ⟨g, r⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    have u := congrArg (fun f => (LinearMap.toMatrix b b f).map ι) r
    simp only [LinearMap.toMatrix_comp b (Pi.basisFun _ _) b, LinearMap.toMatrix_id, Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)] at u
    rw [← pr (LinearMap.toMatrix b _ W.subtype) (Matrix.ext fun x y => by
      simpa [mul_apply, LinearMap.toMatrix_apply, mulVec, dotProduct] using congrFun (show (ω - t • 1) *ᵥ _ = 0 from (b y).2) x)] at u
    have := congrArg rank u
    rw [rank_one, Fintype.card_fin] at this
    refine this ▸ (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)))
    simpa [rank_diagonal] using c
  · have d : LinearMap.ker (ω - t • 1).mulVecLin ⊔ LinearMap.range (ω - t • 1).mulVecLin = ⊤ :=
      Submodule.eq_top_of_disjoint _ _ ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker _)).ge (Submodule.disjoint_def.2 (by
        rintro _ z ⟨y, rfl⟩
        have := pr ((ω - t • 1) * replicateCol Unit y) (by
          rw [← replicateCol_mulVec, ← replicateCol_mulVec]; exact (congrArg _ z).trans replicateCol_zero)
        rw [Matrix.map_mul, ← Matrix.mul_assoc, congrArg (_ * ·) o, m, show diagonal _ = 0 from (congrArg _ (funext fun j => by
          by_cases q : a j = ι t <;> simp [q])).trans diagonal_zero, mul_zero, zero_mul, Matrix.zero_mul, ← Matrix.map_mul] at this
        exact funext fun j => ι.injective ((congrFun₂ this j ()).symm.trans (map_zero ι).symm)))
    refine eq_zero_of_vecMul_eq_zero k (dotProduct_eq_zero _ fun y => ?_)
    obtain ⟨w, hw, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (d.ge (Submodule.mem_top (x := y)))
    rw [← dotProduct_mulVec, mulVec_add, dotProduct_add, q w hw, zero_add, mulVecLin_apply, mulVec_mulVec,
      show K * (ω - t • 1) = (ω - t • 1)ᵀ * K by simp [mul_sub, sub_mul, auxiliary_polynomial_substitution_1], ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      show (ω - t • 1) *ᵥ x = 0 from hx, zero_dotProduct]
  · exact funext fun j => ι.injective (by simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using congrFun q j)

variable {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {ρ : ArithmeticProjectorData D 𝔱} {p M d : ℕ} {v : PadicComplexValuation p} {σ : Fin ρ.r} {β β' δ : transform_compatible D.n ℚ} {γ : matrix_transformation_group D.n}
theorem transpose_commutes_with_form_of_ad {R : Type} [CommRing R] {z : transform_compatible D.n R} (h : ∀ t, z * ad D.L R t = ad D.L R t * z) : zᵀ * scaled_mul_mem_filtration D.L R = scaled_mul_mem_filtration D.L R * z := by
  have e : ∀ t, ad D.L R (z *ᵥ t) = z * ad D.L R t := fun t => ext_iff_mulVec.2 fun w => by
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap t, mulVec_neg]
  exact exists_endomorphism_of_transcendence_basis fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, e, e, h a, mul_assoc]
theorem transpose_action_intertwines (ρ : ArithmeticProjectorData D 𝔱) (R : Type) [CommRing R] : (ρ.ω.map Int.cast)ᵀ * scaled_mul_mem_filtration D.L R = scaled_mul_mem_filtration D.L R * ρ.ω.map Int.cast := by
  have := congrArg (Int.castRingHom R).mapMatrix (transpose_commutes_with_form_of_ad ρ.exists_common_valuation_denominator.2.1)
  rw [map_mul, map_mul] at this
  exact this
open fib_100.ResidueMatrixSubmodule in
theorem commute_of_commute_ad (map_ring_bifiltration_exp_mul_exp : fib_100.binary_cubic_value_1) (d : 3 ∣ M) (h : γ ∈ D.norm_kronecker_eq_mul M) {z : transform_compatible D.n ℤ} (c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) : γ.1 * z = z * γ.1 := by
  obtain ⟨a, b⟩ := ((canonical_heights D M).1 γ).1 h
  have k : ∀ z, FiniteReductionBounds (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := conjugate_period_lattice_criterion map_ring_bifiltration_exp_mul_exp (fiber_matrix_pos_def D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => fib_100.conjugate_period_lattice_refl) (fun _ _ => γ.mul_inv ▸ fib_100.conjugate_period_lattice_refl) (fib_100.conjugate_period_lattice_of_dvd_1 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨transpose_mul_eq_mul (projector_commutes_ad c) _, _, fun x => ?_, k z⟩) z c _ (k z)
  · conv_rhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.SurjectiveParabolicLieEndomorphism.exi_104 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
theorem inverse_factor_mul_eq_one (γ : matrix_transformation_group D.n) : (pairing_condition_of_abs_det_le γ.1)⁻¹ = pairing_condition_of_abs_det_le γ⁻¹.1 := inv_eq_right_inv (lift_mul_inv_and_inv_mul γ).1
theorem exists_intertwining_congruence_element (h : γ ∈ D.norm_kronecker_eq_mul M) : WeightedPullbackData D D 1 (pairing_condition_of_abs_det_le γ.1) := by
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul M, D.Hom D (pairing_condition_of_abs_det_le γ.1) := fun γ h => ((canonical_heights D M).2 γ (((canonical_heights D M).1 γ).1 h).1).2.2
  rw [weighted_pullback_self_iff, inverse_factor_mul_eq_one, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (lift_mul_inv_and_inv_mul γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem integral_matrix_cast_eq {n : ℕ} (A : transform_compatible n ℤ) : intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le A) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem labelled_rows_of_integral_transform {n : ℕ} {S : Subring ℂ} (A : transform_compatible n ℤ) : LabelledRowArray S (intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le A)) := integral_matrix_cast_eq A ▸ fun _ _ => intCast_mem S _
theorem mem_pullback_iff_1 : β ∈ ρ.H v.V p M σ ↔ WeightedPullbackData D D p β ∧ Eqv p M β 1 ∧ Commute β (pairing_condition_of_abs_det_le ρ.ω) ∧
    LabelledRowArray v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * intermediate_field_of_polynomial_hypotheses β) ∧ ¬ LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses β) := by
  simp only [LabelledRowArray, not_forall]; rfl
theorem field_element_factorization (h : Commute β (pairing_condition_of_abs_det_le ρ.ω)) : (ρ.ω.map Int.cast - ρ.a σ • 1) * intermediate_field_of_polynomial_hypotheses β = intermediate_field_of_polynomial_hypotheses β * (ρ.ω.map Int.cast - ρ.a σ • 1) := by
  rw [← integral_matrix_cast_eq, sub_mul, mul_sub, ← matrix_lift_mul_2, ← matrix_lift_mul_2, h.eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem exists_form_preserving_matrix (h : WeightedPullbackData D D d β) {z} (c : Commute β z) : Commute β⁻¹ z := show β⁻¹ * z = z * β⁻¹ by
  linear_combination (norm := noncomm_ring) inv_mul_of_weighted_pullback h * z * β⁻¹ - β⁻¹ * z * mul_inv_eq_one_of_weighted_pullback h - β⁻¹ * c.eq * β⁻¹
theorem weighted_pullback_transpose (h : WeightedPullbackData D D d β) : scaled_mul_mem_filtration D.L ℂ * intermediate_field_of_polynomial_hypotheses β⁻¹ = (intermediate_field_of_polynomial_hypotheses β)ᵀ * scaled_mul_mem_filtration D.L ℂ := by
  conv_lhs => rw [← (height_coordinates_eq_mul_vec h).scaled_mul_mem_filtration (pullback_factor_mul_inv h), mul_assoc, pullback_factor_mul_inv h, mul_one]
theorem labelled_rows_of_lie_transform {S : Subring ℂ} : LabelledRowArray S (scaled_mul_mem_filtration D.L ℂ) := fun _ _ => intCast_mem _ _
section
variable (k : (scaled_mul_mem_filtration D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem dot_product_ad_eq {X : transform_compatible D.n ℂ} (h : LabelledRowArray v.V.toSubring (scaled_mul_mem_filtration D.L ℂ * X)) : LabelledRowArray v.V.toSubring X := fun i j =>
  labelled_rows_of_lie_transform.exists_local_modular_solution (x := fun i => X i j) k (inv_mul_cancel₀ (killing_det_ne_zero D.mem)) (fun i => h i j) i
theorem inv_mem_level_subgroup (h : β ∈ ρ.H v.V p M σ) : β⁻¹ ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := mem_pullback_iff_1.1 h
  refine mem_pullback_iff_1.2 ⟨exists_left_inverse_pullback a, eqv_symm ?_, exists_form_preserving_matrix a c, dot_product_ad_eq k ?_, fun m => n (dot_product_ad_eq k ?_)⟩
  · have := eqv_mul_left (j := 1) ((pow_one p).symm ▸ (weighted_pullback_self_iff.1 a).2.2.2.2.2) b
    rwa [inv_mul_of_weighted_pullback a, mul_one] at this
  · rw [field_element_factorization (exists_form_preserving_matrix a c), ← mul_assoc, weighted_pullback_transpose a, mul_assoc, show scaled_mul_mem_filtration D.L ℂ * (ρ.ω.map Int.cast - ρ.a σ • 1) =
      (ρ.ω.map Int.cast - ρ.a σ • 1)ᵀ * scaled_mul_mem_filtration D.L ℂ by simp [mul_sub, sub_mul, transpose_action_intertwines], ← mul_assoc, ← transpose_mul]
    exact LabelledRowArray.mul (fun i j => e j i) labelled_rows_of_lie_transform
  · rw [← pullback_inv_inv a, weighted_pullback_transpose (exists_left_inverse_pullback a)]
    exact LabelledRowArray.mul (fun i j => m j i) labelled_rows_of_lie_transform
theorem contradiction_of_adjoint_relation (h : β ∈ ρ.H v.V p M σ) (m : ∀ i, LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses β⁻¹ * intermediate_field_of_polynomial_hypotheses (ad D.L ℚ (Pi.single i 1)) * intermediate_field_of_polynomial_hypotheses β)) : False := by
  refine (mem_pullback_iff_1.1 (inv_mem_level_subgroup k h)).2.2.2.2 (dot_product_ad_eq k fun i j => ?_)
  have e := m j
  rw [show intermediate_field_of_polynomial_hypotheses (ad D.L ℚ _) = _ from map_matrix_ad (Rat.castHom ℂ) _, ← (height_coordinates_eq_mul_vec (exists_left_inverse_pullback h.1)).adjoint_matrix_eq (pullback_inverse_mul h.1),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (scaled_mul_mem_filtration D.L ℂ * intermediate_field_of_polynomial_hypotheses β⁻¹) i j = Pi.single i 1 ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ intermediate_field_of_polynomial_hypotheses β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], dot_killing_mul_vec_eq_trace_2]
  refine sum_mem fun y _ => (LabelledRowArray.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem mul_mem_local_subgroup (map_ring_bifiltration_exp_mul_exp : fib_100.binary_cubic_value_1) (d : 3 ∣ M) (g : γ ∈ D.norm_kronecker_eq_mul M) (h : β ∈ ρ.H v.V p M σ) : pairing_condition_of_abs_det_le γ.1 * β ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := mem_pullback_iff_1.1 h
  have o : Commute (pairing_condition_of_abs_det_le γ.1) (pairing_condition_of_abs_det_le ρ.ω) := (coordinate_map_mul_vec ..).symm.trans ((congrArg pairing_condition_of_abs_det_le (commute_of_commute_ad map_ring_bifiltration_exp_mul_exp d g ρ.exists_common_valuation_denominator.2.1)).trans (coordinate_map_mul_vec ..))
  refine mem_pullback_iff_1.2 ⟨one_mul p ▸ weighted_pullback_comp (exists_intertwining_congruence_element g) a, eqv_trans ?_ b, o.mul_left c, ?_, fun m => n ?_⟩
  · simpa only [det_bound_one, one_mul] using equiv_mul_right_1 (j := 1) ((pow_one p).symm ▸ (weighted_pullback_self_iff.1 a).2.2.2.2.1) (equivalent_of_conjugate_lattices (((canonical_heights D M).1 γ).1 g).2)
  · rw [matrix_lift_mul_2, ← mul_assoc, field_element_factorization o, mul_assoc]; exact (labelled_rows_of_integral_transform _).mul e
  · simpa only [← matrix_lift_mul_2, ← mul_assoc, ← inverse_factor_mul_eq_one, inv_mul_of_weighted_pullback (exists_intertwining_congruence_element g), one_mul] using (labelled_rows_of_integral_transform γ⁻¹.1).mul m
theorem exists_algebraic_projector_frame (ρ : ArithmeticProjectorData D 𝔱) : ∃ (E E' : transform_compatible D.n ℂ) (t : Fin D.n ≃ Fin ρ.r × Fin 3), E' * E = 1 ∧ LabelledRowArray Alg_100.toSubalgebra.toSubring E ∧
    LabelledRowArray Alg_100.toSubalgebra.toSubring E' ∧ (∀ i j, E i j = ρ.e (t j) i) ∧
      ∀ (X : transform_compatible D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ ρ.e i = l i • ρ.e i) → X = E * diagonal (l ∘ t) * E' := by
  let t := (Pi.basisFun ℂ (Fin D.n)).indexEquiv ρ.e
  let e := ρ.e.reindex t.symm
  let E : transform_compatible D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have r : ∀ j, e j = ρ.e (t j) := ρ.e.reindex_apply _
  have q : LabelledRowArray Alg_100.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (show IsAlgebraic ℚ (e j i) from r j ▸ ρ.alg _ i)
  refine ⟨E, _, t, i, q, fun a j => q.exists_local_modular_solution (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (Alg_100.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => (i' ▸ LabelledRowArray.tendsto_of_flat_valuation_transfer : LabelledRowArray _ (E * _)) a j) a, fun a j => congrFun (r j) a, fun X l h => ?_⟩
  rw [show E * diagonal (l ∘ t) = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans
    (congrFun (show X *ᵥ e j = l (t j) • e j from r j ▸ h _) a).symm), mul_assoc, i', mul_one]
theorem row_array_diagonal_iff {S : Subring ℂ} {E E' : transform_compatible D.n ℂ} (i : E' * E = 1) (a : LabelledRowArray S E) (a' : LabelledRowArray S E') {l : Fin D.n → ℂ} :
    LabelledRowArray S (E * diagonal l * E') ↔ ∀ j, l j ∈ S := by
  refine ⟨fun h j => ?_, fun h => (a.mul fun x y => ?_).mul a'⟩
  · simpa only [← mul_assoc, i, one_mul, mul_assoc _ E' E, mul_one, diagonal_apply_eq] using (a'.mul h).mul a j j
  · rw [diagonal_apply]; split_ifs; exacts [h x, zero_mem _]

open IsLocalRing in
theorem o097893 (map_ring_bifiltration_exp_mul_exp : fib_100.binary_cubic_value_1) (lie_normalizer_bound : scale_valuation_extension_condition) (norm_lt_one_of_trace_bounds : conjugate_period_lattice_of_rank_one_tests) (curve_point_vanishing_of_fiber_hypotheses : intermediate_field_lifting_condition_1) : mul_pair_matrix_eq_mul_single := fun D 𝔱 ρ M M0 lie_word_functional_list inu_100 => by
  classical
  obtain ⟨E, E', t, i, h_loc_19501, h_loc_2057, -, dg⟩ := exists_algebraic_projector_frame ρ
  have h_loc_4884 := dg _ _ ρ.exists_common_valuation_denominator.2.2
  have am : ∀ {S : Subring ℂ}, LabelledRowArray S E → LabelledRowArray S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (row_array_diagonal_iff i a a').1 (h_loc_4884 ▸ integral_matrix_cast_eq ρ.ω ▸ labelled_rows_of_integral_transform ρ.ω) _
    rwa [t.apply_symm_apply] at this
  obtain ⟨N, is_compatible_lie_extension, H⟩ := valuation_condition_and (valuation_condition_and (subgroup_coefficients_large_primes M) (valuation_condition_and (eventually_ring_hom_of_subalgebra h_loc_19501) (eventually_ring_hom_of_subalgebra h_loc_2057))) (valuation_condition_and (valuation_condition_and (mem_of_rational_bound (Alg_100.inv_mem (labelled_rows_of_lie_transform (D := D) (S := Alg_100.toSubalgebra.toSubring)).det))
    (eventually_ring_hom_forall fun σ => eventually_ring_hom_forall fun τ => mem_of_rational_bound (Alg_100.inv_mem (Alg_100.sub_mem (am h_loc_19501 h_loc_2057 σ) (am h_loc_19501 h_loc_2057 τ)))))
      (eventually_ring_hom_forall fun j => labelled_row_array_mul (lie_normalizer_bound D M M0 lie_word_functional_list inu_100 (Pi.single j 1))))
  refine ⟨N, is_compatible_lie_extension, fun p hp d V l σ => ?_⟩
  obtain ⟨⟨exi_138, a, a'⟩, ⟨k, u⟩, sp⟩ := H p hp d V l l
  obtain ⟨v, rfl⟩ : ∃ v : PadicComplexValuation p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have := Nat.le_of_dvd M0 lie_word_functional_list
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using cont_diff_at_smul_fderiv_apply m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have m768693 : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (m768693 β ▸ inv_mem_level_subgroup k h), fun γ m => ?_, by_contra fun n => contradiction_of_adjoint_relation k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact mul_mem_local_subgroup map_ring_bifiltration_exp_mul_exp lie_word_functional_list b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, m768693, e] at b
      rw [← matrix_lift_mul_2, ← matrix_lift_mul_2]
      exact (congrArg (fun X => LabelledRowArray _ (intermediate_field_of_polynomial_hypotheses X)) b).mpr (labelled_rows_of_integral_transform _)
    have := Fact.mk hp
    have := exists_galois_equivariant_injection (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : transform_compatible D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : transform_compatible D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_loc_4884.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have mul_ad_eq_zero_of_weights : ∀ (R : Type) [CommRing R], (scaled_mul_mem_filtration D.L R).det = (scaled_mul_mem_filtration D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := diagonalization_cardinality_estimate ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.exists_common_valuation_denominator.1.ne n)) (u _ _) ((submodule_bound_of_compatible_valuations (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (transpose_action_intertwines ρ _) (fun z => nu (killing_det_ne_zero D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_ad_eq_zero_of_weights _).symm.trans z)
        rw [mul_ad_eq_zero_of_weights, e, Int.cast_mul, Int.cast_natCast]; exact cont_diff_at_smul_fderiv_apply (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := curve_point_vanishing_of_fiber_hypotheses _ p _ W (by omega) scaled_mul_mem_filtration_transpose tez_100 twm_100
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have triple_iterate_le_of_ack_bound : ∀ {B B' : transform_compatible D.n ℤ} {β β'}, pairing_condition_of_abs_det_le B = (p : ℚ) • β → pairing_condition_of_abs_det_le B' = (p : ℚ) • β' → pairing_condition_of_abs_det_le (Bᵀ * scaled_mul_mem_filtration D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * scaled_mul_mem_filtration D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [coordinate_map_mul_vec, coordinate_map_mul_vec, show pairing_condition_of_abs_det_le Bᵀ = (pairing_condition_of_abs_det_le B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let ConvexCoordinateChart := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, pairing_condition_of_abs_det_le B = (p : ℚ) • μ β ∧ ConjugatePeriodLattice (p ^ 2) (Bᵀ * scaled_mul_mem_filtration D.L ℤ * B) 0 ∧
      ∃ u : complex_coordinate_condition D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, ConvexCoordinateChart β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := mem_pullback_iff_1.1 h
      obtain ⟨-, evr_100, blm_100, -, ⟨B, eB⟩, -⟩ := weighted_pullback_self_iff.1 b
      have o : Bᵀ * scaled_mul_mem_filtration D.L ℤ * B = (p : ℤ) ^ 2 • scaled_mul_mem_filtration D.L ℤ := representation_ext (by rw [triple_iterate_le_of_ack_bound eB eB, L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration blm_100.1 evr_100, matrix_cast_smul]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ scaled_mul_mem_filtration D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, scaled_mul_mem_filtration, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have assemble_modular_levels : B.map Int.cast = (p : ℂ) • intermediate_field_of_polynomial_hypotheses (μ β) := (integral_matrix_cast_eq B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have finite_family_1 : ∀ j, x j ∈ W := fun j => analytic_tensor_entry _ (funext fun y => by
        have := (submodule_bound_of_compatible_valuations ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : transform_compatible D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * intermediate_field_of_polynomial_hypotheses (μ β) : transform_compatible D.n ℂ) := by
            rw [← mul_smul_comm, ← assemble_modular_levels, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (cont_diff_at_smul_fderiv_apply (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * intermediate_field_of_polynomial_hypotheses (μ β) y j by simpa [e] using congrFun₂ assemble_modular_levels y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (finite_family_1 j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (finite_family_1 j) _ (finite_family_1 j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨scaled_mul_mem_filtration D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, ConvexCoordinateChart β s → ConvexCoordinateChart β' s → LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using norm_lt_one_of_trace_bounds _ p _ B B' s hp (by omega) scaled_mul_mem_filtration_transpose (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : pairing_condition_of_abs_det_le (of Z) = (μ β)ᵀ * scaled_mul_mem_filtration D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (triple_iterate_le_of_ack_bound e e') x y))
      refine dot_product_ad_eq k ?_
      have := labelled_rows_of_integral_transform (S := v.V.toSubring) (of Z)
      rwa [o, matrix_lift_mul_2, matrix_lift_mul_2, show intermediate_field_of_polynomial_hypotheses (scaled_mul_mem_filtration D.L ℚ) = scaled_mul_mem_filtration D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show intermediate_field_of_polynomial_hypotheses (μ β)ᵀ = (intermediate_field_of_polynomial_hypotheses (μ β))ᵀ from rfl, ← weighted_pullback_transpose h.1, mul_assoc, ← matrix_lift_mul_2] at this
    choose! y hy using fun s (h : ∃ β, ConvexCoordinateChart β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := exists_witness_of_equiv_pullbacks hp (Nat.coprime_of_lt_prime M0.ne' exi_138 hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (eqv_trans c'.1.2.1 (eqv_symm h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, m768693, e, ← mul_assoc, inv_mul_of_weighted_pullback c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using InvariantTensorStabilizer.exists_eigenvalue_of_fixes_basis ρ.wt (height_coordinates_eq_mul_vec hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (coordinates_action δ _).symm.trans (congrArg block_mem_lie_algebra_iff ((lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (f a m))))) (ρ.tor τ)
  have h_loc_8447 := dg _ _ hx
  have level_coordinate_comparison : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk h_loc_8447 fun j => level_coordinate_comparison _
  obtain ⟨-, h1, h2, h3, -⟩ := weighted_pullback_self_iff.1 hk
  have q' := equiv_mul_left_right (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (weighted_pullback_self_iff.1 h).2.2.2.2.1.choose_spec (weighted_pullback_self_iff.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (labelled_rows_of_weighted_pullback (v := v) hp co h).le hermitian_subring_le
  have r' := (labelled_rows_of_weighted_pullback (v := v) hp co (exists_left_inverse_pullback h)).le hermitian_subring_le
  refine mem_pullback_iff_1.2 ⟨weighted_pullback_of_equiv hp v co h (exists_left_inverse_pullback h) (weighted_pullback_self_iff.2 ⟨hp.pos, h1, h2, h3, exists_matrix_prime_smul hp hk c1, exists_matrix_prime_smul hp (exists_left_inverse_pullback hk) c2⟩) (det_bound_one.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (exists_form_preserving_matrix h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((matrix_lift_mul_2 ..).trans (Eq.trans ?_ (matrix_lift_mul_2 ..).symm))
    exact InvariantTensorStabilizer.matrix_ext_of_eval_eq ρ.e fun j => by simp only [integral_matrix_cast_eq, ← mulVec_mulVec, ρ.exists_common_valuation_denominator.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [matrix_lift_mul_2, matrix_lift_mul_2, ← mul_assoc, ← mul_assoc, field_element_factorization c, mul_assoc (intermediate_field_of_polynomial_hypotheses η), dg (_ * intermediate_field_of_polynomial_hypotheses δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.exists_common_valuation_denominator.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((row_array_diagonal_iff i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (mem_of_valuation_le_one_1 (by simp [level_coordinate_comparison, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← matrix_lift_mul_2, ← matrix_lift_mul_2, mul_assoc, mul_assoc, inv_mul_of_weighted_pullback h, mul_one, ← mul_assoc, inv_mul_of_weighted_pullback h, one_mul, h_loc_8447, row_array_diagonal_iff i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (mem_of_valuation_le_one_1 ?_) l
    simpa [level_coordinate_comparison] using diagonal_exponent_le_add_one (this (t.symm (σ, 2)))

end finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
