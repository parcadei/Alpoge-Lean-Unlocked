import P.AffineRelationSystem_M94191
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset finite_scale_index.L
open integral_matrix_polynomial_bound (ValuativeRankOneBounds)
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {N N' n : ℕ} {c : Fin N → transform_compatible N B} {L : IntegralLieBracket N}

theorem deriv_eq_sum_of_weighted_sum {S ι : Type} [CommRing S] [Algebra S B] (s : Finset ι) (D : ι → Derivation S B B) (x : B) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := map_sum (AddMonoidHom.mk' (fun D : Derivation S B B => D x) fun _ _ => rfl) D s
def matrix_linear_combination (c : Fin N → transform_compatible N B) : complex_coordinate_condition N B →ₗ[B] transform_compatible N B := Fintype.linearCombination B c
theorem matrix_relation_combine_eq (c : Fin N → transform_compatible N B) (x : complex_coordinate_condition N B) : matrix_relation_combine c x = matrix_linear_combination c x := rfl
theorem matrix_combination_single (c : Fin N → transform_compatible N B) (j : Fin N) : matrix_relation_combine c (Pi.single j 1) = c j := by simp [matrix_relation_combine, Pi.single_apply]
theorem map_matrix_relation_combine (β : B →+* R) (c : Fin N → transform_compatible N B) (x : complex_coordinate_condition N B) : (matrix_relation_combine c x).map β = matrix_relation_combine (fun i => (c i).map β) (β ∘ x) := by
  ext p q; simp [matrix_relation_combine, Matrix.sum_apply]
theorem map_matrix_ad (β : B →+* R) (x : complex_coordinate_condition N B) : (ad L B x).map β = ad L R (β ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem map_matrix_mul_vec_1 {ι κ : Type} [Fintype κ] (β : B →+* R) (g : Matrix ι κ B) (x : κ → B) : β ∘ (g *ᵥ x) = g.map β *ᵥ (β ∘ x) :=
  funext fun i => β.map_mulVec g x i
theorem Lie.map (h : Lie c) (β : B →+* R) : Lie fun i => (c i).map β :=
  ⟨fun i j k => (congrArg β (h.1 i j k)).trans (map_neg β _), fun i j => by
    have := congrArg β.mapMatrix (h.2 i j)
    rw [map_sub, map_mul, map_mul] at this
    exact this.trans (map_matrix_relation_combine β c fun k => c i k j)⟩
theorem matrix_combination_commutator (h : Lie c) (x y : complex_coordinate_condition N B) : matrix_relation_combine c (matrix_relation_combine c x *ᵥ y) = matrix_relation_combine c x * matrix_relation_combine c y - matrix_relation_combine c y * matrix_relation_combine c x := by
  have e : ∀ i j, matrix_linear_combination c (c i *ᵥ Pi.single j 1) = c i * c j - c j * c i := fun i j => by
    rw [h.2, mulVec_single_one]; rfl
  conv_lhs => rw [matrix_relation_combine_eq, matrix_relation_combine, pi_eq_sum_univ' y]
  simp only [matrix_relation_combine, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, map_sum, map_smul, e, smul_sub, sum_sub_distrib,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum, smul_smul]
  congr 1
  all_goals first | rfl | exact sum_comm.trans (by simp only [mul_comm])
theorem intertwine_matrix_combination {c' : Fin N' → transform_compatible N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ j, g * c j = matrix_relation_combine c' (g *ᵥ Pi.single j 1) * g)
    (x : complex_coordinate_condition N B) : g * matrix_relation_combine c x = matrix_relation_combine c' (g *ᵥ x) * g := by
  conv_rhs => rw [matrix_relation_combine_eq, pi_eq_sum_univ' x]
  simp only [matrix_relation_combine, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact sum_congr rfl fun j _ => congrArg _ (h j)
theorem matrix_relation_combine_map {c' : Fin N' → transform_compatible N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ x, g * matrix_relation_combine c x = matrix_relation_combine c' (g *ᵥ x) * g) (β : B →+* R) :
    ∀ x, g.map β * matrix_relation_combine (fun i => (c i).map β) x = matrix_relation_combine (fun i => (c' i).map β) (g.map β *ᵥ x) * g.map β := intertwine_matrix_combination fun j => by
  have := congrArg (·.map β) (h (Pi.single j 1))
  simp only [Matrix.map_mul, matrix_combination_single, map_matrix_relation_combine, mulVec_single_one] at this ⊢
  exact this

section
variable (u : IsUnit (scaled_mul_mem_filtration L B).det)
include u
theorem matrix_eq_of_pairing_eq {S T : transform_compatible N B} (h : ∀ z x, z ⬝ᵥ scaled_mul_mem_filtration L B *ᵥ S *ᵥ x = z ⬝ᵥ scaled_mul_mem_filtration L B *ᵥ T *ᵥ x) : S = T :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (exists_endomorphism_of_transcendence_basis fun z x => by rw [← mulVec_mulVec, ← mulVec_mulVec, h])
theorem ad_injective {x y : complex_coordinate_condition N B} (e : ad L B x = ad L B y) : x = y :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (funext fun i => by
    have := dot_killing_mul_vec_eq_trace_2 (L := L) (Pi.single i 1) x
    rwa [e, ← dot_killing_mul_vec_eq_trace_2, single_one_dotProduct, single_one_dotProduct] at this)
theorem paired_bounds_of_parity_reduction {δ : transform_compatible N B} (d : ∀ x, ad L B (δ *ᵥ x) = δ * ad L B x - ad L B x * δ) : ∃ y, δ = ad L B y := by
  let φ : complex_coordinate_condition N B →ₗ[B] B := traceLinearMap _ B B ∘ₗ LinearMap.mulRight B δ ∘ₗ matrix_to_derivation_polynomial L B
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ scaled_mul_mem_filtration L B *ᵥ y = (ad L B x * δ).trace := ⟨(scaled_mul_mem_filtration L B)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, matrix_eq_of_pairing_eq u fun a b => ?_⟩
  have := e (ad L B b *ᵥ a)
  rw [dot_killing_mul_vec_eq_trace_2, ad_mul_vec_eq_commutator] at this
  rw [dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, d, ad_mul_vec_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B a) _ (ad L B b)] at this ⊢
  exact this.symm
end

theorem parabolic_matrix_map (s : ValuativeRankOneBounds) (β : B →+* R) : (parabolic_conjugation_integrality s B).map β = parabolic_conjugation_integrality s R := by
  rw [parabolic_conjugation_integrality, diagonal_map (map_zero β)]; simp [parabolic_conjugation_integrality]
theorem parabolic_conjugation_cube (s : ValuativeRankOneBounds) : parabolic_conjugation_integrality s B ^ 3 = parabolic_conjugation_integrality s B := by
  rw [parabolic_conjugation_integrality, diagonal_pow]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.pow_apply]
  generalize s.w a = w
  fin_cases w <;> norm_num
theorem ad_parabolic_commutator (s : ValuativeRankOneBounds) (x : complex_coordinate_condition s.N B) : ad s.L B (parabolic_conjugation_integrality s B *ᵥ x) = parabolic_conjugation_integrality s B * ad s.L B x - ad s.L B x * parabolic_conjugation_integrality s B := by
  ext p q
  simp only [parabolic_conjugation_integrality, ad, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    map_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases z : s.L.c a p q = 0
  · simp [z]
  · have := congrArg (Nat.cast : ℕ → B) (s.transfer_invariant_valuation_predicate a q p z)
    push_cast at this
    linear_combination (-(x a * (s.L.c a p q : B))) * this

section
variable {I : Ideal B} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (Ideal.Quotient.mk I)
theorem ad_eigenvector_blocks {S : transform_compatible N B} : q S = 0 ↔ ∀ i j, S i j ∈ I := by
  simp only [← Matrix.ext_iff, RingHom.mapMatrix_apply, map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
include hI
theorem block_inclusions_transpose_recover {a b : B} (h : a ∈ I) (h' : b ∈ I) : a * b = 0 := hI.le (Ideal.mul_mem_mul h h')
theorem eventually_bounded_family_relation_of_mem_adjoin {S T : transform_compatible N B} (h : q S = 0) (h' : q T = 0) : S * T = 0 :=
  Matrix.ext fun i j => mul_apply.trans (sum_eq_zero fun k _ => block_inclusions_transpose_recover hI (ad_eigenvector_blocks.1 h i k) (ad_eigenvector_blocks.1 h' k j))
theorem is_unit_mk_of_eval_ne_zero {g : transform_compatible N B} (h : IsUnit (q g)) : IsUnit g := by
  obtain ⟨b, e⟩ := ((isUnit_iff_isUnit_det _).1 h).exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← RingHom.map_det, ← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at e
  exact (isUnit_iff_isUnit_det _).2 (.of_mul_eq_one (b * (2 - g.det * b)) (by linear_combination -block_inclusions_transpose_recover hI e e))

theorem derivation_of_ad_commutator (u : IsUnit (scaled_mul_mem_filtration L B).det) (ρ : complex_coordinate_condition N B →ₗ[B] transform_compatible N B) (h : ∀ x y, ρ (ρ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (e : ∀ x, q (ρ x) = q (ad L B x)) {η : transform_compatible N B} (a : ∀ x, ad L B (η *ᵥ x) = η * ad L B x - ad L B x * η)
    (b : ∀ x, ρ (η *ᵥ x) = η * ρ x - ρ x * η) :
    ∃ ψ, q ψ = 0 ∧ ψ * η = η * ψ ∧ ∀ x, (1 + ψ) * ρ x = ad L B ((1 + ψ) *ᵥ x) * (1 + ψ) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, ρ = matrix_to_derivation_polynomial L B + φ := ⟨ρ - matrix_to_derivation_polynomial L B, (add_sub_cancel _ _).symm⟩
  simp only [LinearMap.add_apply, ← ad_eq_structure_matrix] at h e b ⊢
  replace e : ∀ x, q (φ x) = 0 := fun x => add_eq_left.1 ((map_add _ _ _).symm.trans (e x))
  obtain ⟨T, hT⟩ := toBilin'.surjective (((LinearMap.mul B (transform_compatible N B)).compl₁₂ (matrix_to_derivation_polynomial L B) φ).compr₂ (traceLinearMap _ B B))
  have k : ∀ z x, z ⬝ᵥ scaled_mul_mem_filtration L B *ᵥ ((scaled_mul_mem_filtration L B)⁻¹ * T) *ᵥ x = (ad L B z * φ x).trace := fun z x => by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u, ← toBilin'_apply', hT]; rfl
  have t : q T = 0 := ad_eigenvector_blocks.2 fun i j => by
    rw [← toBilin'_single T i j, hT]
    exact I.sum_mem (t := univ) fun p _ => ad_eigenvector_blocks.1 (show q (ad L B (Pi.single i 1) * φ (Pi.single j 1)) = 0 by
      rw [map_mul, e, mul_zero]) p p
  have z : q ((scaled_mul_mem_filtration L B)⁻¹ * T) = 0 := by rw [map_mul, t, mul_zero]
  generalize (scaled_mul_mem_filtration L B)⁻¹ * T = ψ at k z
  have v : ∀ S, q S = 0 → ∀ y, φ (S *ᵥ y) = 0 ∧ q (ad L B (S *ᵥ y)) = 0 := fun S p y => by
    have m : ∀ i, (S *ᵥ y) i ∈ I := fun i => I.sum_mem (t := univ) fun j _ => I.mul_mem_right _ (ad_eigenvector_blocks.1 p i j)
    refine ⟨?_, ad_eigenvector_blocks.2 fun i j => ?_⟩
    · rw [pi_eq_sum_univ' (S *ᵥ y), map_sum]
      exact sum_eq_zero fun i _ => (map_smul _ _ _).trans (Matrix.ext fun _ _ => block_inclusions_transpose_recover hI (m i) (ad_eigenvector_blocks.1 (e _) _ _))
    · rw [ad, Matrix.sum_apply]
      exact I.sum_mem fun l _ => I.mul_mem_right _ (m l)
  refine ⟨ψ, z, matrix_eq_of_pairing_eq u fun z x => ?_, fun x => ?_⟩
  · have p : φ (η *ᵥ x) = η * φ x - φ x * η := by linear_combination (norm := noncomm_ring) b x - a x
    have r := k (η *ᵥ z) x
    rw [dot_killing_mul_vec_eq_trace_2, a] at r
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, p, dot_killing_mul_vec_eq_trace_2, a]
    simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B z) _ η] at r ⊢
    linear_combination r
  · have p : φ x + ψ * ad L B x = ad L B (ψ *ᵥ x) + ad L B x * ψ := matrix_eq_of_pairing_eq u fun z y => by
      have r : ad L B (φ x *ᵥ y) + φ (ad L B x *ᵥ y) = ad L B x * φ y - φ y * ad L B x + (φ x * ad L B y - ad L B y * φ x) := by
        have := h x y
        rw [add_mulVec, ad_add_3, map_add, (v _ (e x) y).1, ad_mul_vec_eq_commutator] at this
        linear_combination (norm := noncomm_ring) this + eventually_bounded_family_relation_of_mem_adjoin hI (e x) (e y) - eventually_bounded_family_relation_of_mem_adjoin hI (e y) (e x)
      have r1 := k (ad L B z *ᵥ x) y
      have r2 := k (ad L B y *ᵥ z) x
      rw [dot_killing_mul_vec_eq_trace_2, ad_mul_vec_eq_commutator] at r1 r2
      rw [add_mulVec, add_mulVec, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, k,
        dot_killing_mul_vec_eq_trace_2, ← trace_add, ← mul_add, r, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ad_mul_vec_eq_commutator, ad_mul_vec_eq_commutator]
      simp only [mul_sub, mul_add, sub_mul, trace_sub, trace_add, ← mul_assoc, trace_mul_cycle (ad L B z) _ (ad L B x),
        trace_mul_cycle (ad L B z) _ (ad L B y)] at r1 r2 ⊢
      linear_combination -r1 - r2
    rw [add_mulVec, one_mulVec, ad_add_3]
    linear_combination (norm := noncomm_ring) p + eventually_bounded_family_relation_of_mem_adjoin hI z (e x) - eventually_bounded_family_relation_of_mem_adjoin hI (v _ z x).2 z
end

theorem analytic_derivative_condition_holds_1 : affine_relation_analytic_derivative_condition := fun s A B _ _ P φ ok un I g hI ⟨g1, g2, lift_compatibility_of_intertwining⟩ => by
  obtain ⟨b, hb⟩ := un.1.exists_left_inv
  have lie := Lie.map ok.lie φ
  have curve_point_vanishing_of_fiber_hypotheses : P.ad φ (φ ∘ P.h) ^ 3 = P.ad φ (φ ∘ P.h) := by
    have := congrArg φ.mapMatrix ok.transfer_invariant_valuation_predicate.1
    rwa [map_pow, RingHom.mapMatrix_apply, map_matrix_relation_combine] at this
  have mp : ∀ x, (Ideal.Quotient.mk I).mapMatrix (P.ad φ x) = P.ad ((Ideal.Quotient.mk I).comp φ) (Ideal.Quotient.mk I ∘ x) :=
    fun x => map_matrix_relation_combine _ _ x
  have spe_100 := parabolic_conjugation_cube (B := B) s
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (Ideal.Quotient.mk I).mapMatrix (g * P.ad φ (φ ∘ P.h) - parabolic_conjugation_integrality s B * g) = 0 := by
    rw [map_sub, map_mul, map_mul, mp, sub_eq_zero]
    exact lift_compatibility_of_intertwining.trans (congrArg (· * _) (parabolic_matrix_map s _).symm)
  have is_homogeneous_det_1 := matrix_combination_commutator lie (φ ∘ P.h)
  change ∀ y, P.ad φ (P.ad φ _ *ᵥ y) = P.ad φ _ * P.ad φ y - P.ad φ y * P.ad φ _ at is_homogeneous_det_1
  unfold rational_matrix_algebra_extension_condition
  generalize P.ad φ (φ ∘ P.h) = θ at curve_point_vanishing_of_fiber_hypotheses ad_mul_vec_eq_inclusion_mul_ad_mul_projection is_homogeneous_det_1
  have de := ad_parabolic_commutator (B := B) s
  generalize parabolic_conjugation_integrality s B = η at spe_100 ad_mul_vec_eq_inclusion_mul_ad_mul_projection de
  obtain ⟨g₀, a1, a2⟩ : ∃ g₀, g₀ * θ = η * g₀ ∧ (Ideal.Quotient.mk I).mapMatrix g₀ = (Ideal.Quotient.mk I).mapMatrix g := by
    refine ⟨(1 - η ^ 2) * g * (1 - θ ^ 2) + b • (η ^ 2 * g * θ ^ 2 + η * g * θ), ?_, ?_⟩
    · rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg₂ (· + b • ·) (by linear_combination (norm := noncomm_ring) spe_100 * g * (1 - θ ^ 2) - (1 - η ^ 2) * g * curve_point_vanishing_of_fiber_hypotheses)
        (by linear_combination (norm := noncomm_ring) η ^ 2 * g * curve_point_vanishing_of_fiber_hypotheses - spe_100 * g * θ ^ 2)
    · obtain ⟨W, hW⟩ : ∃ W, W = g * θ - η * g := ⟨_, rfl⟩
      have e1 : η ^ 2 * g * θ ^ 2 + η * g * θ = η ^ 2 * g + η ^ 2 * g + (η ^ 2 * (η * W + W * θ) + η * W) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * spe_100 * g
      have e2 : (1 - η ^ 2) * g * (1 - θ ^ 2) + η ^ 2 * g = g - (1 - η ^ 2) * (η * W + W * θ) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * spe_100 * g
      rw [← hW] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      rw [e1, smul_add, ← two_smul B (η ^ 2 * g), smul_smul, hb, one_smul, ← add_assoc, e2, Algebra.smul_def]
      simp only [map_add, map_sub, map_mul, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_zero, zero_mul, add_zero, sub_zero]
  obtain ⟨G, rfl⟩ := is_unit_mk_of_eval_ne_zero hI ((congrArg IsUnit a2).mpr g1)
  have a3 : θ * G⁻¹.1 = G⁻¹.1 * η := by rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← a1, Units.inv_mul_cancel_left]
  obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := derivation_of_ad_commutator hI un.2 (LinearMap.mulLeft B G.1 ∘ₗ LinearMap.mulRight B G⁻¹.1 ∘ₗ matrix_linear_combination _ ∘ₗ G⁻¹.1.mulVecLin)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mulVecLin_apply, ← matrix_relation_combine_eq]
      rw [mulVec_mulVec, Units.inv_mul_cancel_left, ← mulVec_mulVec, matrix_combination_commutator lie]
      simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]) (fun x => by
      have := g2 (Ideal.Quotient.mk I ∘ (G⁻¹.1 *ᵥ x))
      rw [← mp, ← RingHom.mapMatrix_apply, ← a2, RingHom.mapMatrix_apply _ G.1, ← map_matrix_mul_vec_1, mulVec_mulVec, Units.mul_inv,
        one_mulVec, ← map_matrix_ad] at this
      refine ((map_mul _ _ _).trans (congrArg _ (map_mul _ _ _))).trans ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) this).trans ?_))
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, Units.mul_inv_cancel_right]) de fun x => by
      change G.1 * (P.ad φ (G⁻¹.1 *ᵥ η *ᵥ x) * _) = η * (G.1 * (P.ad φ _ * _)) - G.1 * (P.ad φ _ * _) * η
      rw [mulVec_mulVec, ← a3, ← mulVec_mulVec, is_homogeneous_det_1, ← mul_assoc η, ← a1]
      simp only [mul_sub, sub_mul, mul_assoc, a3]
      rfl
  refine ⟨(1 + ψ) * G.1, ⟨(is_unit_mk_of_eval_ne_zero hI (by rw [map_add, p1, add_zero, map_one]; exact isUnit_one)).mul G.isUnit, fun x => ?_,
    by rw [mul_assoc, a1, ← mul_assoc, add_mul, p2, ← mul_assoc, mul_add, one_mul, mul_one]⟩,
    ad_eigenvector_blocks.1 (by rw [map_sub, map_mul, map_add, p1, add_zero, map_one, one_mul, a2, sub_self])⟩
  have := projection_eq_of_bracket_eq_zero (G.1 *ᵥ x)
  change _ * (G.1 * (P.ad φ (G⁻¹.1 *ᵥ G.1 *ᵥ x) * _)) = _ at this
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_mulVec] at this
  rw [← mul_assoc (ad _ _ _), ← this]
  simp only [mul_assoc, Units.inv_mul, mul_one]

end finite_scale_index.valuation_matrix_subring.P
