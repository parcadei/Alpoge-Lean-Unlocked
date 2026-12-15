import P.LocalNumberFieldEstimate_M99302
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing
variable {Λ : IntegralLieBracketBasis l} {g g' θ θ' M : transform_compatible n R} {y z : complex_coordinate_condition n R} {J : Ideal R}

open Classical in
variable (H R Λ) in
def projections_preserve_neg_eigenspace (b : Fin n) : transform_compatible n R := diagonal fun a => if H.wt a - H.wt b ∈ Λ then 1 else 0
theorem commutes_with_projection : g ∈ HomogeneousMonomialCircuit H R Λ ↔ ∀ b, g * projections_preserve_neg_eigenspace H R Λ b = projections_preserve_neg_eigenspace H R Λ b * g :=
  ⟨fun h b => Matrix.ext fun p q => by
    rw [projections_preserve_neg_eigenspace, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt p - H.wt q ∈ Λ
    · have e : H.wt p - H.wt b ∈ Λ ↔ H.wt q - H.wt b ∈ Λ := by rw [← sub_add_sub_cancel _ (H.wt q)]; exact add_mem_cancel_left c
      exact (em (H.wt q - H.wt b ∈ Λ)).elim (fun d => by rw [if_pos d, if_pos (e.2 d)]) fun d => by rw [if_neg d, if_neg (mt e.1 d)]
    · rw [h p q c, mul_zero, mul_zero],
  fun h p q (c : _ ∉ Λ) => by
    have := congrFun₂ (h q) p q
    rwa [projections_preserve_neg_eigenspace, mul_diagonal, diagonal_mul, if_neg c, if_pos (by simp), mul_one, zero_mul] at this⟩
theorem inverse_commutes_of_commutes {P : transform_compatible n R} (e : g * g' = 1) (h : g * P = P * g) : g' * P = P * g' := by
  rw [← mul_one (g' * P), ← e, mul_assoc, ← mul_assoc P, ← h, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem circuit_mem_of_equiv (e : g * g' = 1) (h : g ∈ HomogeneousMonomialCircuit H R Λ) : g' ∈ HomogeneousMonomialCircuit H R Λ := commutes_with_projection.2 fun b => inverse_commutes_of_commutes e (commutes_with_projection.1 h b)
theorem SeparatedWeightHypotheses.conjugate_mem_monomial_circuit (γ : SeparatedWeightHypotheses H R) (hm : SurjectiveParabolicLieEndomorphism H.L θ) (e : θ * θ' = 1) (k : θ ∈ preserves_product_and_polynomial H R Λ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ HomogeneousMonomialCircuit H R Λ :=
  commutes_with_projection.2 fun b => by
    have e' := mul_eq_one_comm.1 e
    have q : ∀ y ∈ integer_relation_submodule H R Λ, Commute (ad H.L R y) (θ' * projections_preserve_neg_eigenspace H R Λ b * θ) := fun y a => by
      rw [Commute, SemiconjBy, mul_assoc _ θ, hm, mul_assoc θ' _ (_ * θ), ← mul_assoc (projections_preserve_neg_eigenspace H R Λ b), ← commutes_with_projection.1 (ad_mem_of_support_subset (k y a)), hm.adjoint_matrix_eq e]
      simp only [← mul_assoc, e', one_mul]
    have := binary_lie_comparison_property.group_generator_induction (P := fun g => Commute g (θ' * projections_preserve_neg_eigenspace H R Λ b * θ)) (fun u _ => Matrix.ext fun p r => by
      obtain ⟨h, d, hd, h0, -, d2⟩ := γ.derivation_frame_base_change
      have := congrFun₂ (q h fun a c => h0 a fun f => c (f ▸ zero_mem Λ)).eq p r
      rw [hd, mul_diagonal, diagonal_mul, mul_comm _ (d r), ← sub_eq_zero, ← sub_mul] at this
      rw [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mul_diagonal, diagonal_mul, mul_comm]
      exact (em (H.wt p = H.wt r)).elim (fun c => by rw [c]) fun c => by rw [(d2 p r c).mul_right_eq_zero.1 this, zero_mul, zero_mul])
      (fun i _ c a _ => ((Commute.one_left _).add_left ((q _ (single_mem_relation_submodule c)).smul_left _)).add_left (((q _ (single_mem_relation_submodule c)).pow_left 2).smul_left _))
      (fun _ _ => Commute.mul_left) hg
    rw [← mul_one (_ * projections_preserve_neg_eigenspace H R Λ b), ← e, mul_assoc θ g, mul_assoc θ, mul_assoc g, mul_assoc θ, ← mul_assoc _ θ θ', mul_assoc g, this.eq]
    simp only [← mul_assoc, e, one_mul]
variable (H Λ J) in
def complex_coordinate_submodule : Submodule R (complex_coordinate_condition n R) := integer_relation_submodule H R Λ ⊓ .pi Set.univ fun _ => J
theorem ad_standard_generator (h : ∀ i, y i ∈ J) (a b) : ad H.L R y a b ∈ J := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun i _ => J.mul_mem_right _ (h i)
theorem semilinear_mul_vec_mem (σ : R →+* R) (s : ∀ b ∈ J, σ b ∈ J) (k : θ ∈ preserves_product_and_polynomial H R Λ) (h : y ∈ complex_coordinate_submodule H Λ J) : θ *ᵥ (σ ∘ y) ∈ complex_coordinate_submodule H Λ J :=
  ⟨k _ (map_mem_integral_set σ h.1), fun a _ => show ∑ b, θ a b * σ (y b) ∈ J from J.sum_mem fun b _ => J.mul_mem_left _ (s _ (h.2 b trivial))⟩
section
variable (blo_104 : ∀ a ∈ J, ∀ b ∈ J, a * b = 0)
include blo_104
theorem adjoint_conjugate_bracket_coordinates {N : transform_compatible n R} (h : ∀ a b, M a b ∈ J) (h' : ∀ a b, N a b ∈ J) : M * N = 0 :=
  Matrix.ext fun _ _ => Matrix.mul_apply.trans (Finset.sum_eq_zero fun _ _ => blo_104 _ (h _ _) _ (h' _ _))
theorem coeff_single_one_mul_1 (h : y ∈ complex_coordinate_submodule H Λ J) (h' : z ∈ complex_coordinate_submodule H Λ J) : (1 + ad H.L R y) * (1 + ad H.L R z) = 1 + ad H.L R (y + z) := by
  rw [mul_add, mul_one, add_mul, one_mul, adjoint_conjugate_bracket_coordinates blo_104 (ad_standard_generator fun i => h.2 i trivial) (ad_standard_generator fun i => h'.2 i trivial), add_zero, ad_add_3, add_assoc]
theorem intertwine_iff_ad_commutator (h : ∀ a b, M a b ∈ J) (y) : (1 + M) * ad H.L R y = ad H.L R ((1 + M) *ᵥ y) * (1 + M) ↔
    ad H.L R (M *ᵥ y) = M * ad H.L R y - ad H.L R y * M := by
  rw [add_mulVec, one_mulVec, ad_add_3, add_mul, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one,
    adjoint_conjugate_bracket_coordinates blo_104 (ad_standard_generator (y := M *ᵥ y) fun i => show ∑ b, M i b * y b ∈ J from J.sum_mem fun b _ => J.mul_mem_right _ (h i b)) h, add_zero, add_assoc, add_right_inj, eq_sub_iff_add_eq', eq_comm]
theorem SeparatedWeightHypotheses.exists_ad_of_congruent_one (γ : SeparatedWeightHypotheses H R) (hg : g ∈ weight_submonoid H R Λ.toAddSubmonoid) (h : coordinate_integrality_condition_1 J g 1) : ∃ y ∈ complex_coordinate_submodule H Λ J, g = 1 + ad H.L R y := by
  obtain ⟨y, e⟩ := γ.paired_bounds_of_parity_reduction fun i => (intertwine_iff_ad_commutator blo_104 h _).1 (by rw [add_sub_cancel]; exact hg.1 _)
  refine ⟨y, ⟨fun _ => γ.ultrametric_theta_torsion_criterion (e ▸ sub_mem hg.2 (diagonal_mem_of_zero_mem (zero_mem Λ) _)), fun i _ => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun
    ((γ.map (Ideal.Quotient.mk J)).inj (y := Ideal.Quotient.mk J ∘ y) ?_) i)⟩, by rw [← e, add_sub_cancel]⟩
  rw [← map_matrix_ad, ← e]; exact Matrix.ext fun a b => Ideal.Quotient.eq_zero_iff_mem.2 (h a b)
theorem SeparatedWeightHypotheses.one_add_ad_mem_group (γ : SeparatedWeightHypotheses H R) (δ : SeparatedWeightBounds H R) (h : y ∈ complex_coordinate_submodule H Λ J) : 1 + ad H.L R y ∈ G H Λ ⊤ := by
  have := isLocalHom_of_le_jacobson_bot J fun a b => Ideal.mem_jacobson_bot.2 fun c =>
    IsUnit.of_mul_eq_one (1 - a * c) (by linear_combination (-c * c) * blo_104 a b a b)
  have e := coeff_single_one_mul_1 blo_104 h (neg_mem h)
  rw [add_neg_cancel, ad_zero_2, add_zero] at e
  have s := add_mem (diagonal_mem_of_zero_mem (zero_mem Λ) _ : (1 : transform_compatible n R) ∈ HomogeneousMonomialCircuit H R Λ) (ad_mem_of_support_subset h.1)
  refine γ.lift δ _ (Ideal.Quotient.mk_surjective (I := J)) (fun v => (intertwine_iff_ad_commutator blo_104 (ad_standard_generator fun i => h.2 i trivial) v).2 (ad_mul_vec_eq_commutator _ _)) e s (circuit_mem_of_equiv e s) ?_
  rw [map_add, map_one, show (Ideal.Quotient.mk J).mapMatrix _ = 0 from Matrix.ext fun a b =>
    Ideal.Quotient.eq_zero_iff_mem.2 (ad_standard_generator (fun i => h.2 i trivial) a b), add_zero]
  exact one_mem _
end
theorem matrix_congruent_iff_map_eq : coordinate_integrality_condition_1 J g g' ↔ (Ideal.Quotient.mk J).mapMatrix g = (Ideal.Quotient.mk J).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (congrFun₂ h a b)⟩
variable (γ : SeparatedWeightHypotheses H R) (δ : SeparatedWeightBounds H R) (I : Ideal R) [IsAdicComplete I R]
include γ δ
theorem SeparatedWeightHypotheses.uniform_bound_of_projective_generators {p : ℕ → transform_compatible n R → Prop} (st : ∀ j, ∀ h ∈ G H Λ ⊤, p j h → ∃ h' ∈ G H Λ ⊤, p (j + 1) h' ∧ coordinate_integrality_condition_1 (I ^ (j + 1)) h h')
    (hg : g ∈ G H Λ ⊤) (h0 : p 0 g) : ∃ h ∈ G H Λ ⊤, coordinate_integrality_condition_1 I g h ∧ ∀ j, ∃ h', p j h' ∧ coordinate_integrality_condition_1 (I ^ j) h' h := by
  choose! s s1 s2 mul_vec_eq_zero_of_det_ne_zero using st
  let f : ℕ → transform_compatible n R := fun j => j.rec g s
  have f1 : ∀ j, f j ∈ G H Λ ⊤ ∧ p j (f j) := fun j => j.rec ⟨hg, h0⟩ fun j a => ⟨s1 j _ a.1 a.2, s2 j _ a.1 a.2⟩
  have f2 := fun j => mul_vec_eq_zero_of_det_ne_zero j _ (f1 j).1 (f1 j).2
  choose h hh using fun a b => IsPrecomplete.prec' (I := I) (fun j => f j a b) ((AdicCompletion.isAdicCauchy_iff I R _).2 fun j =>
    SModEq.sub_mem.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.pow_le_pow_right j.le_succ (f2 j a b)))
  have map_ring_bifiltration_exp_mul_exp : ∀ j, coordinate_integrality_condition_1 (I ^ j) (f j) (of h) := fun j a b => by simpa [SModEq.sub_mem] using hh a b j
  have lie_bracket_matrix_intertwine : ∀ j, (Ideal.Quotient.mk (I ^ j)).mapMatrix (of h) ∈ G H Λ ⊤ := fun j => matrix_congruent_iff_map_eq.1 (map_ring_bifiltration_exp_mul_exp j) ▸ map_matrix_mem_top _ γ.two (f1 j).1
  have z : ∀ a : R, (∀ j, Ideal.Quotient.mk (I ^ j) a = 0) → a = 0 := fun a e => IsHausdorff.haus' (I := I) a fun j =>
    SModEq.zero.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.Quotient.eq_zero_iff_mem.1 (e j))
  have := isLocalHom_of_le_jacobson_bot (I ^ 1) ((pow_one I).trans_le (IsAdicComplete.le_jacobson_bot I))
  obtain ⟨h', e⟩ := ((isUnit_iff_isUnit_det _).2 (isUnit_of_map_unit (Ideal.Quotient.mk (I ^ 1)) (of h).det (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 ((γ.map (Ideal.Quotient.mk _)).product_automorphism_of_fixed_vectors (lie_bracket_matrix_intertwine 1)).1))).exists_right_inv
  have sh : of h ∈ HomogeneousMonomialCircuit H R Λ := fun a b c => z _ fun j => ((γ.map (Ideal.Quotient.mk _)).generated_le_weight_submonoid (lie_bracket_matrix_intertwine j)).2 a b c
  refine ⟨of h, γ.lift δ _ Ideal.Quotient.mk_surjective (bounded_ratio_multiplier_of_joint_hypotheses fun i => sub_eq_zero.1 (Matrix.ext fun a b => z _ fun j => congrFun₂
    ((map_matrix_ad_difference (Ideal.Quotient.mk (I ^ j)) _ i).trans (sub_eq_zero.2 (((γ.map (Ideal.Quotient.mk _)).generated_le_weight_submonoid (lie_bracket_matrix_intertwine j)).1 _))) a b)) e sh (circuit_mem_of_equiv e sh) (lie_bracket_matrix_intertwine 1),
    pow_one I ▸ matrix_congruent_iff_map_eq.2 ((matrix_congruent_iff_map_eq.1 (f2 0)).trans (matrix_congruent_iff_map_eq.1 (map_ring_bifiltration_exp_mul_exp 1))), fun j => ⟨_, (f1 j).2, map_ring_bifiltration_exp_mul_exp j⟩⟩
theorem SeparatedWeightHypotheses.parabolic_factorization_criterion (σ : R →+* R) (hσ : ∀ a ∈ I, σ a ∈ I) (hm : SurjectiveParabolicLieEndomorphism H.L θ) (e : θ * θ' = 1) (k : θ ∈ preserves_product_and_polynomial H R Λ) (hg : g * θ' ∈ G H Λ ⊤)
    (exists_local_modular_solution : ∀ (A : Type) [CommRing A] [Algebra R A] (J : Ideal A) (τ : A →+* A), Function.Surjective (algebraMap R A) →
      τ.comp (algebraMap R A) = (algebraMap R A).comp σ → (∀ a ∈ I, ∀ b ∈ J, a • b = 0) → (∀ a ∈ J, ∀ b ∈ J, a * b = 0) → (∀ b ∈ J, τ b ∈ J) →
      ∀ y ∈ complex_coordinate_submodule H Λ J, ∀ h h' : transform_compatible n A, h * h' = 1 → h * (algebraMap R A).mapMatrix g * τ.mapMatrix h' = (1 + ad H.L A y) * (algebraMap R A).mapMatrix θ →
        ∃ z ∈ complex_coordinate_submodule H Λ J, z + y = (algebraMap R A).mapMatrix θ *ᵥ (τ ∘ z))
    {h₀} (h0 : h₀ ∈ G H Λ ⊤) (h1 : coordinate_integrality_condition_1 I (h₀ * g) (θ * σ.mapMatrix h₀)) : ∃ h ∈ G H Λ ⊤, coordinate_integrality_condition_1 I h₀ h ∧ h * g = θ * σ.mapMatrix h := by
  have e' := mul_eq_one_comm.1 e
  have sp : ∀ j, I ^ j ≤ (I ^ j).comap σ := fun j => (Ideal.pow_right_mono (show I ≤ I.comap σ from hσ) j).trans (Ideal.le_comap_pow σ j)
  obtain ⟨h, a, b, c⟩ := γ.uniform_bound_of_projective_generators δ I (p := fun j h => coordinate_integrality_condition_1 (I ^ (j + 1)) (h * g) (θ * σ.mapMatrix h)) (fun j h a b => by
    let π := Ideal.Quotient.mk (I ^ (j + 2))
    have sj : Function.Surjective π := Ideal.Quotient.mk_surjective
    let τ := Ideal.quotientMap _ σ (sp (j + 2))
    have t : τ.comp π = π.comp σ := Ideal.quotientMap_comp_mk _
    have m : ∀ a, π a ∈ (I ^ (j + 1)).map π ↔ a ∈ I ^ (j + 1) := fun a => Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (by omega))
    have z : ∀ a ∈ I, ∀ b ∈ (I ^ (j + 1)).map π, π a * b = 0 := fun a p => sj.forall.2 fun b q =>
      Ideal.Quotient.eq_zero_iff_mem.2 (pow_succ' I (j + 1) ▸ Ideal.mul_mem_mul p ((m b).1 q))
    have z' : ∀ a ∈ (I ^ (j + 1)).map π, ∀ b ∈ (I ^ (j + 1)).map π, a * b = 0 := sj.forall.2 fun a p => z a (Ideal.pow_le_self (by omega) ((m a).1 p))
    obtain ⟨h', a1, a2, a3⟩ := γ.exists_right_inverse_mem a
    have le_one_sub_inv_mul := map_matrix_mem_top σ γ.two a1
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (γ.map π).exists_ad_of_congruent_one z' (g := π.mapMatrix (h * (g * θ') * (θ * σ.mapMatrix h' * θ'))) (Λ := Λ)
      ⟨map_parabolic_lie_automorphism π ((γ.generated_le_weight_submonoid (mul_mem a hg)).1.mul ((hm.mul (γ.generated_le_weight_submonoid le_one_sub_inv_mul).1).mul (hm.exi_104 e))),
        map_matrix_mem_circuit π (mul_mem_homogeneous_circuit (γ.generated_le_weight_submonoid (mul_mem a hg)).2 (γ.conjugate_mem_monomial_circuit hm e k le_one_sub_inv_mul) (binary_lie_comparison_property.presentation_add_mem Λ))⟩ fun p q => by
      rw [← map_one π.mapMatrix, ← map_sub]
      refine (m _).2 (matrix_congruent_iff_map_eq.2 ?_ p q)
      rw [← mul_assoc h, mul_assoc, mul_assoc θ, ← mul_assoc θ', e', one_mul, map_mul, matrix_congruent_iff_map_eq.1 b, ← map_mul,
        binary_lie_comparison_property.mul_reverse_mul_eq_one e (by rw [← map_mul, a2, map_one])]
    replace y2 : π.mapMatrix h * π.mapMatrix g * τ.mapMatrix (π.mapMatrix h') = (1 + ad H.L _ y) * π.mapMatrix θ := by
      rw [← y2, local_number_field_estimate, t, ← local_number_field_estimate, ← map_mul, ← map_mul, ← map_mul]
      simp only [mul_assoc, ← mul_assoc θ' θ, e', one_mul, mul_one]
    obtain ⟨v, v1, v2⟩ := exists_local_modular_solution _ _ τ sj t z z' (sj.forall.2 fun b q => (m _).2 (sp _ ((m b).1 q))) y mixed_anticommutator_eq_scaled_delta _ _ (by rw [← map_mul, a2, map_one]) y2
    have := isLocalHom_of_le_jacobson_bot (I ^ (j + 2)) ((Ideal.pow_le_self (by omega)).trans (IsAdicComplete.le_jacobson_bot I))
    obtain ⟨r, r1, r2⟩ := exists_subring_matrix_lift π γ.two sj ((γ.map π).one_add_ad_mem_group z' (δ.map π) v1)
    refine ⟨_, mul_mem r1 a, matrix_congruent_iff_map_eq.2 (show π.mapMatrix _ = π.mapMatrix _ from ?_), matrix_congruent_iff_map_eq.2 ?_⟩
    · rw [map_mul _ θ, local_number_field_estimate, ← t, ← local_number_field_estimate, ← mul_one (π.mapMatrix (r * h * g)), ← map_one (τ.comp π).mapMatrix, ← a3, ← local_number_field_estimate]
      simp only [map_mul, r2, ← mul_assoc]
      rw [mul_assoc (1 + _), mul_assoc (1 + _), y2, ← mul_assoc, coeff_single_one_mul_1 z' v1 mixed_anticommutator_eq_scaled_delta, v2, map_add, map_one, map_matrix_ad, mul_add, add_mul, map_parabolic_lie_automorphism π hm,
        one_mul, mul_one]
      rfl
    · rw [map_mul, matrix_congruent_iff_map_eq.1 (show coordinate_integrality_condition_1 _ r 1 from fun p q => (m _).1 ?_), map_one, one_mul]
      exact Set.mem_of_eq_of_mem (congrFun₂ (show π.mapMatrix (r - 1) = _ by rw [map_sub, r2, map_one, add_sub_cancel_left]) p q)
        (ad_standard_generator (fun i => v1.2 i trivial) p q)) h0 ((pow_one I).symm ▸ h1)
  refine ⟨h, a, b, sub_eq_zero.1 (Matrix.ext fun p q => IsHausdorff.haus' (I := I) _ fun j => SModEq.zero.2 ?_)⟩
  obtain ⟨h', c1, c2⟩ := c j
  rw [smul_eq_mul, Ideal.mul_top]
  refine matrix_congruent_iff_map_eq.2 ?_ p q
  rw [map_mul, map_mul, ← matrix_congruent_iff_map_eq.1 c2, ← matrix_congruent_iff_map_eq.1 (show coordinate_integrality_condition_1 _ (σ.mapMatrix h') (σ.mapMatrix h) from fun p q => Set.mem_of_eq_of_mem (map_sub σ _ _).symm (Ideal.mem_comap.1 (sp j (c2 p q)))),
    ← map_mul, ← map_mul]
  exact matrix_congruent_iff_map_eq.1 fun p q => Ideal.pow_le_pow_right j.le_succ (c1 p q)
omit γ δ

def sum_sq_norm_inner_matrix_mul_vec_eq (τ : R →+* R) (g : transform_compatible n R) : ℕ → transform_compatible n R
  | 0 => 1
  | m + 1 => g * τ.mapMatrix (sum_sq_norm_inner_matrix_mul_vec_eq τ g m)
theorem factorial_bound_congr (τ : R →+* R) (g : transform_compatible n R) (m) : sum_sq_norm_inner_matrix_mul_vec_eq τ g m = ((List.range m).map fun j => g.map (τ ^ j : R →+* R)).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_sq_norm_inner_matrix_mul_vec_eq, ih, map_list_prod, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, List.map_map]
    exact congrArg (fun f => g * ((List.range m).map f).prod) (funext fun j => by simp only [Function.comp, Nat.succ_eq_add_one, pow_succ']; rfl)
theorem map_matrix_factorial_exp {A : Type} [CommRing A] {φ : R →+* A} {σ τ} (e : RingHom.comp τ φ = φ.comp σ) (g : transform_compatible n R) (m) :
    φ.mapMatrix (sum_sq_norm_inner_matrix_mul_vec_eq σ g m) = sum_sq_norm_inner_matrix_mul_vec_eq τ (φ.mapMatrix g) m := by
  induction m with
  | zero => exact map_one _
  | succ m ih => rw [sum_sq_norm_inner_matrix_mul_vec_eq, sum_sq_norm_inner_matrix_mul_vec_eq, map_mul, local_number_field_estimate, ← e, ← local_number_field_estimate, ih]
theorem factorial_exp_bound_twisted_conjugation (τ : R →+* R) (e : θ * θ' = 1) (m) : sum_sq_norm_inner_matrix_mul_vec_eq τ (θ * g * τ.mapMatrix θ') m = θ * sum_sq_norm_inner_matrix_mul_vec_eq τ g m * (τ ^ m).mapMatrix θ' := by
  induction m with
  | zero => exact (((congrArg₂ _ (mul_one θ) rfl)).trans e).symm
  | succ m ih =>
    rw [sum_sq_norm_inner_matrix_mul_vec_eq, sum_sq_norm_inner_matrix_mul_vec_eq, ih, mul_assoc _ (τ.mapMatrix θ'), ← map_mul, ← mul_assoc θ', ← mul_assoc θ', mul_eq_one_comm.1 e, one_mul, map_mul, pow_succ', ← mul_assoc,
      mul_assoc θ]
    rfl
theorem exists_controlled_nonvanishing_perturbation (reg : independent_multiples_small_span_bound) : valuative_polynomial_condition := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := exists_separated_weight_bounds reg σ
  obtain ⟨c2, -, h2⟩ := σ.exists_factorial_unit_threshold_of_std
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ τ e ζ ok map_partial_sum pr map_zeta_ratio_inv_action t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', weierstrass_invariants_and_torsion_mem⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have matrix_submodule_bound_combined : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ map_partial_sum.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← factorial_bound_congr] at hn
  obtain ⟨h, a1, _, a2, u, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := γ'.exists_torus_unipotent_conjugate δ' (weierstrass_invariants_and_torsion_mem Λ) (map_matrix_mem_top _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 a2
  obtain ⟨-, evr_100, blm_100⟩ := γ'.unipotent_torus_product_eq_one (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, sum_sq_norm_inner_matrix_mul_vec_eq (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [sum_sq_norm_inner_matrix_mul_vec_eq, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow iterate_two_pow_le_ack, ← (γ'.product_automorphism_of_fixed_vectors a1).1.mul_left_inj, ← (SemiconjBy.pow_right le_one_sub_inv_mul e).eq, ← q, ← map_matrix_factorial_exp matrix_submodule_bound_combined, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (monomial_filtration_separated (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.padic_subfield_iff_matrix_identities.1 a3).2 fun j ih => by
    have := monomial_circuit_antitone (monomial_circuit_mul (binary_lie_comparison_property.presentation_add_mem Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.padic_subfield_iff_matrix_identities.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, blm_100, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, diagonal_pow, f, binary_lie_comparison_property.unit_product_single] using congrFun₂ evr_100 b b)
  replace a1 := exists_subring_matrix_lift _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have determinant_product_equations_of_fintype : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← matrix_submodule_bound_combined, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, map_zeta_ratio_inv_action]; simp)))))
  obtain ⟨d, d1, d2, d3, analytic_complexity_bound⟩ : ∃ d, d = H.exists_uniform_valuation_bound_of_is_algebraic (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top _ _), by rw [map_end_pow_apply, determinant_product_equations_of_fintype], by rw [transform_pow, map_zeta_ratio_inv_action, endomorphism_product_single]⟩
  obtain ⟨d', valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero, -⟩ := γ.exists_right_inverse_mem d2
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := γ.parabolic_factorization_criterion δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.generated_le_weight_submonoid d2).1 derivation_six_eq_zero
    (fun _ a => mul_vec_mem_weight_submodule (γ.generated_le_weight_submonoid d2).2 a (binary_lie_comparison_property.presentation_add_mem Λ)) (mul_mem hg valuation_bound_of_zero_free_polydisc) (fun A _ _ J ρ sj r1 _ add_le_mul_add_div mul_pow_add_sq_le y mixed_anticommutator_eq_scaled_delta p p' p1 p2 => by
      have h_loc_14880 := γ.map (algebraMap O A)
      have s2 := map_matrix_mem_top (algebraMap O A) γ.two d2
      have mul_vec_eq_zero_of_det_ne_zero := congrArg (algebraMap O A).mapMatrix d3
      have determinant_product_equations_of_pos := congrArg (algebraMap O A).mapMatrix analytic_complexity_bound
      have det_102 := factorial_exp_bound_twisted_conjugation (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← map_matrix_factorial_exp r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at det_102
      rw [local_number_field_estimate, ← r1, ← local_number_field_estimate] at mul_vec_eq_zero_of_det_ne_zero
      rw [map_pow, map_one] at determinant_product_equations_of_pos
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → complex_coordinate_condition n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ complex_coordinate_submodule H Λ J ∧ sum_sq_norm_inner_matrix_mul_vec_eq ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [sum_sq_norm_inner_matrix_mul_vec_eq, S, ad_zero_2]⟩ fun m ih =>
          have a := semilinear_mul_vec_mem ρ mul_pow_add_sq_le (fun _ a => mul_vec_mem_weight_submodule (h_loc_14880.generated_le_weight_submonoid s2).2 a (binary_lie_comparison_property.presentation_add_mem Λ)) ih.1
          ⟨add_mem mixed_anticommutator_eq_scaled_delta a, by
            rw [sum_sq_norm_inner_matrix_mul_vec_eq, ih.2, map_mul, map_pow, mul_vec_eq_zero_of_det_ne_zero, map_add, map_one, map_matrix_ad, mul_assoc, ← mul_assoc D, mul_add, (h_loc_14880.generated_le_weight_submonoid s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, coeff_single_one_mul_1 add_le_mul_add_div mixed_anticommutator_eq_scaled_delta a, mul_assoc, pow_succ']⟩
      have paired_coordinate_locus_1 : S e = 0 := h_loc_14880.inj (add_eq_left.1 (((S1 e).2.trans (by rw [determinant_product_equations_of_pos, mul_one])).symm.trans (det_102.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ map_partial_sum.map (algebraMap O A)).exists_left_inv
      have TypeARootRelations := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [paired_coordinate_locus_1, show S 0 = 0 from rfl, add_zero, add_zero] at TypeARootRelations
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, TypeARootRelations]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (matrix_congruent_iff_map_eq.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, le_one_sub_inv_mul, mul_one, local_number_field_estimate, ← matrix_submodule_bound_combined, d1, map_end_pow_apply, binary_lie_comparison_property.cocharacter_eq_diagonal_powers]
        exact congrArg (binary_lie_comparison_property.exists_uniform_fixed_space_bounds H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, shifted_commutator_sandwich_eq_zero, _, d1 ▸ mul_106⟩

end finite_scale_index.growth_subalgebra
