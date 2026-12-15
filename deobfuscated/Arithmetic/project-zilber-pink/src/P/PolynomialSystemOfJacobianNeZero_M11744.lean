import P.SumSqNormInnerMatrixMulVecEq_M76673
import P.ConeConditionOfPrimeWindows_M34768
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing MvPolynomial finite_scale_index.E.NoetherianIntegrality
variable {Λ : IntegralLieBracketBasis l} {k : Type} [Field k] {g g' θ θ' : transform_compatible n k}

def ev (c : k →+* R) (P : transform_compatible n R) : MvPolynomial (Fin n × Fin n) k →+* R := eval₂Hom c fun i => P i.1 i.2
theorem eval_frobenius_scaling {A : Type} [CommRing A] (φ : R →+* A) (c : k →+* R) (P : transform_compatible n R) (f) : φ (ev c P f) = ev (φ.comp c) (φ.mapMatrix P) f :=
  map_eval₂Hom _ _ φ f
theorem ev_variable (g : transform_compatible n k) : (ev (.id k) g).mapMatrix (of fun i j => X (i, j)) = g := by ext; simp [ev]
theorem ev_const (g h : transform_compatible n k) : (ev (.id k) g).mapMatrix ((C : k →+* _).mapMatrix h) = h := by ext; simp [ev]
theorem zero_locus_specialization_criterion [IsAlgClosed k] {S : Submonoid (transform_compatible n k)} (exists_uniform_adjoint_residual_bound : S ≤ compatible_presentation_maps S) (𝔭 : Ideal (MvPolynomial (Fin n × Fin n) k)) [𝔭.IsPrime]
    (hS : ∀ A, A ∈ S ↔ ∀ f ∈ 𝔭, ev (.id k) A f = 0) {q : ℕ} (hq : 2 ≤ q) (e : θ * θ' = 1) (hF : ∀ g ∈ S, θ * g.map (· ^ q) * θ' ∈ S)
    (hg : g ∈ S) : ∃ h ∈ S, h * g = θ * h.map (· ^ q) * θ' := by
  let π := Ideal.Quotient.mkₐ k 𝔭
  let c := algebraMap k (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭)
  let x : transform_compatible n (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) := of fun i j => π (X (i, j))
  have e1 : ∀ (χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k) (y : transform_compatible n _) f, ev (.id k) (χ.toRingHom.mapMatrix y) f = χ (ev c y f) := fun χ y f =>
    ((eval_frobenius_scaling χ.toRingHom c y f).trans (by rw [show χ.toRingHom.comp c = .id k from RingHom.ext χ.commutes])).symm
  have pt : ∀ χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k, χ.toRingHom.mapMatrix x ∈ S := fun χ => (hS _).2 fun f hf => (e1 χ x f).trans
    ((congrArg χ ((DFunLike.congr_fun (aeval_unique π).symm f).trans (Ideal.Quotient.eq_zero_iff_mem.2 hf))).trans (map_zero χ))
  have hd : IsUnit x.det := by_contra fun e => by
    obtain ⟨Q, has_maximal_galois_displacement, weighted_value_condition⟩ := exists_max_ideal_of_mem_nonunits e
    obtain ⟨χ, hχ⟩ := cone_condition_of_prime_windows (k := k) Q has_maximal_galois_displacement
    exact (isUnit_det_of_right_inverse (exists_uniform_adjoint_residual_bound (pt χ)).choose_spec.2.1).ne_zero ((χ.toRingHom.map_det x).symm.trans ((hχ _).2 weighted_value_condition))
  obtain ⟨y, hy⟩ : ∃ y, x * y = c.mapMatrix θ * x.map (· ^ q) * c.mapMatrix θ' := ⟨_, mul_nonsing_inv_cancel_left x _ hd⟩
  have hχ : ∀ χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k, χ.toRingHom.mapMatrix x * χ.toRingHom.mapMatrix y = θ * (χ.toRingHom.mapMatrix x).map (· ^ q) * θ' := fun χ => by
    rw [← map_mul, hy, map_mul, map_mul]
    exact congrArg₂ _ (congrArg₂ _ (Matrix.ext fun _ _ => χ.commutes _) (Matrix.ext fun i j => map_pow χ _ _)) (Matrix.ext fun _ _ => χ.commutes _)
  let φ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => y i.1 i.2) fun f hf => by
    refine Ideal.mem_bot.1 ((IsJacobsonRing.out inferInstance Ideal.isRadical_bot).le (Ideal.mem_sInf.2 fun {Q} hQ => ?_))
    obtain ⟨χ, h1⟩ := cone_condition_of_prime_windows (k := k) Q hQ.2
    obtain ⟨r, r1, -, r2⟩ := exists_uniform_adjoint_residual_bound (pt χ)
    have := mul_mem r1 (hF _ (pt χ))
    rw [← hχ, ← mul_assoc, r2, one_mul] at this
    exact (h1 _).1 ((e1 χ y f).symm.trans ((hS _).1 this f hf))
  have hφ : ∀ i j, φ (x i j) = y i j := fun i j => aeval_X _ (i, j)
  have hx : x.map (· ^ q) = c.mapMatrix θ' * (x * (y * c.mapMatrix θ)) := by
    rw [← mul_assoc x, hy, mul_assoc, ← map_mul, ← mul_assoc, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 e, map_one, one_mul, mul_one]
  have hi : φ.toRingHom.IsIntegral := fun z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k 𝔭 z
    induction f using MvPolynomial.induction_on with
    | C c => exact ((φ.commutes c).trans (π.commutes c).symm) ▸ φ.toRingHom.isIntegralElem_map
    | add f g hf hg => rw [map_add]; exact hf.add _ hg
    | mul_X f i hf =>
      rw [map_mul]
      refine hf.mul _ (integral_of_linear_power_relations φ.toRingHom hq (fun j : Fin n × Fin n => x j.1 j.2)
        (fun a j => c (θ' j.1 a.1) * ∑ s, x a.2 s * c (θ s j.2)) (fun j => (congrFun₂ hx j.1 j.2).trans ?_) i)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, map_mul, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ, c, AlgHom.commutes,
        RingHom.mapMatrix_apply, map_apply, Finset.mul_sum _ _ (algebraMap k _ (θ' _ _)), ← Finset.mul_sum _ _ (x _ _)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, mul_left_comm]
  let ψ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => g i.1 i.2) ((hS _).1 hg)
  obtain ⟨Q, has_maximal_galois_displacement, weighted_value_condition⟩ := @Ideal.exists_ideal_over_maximal_of_isIntegral _ _ _ _ φ.toRingHom.toAlgebra
    (@Algebra.IsIntegral.mk _ _ _ _ φ.toRingHom.toAlgebra hi) (RingHom.ker ψ)
    (RingHom.ker_isMaximal_of_surjective ψ fun c => ⟨_, ψ.commutes c⟩) ((ker_eq_bot_of_integral_endomorphism _ hi).le.trans bot_le)
  obtain ⟨χ, h1⟩ := cone_condition_of_prime_windows (k := k) Q has_maximal_galois_displacement
  refine ⟨_, pt χ, (congrArg _ (Matrix.ext fun i j => Eq.symm ?_)).trans (hχ χ)⟩
  have h2 : χ (φ (x i j - algebraMap k _ (g i j))) = 0 := (h1 _).2 (weighted_value_condition.ge (RingHom.mem_ker.2 (by
    rw [map_sub, ψ.commutes, show ψ (x i j) = g i j from aeval_X _ (i, j)]
    exact sub_self _)))
  rwa [map_sub, map_sub, hφ, φ.commutes, χ.commutes, sub_eq_zero] at h2
theorem semilinear_action_on_residue_module {O M : Type} [CommRing O] [IsLocalRing O] [IsAlgClosed (ResidueField O)] [AddCommGroup M] [Module O M] [IsNoetherian O M]
    (φ : M →+ M) {q : ℕ} (hq : 2 ≤ q) (z : ∀ a ∈ maximalIdeal O, ∀ v : M, a • v = 0) (s : ∀ (a : O) v, φ (a • v) = a ^ q • φ v) (y : M) :
    ∃ v, v + y = φ v := by
  obtain ⟨r, hr⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› ⟨fun r => Submodule.span O ((fun i => φ^[i] y) '' (Finset.range r : Set ℕ)),
    fun a b e => Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.range_mono e)))⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' O).1 ((hr _ r.le_succ).ge (Submodule.subset_span ⟨r, by simp, rfl⟩))
  let b : ℕ → Polynomial O := fun i => i.rec (-1) fun i p => (p + Polynomial.C (c i) * Polynomial.X) ^ q
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root ((b r - Polynomial.X).map (residue O)) fun e => by
    have := congrArg Polynomial.natDegree (sub_eq_iff_eq_add'.1 ((Polynomial.map_sub _).symm.trans (Polynomial.eq_C_of_degree_eq_zero e)))
    rw [Polynomial.map_X, Polynomial.natDegree_X_add_C] at this
    cases r with
    | zero => simp [b] at this
    | succ r =>
      rw [Polynomial.map_pow, Polynomial.natDegree_pow] at this
      have := Nat.eq_one_of_mul_eq_one_right this; omega
  obtain ⟨t, rfl⟩ := residue_surjective t
  have h1 := z _ ((residue_eq_zero_iff _).1 ((Polynomial.eval_map_apply _ _).symm.trans ht)) (φ^[r] y)
  have h2 := (Finset.sum_range_succ (fun i => (b i).eval t • φ^[i] y) r).symm.trans (Finset.sum_range_succ' _ r)
  rw [Polynomial.eval_sub, Polynomial.eval_X, sub_smul, sub_eq_zero] at h1
  refine ⟨∑ i ∈ Finset.range r, ((b i).eval t + t * c i) • φ^[i] y, ?_⟩
  rw [map_sum]
  simp only [s]
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hc, ← h1, h2]
  simp [b, Function.iterate_succ_apply', mul_comm t, -Function.iterate_succ]
theorem Std.o153732 (σ : Std H) {a} (h : 0 < H.wt a ⬝ᵥ 1) : 0 ≤ H.wt a :=
  (σ.base.2 a).resolve_right fun c => h.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
variable (γ : SeparatedWeightHypotheses H k) (δ : SeparatedWeightBounds H k) (μ : ConvexEquivariantParametrization H k)
include γ δ μ
theorem SeparatedWeightHypotheses.conjugate_mem_group (hm : SurjectiveParabolicLieEndomorphism H.L θ) (e : θ * θ' = 1) (p : θ ∈ preserves_product_and_polynomial H k Λ) (p' : θ ∈ preserves_product_and_polynomial H k (Λ : Set _)ᶜ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ G H Λ ⊤ := by
  have e' := mul_eq_one_comm.1 e
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.exists_weight_subgroup_factorization μ (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) (hm.exi_104 e) e' p p'
  obtain ⟨u', mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := γ.exists_right_inverse_mem (mem_group_of_mem_valued_subfield u1)
  obtain ⟨v', v2, v3, le_mul_pow_succ_of_div_le⟩ := γ.exists_right_inverse_mem (mem_group_of_mem_valued_subfield v1)
  have e1 := binary_lie_comparison_property.mul_reverse_mul_eq_one (binary_lie_comparison_property.mul_reverse_mul_eq_one triple_sub_one_mul_eq_zero e') v3
  have e2 := mul_eq_one_comm.1 e1
  have valuation_specialization_of_integral_generator : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ preserves_product_and_polynomial H k Λ := fun a _ b => mul_vec_mem_weight_submodule (γ.generated_le_weight_submonoid a).2 b (binary_lie_comparison_property.presentation_add_mem Λ)
  have := mul_mem (mul_mem (mem_group_of_mem_valued_subfield v1) (mul_mem_group_of_weight_map δ ((γ.generated_le_weight_submonoid v2).1.mul (hm.mul (γ.generated_le_weight_submonoid mem_subfield_of_algebraic_sequence).1)) e2 (h.exi_104 e1) (exists_transformed_weight (h.exi_104 e1) e2) (fun b f => by
    obtain ⟨a, ha⟩ := binary_lie_comparison_property.exists_ne_zero_in_column e2 b
    exact not_not.1 (mt (h.exi_104 e1 a b) ha) ▸ by_contra fun z => ha (off_diagonal_corner_vanishing.1 (mul_mem (valuation_specialization_of_integral_generator v2) (mul_mem p (valuation_specialization_of_integral_generator mem_subfield_of_algebraic_sequence))) a b z f))
    (mul_mem (mul_mem (mem_group_of_mem_valued_subfield u1) hg) mem_subfield_of_algebraic_sequence))) v2
  simpa only [mul_assoc, ← mul_assoc v v', ← mul_assoc u' u, v3, u4, one_mul, mul_one] using this
theorem SeparatedWeightHypotheses.mem_top_of_lead_ne_zero (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (hs : g ∈ HomogeneousMonomialCircuit H k Λ) (h1 : lead H 1 g ≠ 0) (h2 : ∀ j, lead H (Pi.single j 1) g ≠ 0) :
    g ∈ G H Λ ⊤ := by
  obtain ⟨u, u1, v, v1, m, m1, rfl, dot_product_singleton_words⟩ := γ.exi_138 hm e hs (circuit_mem_of_equiv e hs) h1.isUnit
  obtain ⟨m', ad_cube_apply_eq_ad_apply⟩ := m1.1.exists_right_inv
  have number_field_polynomial_data_2 := mul_eq_one_comm.1 ad_cube_apply_eq_ad_apply
  have r := fun a b => binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) γ.exists_uniformization_lattice a b trivial
  obtain ⟨w, h⟩ := γ.compare_compatible_matrix_images μ m1.2 ad_cube_apply_eq_ad_apply (off_diagonal_corner_vanishing.2 fun a b p q => dot_product_singleton_words a b (by simpa [show H.wt b = 0 from q] using r a p))
    (γ.coordinate_eq_zero_of_single_mem_span (S' := {0}ᶜ) (SurjectiveParabolicLieEndomorphism.exi_104 m1.2 ad_cube_apply_eq_ad_apply) number_field_polynomial_data_2 (by simp) (off_diagonal_corner_vanishing.2 fun a b p q => dot_product_singleton_words a b (Ne.symm (by simpa [show H.wt a = 0 from not_not.1 p] using r b q))))
  have q : ∀ j b, 0 ≤ H.wt b j → 0 ≤ w (H.wt b) j := fun j b f => by_contra fun t => h2 j (by
    rw [leading_coeff_mul (Or.inr (mem_opposite_coefficient_loci (γ.unipotent_le_weight_submonoid (fun a _ c => show 0 ≤ H.wt a ⬝ᵥ Pi.single j 1 by simpa using γ.exists_uniformization_lattice.o153732 c.2 j) v1).2).2),
      leading_coeff_mul (Or.inl (mem_opposite_coefficient_loci (γ.unipotent_le_weight_submonoid (fun a z c => show 0 ≤ H.wt a ⬝ᵥ -Pi.single j 1 by
        simpa using (γ.exists_uniformization_lattice.base.2 a).resolve_left (fun s => (binary_lie_comparison_property.dot_one_pos_of_nonneg s z).not_gt (by simpa using c.2)) j) u1).2).1),
      show lead H _ m = 0 from det_eq_zero_of_column_eq_zero ⟨b, by simpa using f⟩ fun a => h a b fun s => t (by simpa [s] using a.2),
      mul_zero, zero_mul])
  have d := (γ.exists_uniformization_lattice.bracket_eq_zero_of_fixed_by_pow (exists_transformed_weight h ad_cube_apply_eq_ad_apply) (exists_transformed_weight (h.exi_104 ad_cube_apply_eq_ad_apply) number_field_polynomial_data_2) (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩; exact Finset.sum_nonneg fun j _ => by simpa using q j b (γ.exists_uniformization_lattice.o153732 f j))).2.2
  have tez_100 : ∀ j, w (Pi.single j 1) = Pi.single j 1 := fun j => by
    obtain ⟨b, hb⟩ := γ.exists_uniformization_lattice.base.1 j
    obtain ⟨a, ha⟩ := γ.exists_uniformization_lattice.neg_mem_weight_range ⟨b, hb⟩
    have z : ∀ i, i ≠ j → w (Pi.single j 1) i = 0 := fun i f =>
      le_antisymm (by simpa [ha] using q i a (by simp [ha, f])) (hb ▸ q i b (by simp [hb, f]))
    have := d (Pi.single j 1)
    rw [dotProduct, Finset.sum_eq_single j (fun i _ f => by simp [z i f]) (by simp)] at this
    exact funext fun i => (em (i = j)).elim (fun f => by simpa [f] using this) fun f => by simp [z i f, f]
  refine mul_mem (mul_mem (mem_group_of_mem_valued_subfield u1) (mem_group_of_mem_torus (δ.tor m1.2 ad_cube_apply_eq_ad_apply (fun a b f => h a b fun s => f (sub_eq_zero.2 (s.trans ?_))) fun _ => trivial))) (mem_group_of_mem_valued_subfield v1)
  rw [pi_eq_sum_univ' (H.wt b), map_sum]
  simp only [map_zsmul, tez_100]
theorem SeparatedWeightHypotheses.ofl_100 (h : ∀ f, (∀ a ∈ G H Λ ⊤, ev (.id k) a f = 0) → ev (.id k) g f = 0) : g ∈ G H Λ ⊤ := by
  have z : ∀ {M}, (∀ a ∈ G H Λ ⊤, (ev (.id k) a).mapMatrix M = (0 : transform_compatible n k)) → (ev (.id k) g).mapMatrix M = 0 := fun a =>
    Matrix.ext fun p q => h _ fun b c => congrFun₂ (a b c) p q
  have hm : SurjectiveParabolicLieEndomorphism H.L g := bounded_ratio_multiplier_of_joint_hypotheses fun i => sub_eq_zero.1 (by
    rw [← ev_variable g, ← map_matrix_ad_difference]; exact z fun a b => by rw [map_matrix_ad_difference, ev_variable, (γ.generated_le_weight_submonoid b).1, sub_self])
  have hs : g ∈ HomogeneousMonomialCircuit H k Λ := fun p q c => by simpa [ev] using h (X (p, q)) fun a b => by simpa [ev] using (γ.generated_le_weight_submonoid b).2 p q c
  obtain ⟨g', e⟩ : ∃ g', g' * g = 1 := ((isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one g.det (sub_eq_zero.1 (by
    have := h ((of fun i j => X (i, j)).det * (of fun i j => X (i, j)).det - 1)
    simp only [map_sub, map_mul, map_one, RingHom.map_det, ev_variable] at this
    refine this fun a b => sub_eq_zero.2 (γ.scaled_mul_mem_filtration.mul_right_cancel ?_)
    rw [one_mul, mul_right_comm, ← det_transpose a, ← det_mul, det_transpose, ← det_mul, (γ.generated_le_weight_submonoid b).1.scaled_mul_mem_filtration (γ.exists_right_inverse_mem b).choose_spec.2.1])))).exists_left_inv
  have e' := mul_eq_one_comm.1 e
  have := mt (h (lead H 1 ((C : k →+* _).mapMatrix g' * of fun i j => X (i, j)) *
    ∏ j, lead H (Pi.single j 1) ((C : k →+* _).mapMatrix g' * of fun i j => X (i, j))))
  simp only [map_mul, map_prod, lead_map, ev_variable, ev_const, e, measure_difference_le_transform, not_forall] at this
  obtain ⟨a, a1, a2⟩ := this (by simp)
  obtain ⟨a', a3, le_one_sub_inv_mul, -⟩ := γ.exists_right_inverse_mem a1
  obtain ⟨r, r1, r2, -⟩ := γ.exists_right_inverse_mem (γ.mem_top_of_lead_ne_zero δ μ ((hm.exi_104 e').mul (γ.generated_le_weight_submonoid a1).1) (binary_lie_comparison_property.mul_reverse_mul_eq_one e le_one_sub_inv_mul) (mul_mem_homogeneous_circuit (circuit_mem_of_equiv e' hs) (γ.generated_le_weight_submonoid a1).2 (binary_lie_comparison_property.presentation_add_mem Λ))
    (left_ne_zero_of_mul a2) fun j => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul a2) j (Finset.mem_univ j))
  exact right_inv_eq_right_inv (mul_assoc g' a r ▸ r2) e ▸ mul_mem a1 r1
omit δ μ in
theorem SeparatedWeightHypotheses.pol_102 [IsAlgClosed k] : (⨅ a ∈ G H Λ (⊤ : Subring k), RingHom.ker (ev (.id k) a)).IsPrime := by
  refine ⟨fun e => RingHom.ker_ne_top _ (top_le_iff.1 (e.ge.trans (iInf₂_le 1 (one_mem _)))), fun {f f'} h => by_contra fun z => ?_⟩
  simp only [Ideal.mem_iInf, RingHom.mem_ker, not_or, not_forall] at h z
  obtain ⟨⟨a, a1, a2⟩, b, evr_100, blm_100⟩ := z
  obtain ⟨a', a3, -, le_one_sub_inv_mul⟩ := γ.exists_right_inverse_mem a1
  obtain ⟨F, _, ι, O, B, j, c, s, -, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := exists_uniform_polynomial_constant k
  obtain ⟨p, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := unit_criterion_of_two_specializations c (PowerSeries.constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [projection_eq_of_bracket_eq_zero]) transpose_mul_form_eq_form_mul closed_pair_orbit_bound γ.two (mul_mem evr_100 a3)
  have i := IsFractionRing.injective B (FractionRing B)
  have n0 : ev ((algebraMap B (FractionRing B)).comp c) ((algebraMap B _).mapMatrix (p * c.mapMatrix a)) (f * f') ≠ 0 := by
    rw [← eval_frobenius_scaling, map_ne_zero_iff _ i, map_mul]
    refine mul_ne_zero (fun z => a2 ?_) fun z => blm_100 ((((residue O).comp j).comp c).injective ?_)
    · have := congrArg (PowerSeries.constantCoeff.comp B.subtype) z
      rwa [eval_frobenius_scaling, map_mul, definable_formula_exists_arrays, one_mul, local_number_field_estimate, RingHom.comp_assoc, p2, PowerSeries.constantCoeff_comp_C, map_zero] at this
    · have := congrArg ((residue O).comp j) z
      rw [eval_frobenius_scaling, map_mul, eva_104, local_number_field_estimate, ← map_mul, mul_assoc, le_one_sub_inv_mul, mul_one, map_zero] at this
      rwa [eval_frobenius_scaling, map_zero]
  obtain ⟨w, hw⟩ := n0.isUnit.exists_right_inv
  obtain ⟨A, c', χ, e1, e2, tez_100, g, g1, g2⟩ := spec ((algebraMap B (FractionRing B)).comp c) γ.two
    (map_matrix_mem_top (algebraMap B _) (γ.map c).two (mul_mem bracket_quadratic_form_le (map_matrix_mem_top c γ.two a1))) w
  rw [g2, ← e1, ← eval_frobenius_scaling] at hw
  have := congrArg χ (Subtype.ext hw : ev c' g (f * f') * ⟨w, tez_100⟩ = 1)
  rw [map_mul χ, eval_frobenius_scaling, e2, h _ (map_matrix_mem_top χ (γ.map c').two g1), zero_mul, map_one] at this
  exact zero_ne_one this
omit γ δ μ
theorem number_field_valuation_bound_holds_1 : polynomial_valuation_condition_9 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.exists_factorial_unit_threshold_of_std
  obtain ⟨c2, h2⟩ := exists_parametrization_ker_eq_prime (H := H)
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut block_diagonal_adjoint g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have valuation_specialization_of_integral_generator : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ preserves_product_and_polynomial H A Λ ∧ φ.mapMatrix θ ∈ preserves_product_and_polynomial H A (Λ : Set _)ᶜ := fun φ =>
    ⟨off_diagonal_corner_vanishing.2 fun a b p q => (congrArg φ (by_contra fun z => p ((block_diagonal_adjoint a b z).2 q))).trans (map_zero φ),
      off_diagonal_corner_vanishing.2 fun a b p q => (congrArg φ (by_contra fun z => q ((block_diagonal_adjoint a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : transform_compatible n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.pol_102 (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := zero_locus_specialization_criterion γ'.exists_right_inverse_mem (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.ofl_100 (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := exists_subring_matrix_lift (residue O) γ.two residue_surjective b
      exact γ'.conjugate_mem_group (δ.map (residue O)) μ (map_parabolic_lie_automorphism (residue O) aut.2) e1 (valuation_specialization_of_integral_generator (residue O)).1 (valuation_specialization_of_integral_generator (residue O)).2
        (by rw [fr]; exact map_matrix_mem_top _ γ.two (map_matrix_mem_top τ γ.two c))) (map_matrix_mem_top (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := exists_subring_matrix_lift (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.parabolic_factorization_criterion δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (valuation_specialization_of_integral_generator (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ determinant_product_equations_of_pos y mixed_anticommutator_eq_scaled_delta _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (complex_coordinate_submodule H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (complex_coordinate_submodule H Λ J).restrictScalars O →+ (complex_coordinate_submodule H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, semilinear_mul_vec_mem ρ determinant_product_equations_of_pos (valuation_specialization_of_integral_generator (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, wed_100⟩ := semilinear_action_on_residue_module f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, mixed_anticommutator_eq_scaled_delta⟩
      exact ⟨v, v.2, (congrArg Subtype.val wed_100).trans (hf v)⟩) a3 (matrix_congruent_iff_map_eq.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩

end finite_scale_index.growth_subalgebra
