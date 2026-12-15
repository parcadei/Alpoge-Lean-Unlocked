module
public import P.ExistsIntegrallyClosedPolynomialQuotie_M05803

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

open MvPolynomial

variable {τ : Type*}

private noncomputable def weighted_homogenization_1 (W : τ → ℕ) :
    MvPolynomial τ ℚ →ₐ[ℚ] Polynomial (MvPolynomial τ ℚ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ W i

private lemma weighted_expansion_monomial (W : τ → ℕ) (μ : τ →₀ ℕ) (a : ℚ) :
    weighted_homogenization_1 W (monomial μ a) =
      Polynomial.C (monomial μ a) * Polynomial.X ^ Finsupp.weight W μ := by
  rw [weighted_homogenization_1, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, Polynomial.algebraMap_apply, algebraMap_eq,
    smul_eq_mul, mul_comm (W _)]
  ring

private lemma coeff_eq_weighted_component (W : τ → ℕ) (P : MvPolynomial τ ℚ) (m : ℕ) :
    (weighted_homogenization_1 W P).coeff m = weightedHomogeneousComponent W m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [weighted_expansion_monomial, Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial W μ a rfl)]
  | add P Q hP hQ => simp [hP, hQ]

private lemma weighted_series_of_homogeneous (W : τ → ℕ) {F : MvPolynomial τ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous W n) :
    weighted_homogenization_1 W F = Polynomial.C F * Polynomial.X ^ n := by
  ext1 m
  rw [coeff_eq_weighted_component, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact h ▸ hF.weightedHomogeneousComponent_same
  · exact hF.weightedHomogeneousComponent_ne m h

private lemma weighted_expansion_eval_one (W : τ → ℕ) (P : MvPolynomial τ ℚ) :
    (weighted_homogenization_1 W P).eval 1 = P := by
  have : (Polynomial.evalRingHom 1).comp (weighted_homogenization_1 W).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a => by simp [weighted_homogenization_1]) (fun i => by simp [weighted_homogenization_1])
  exact DFunLike.congr_fun this P

section Twist

variable {σ : Type} (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ))

private noncomputable abbrev adjoin_root_to_fraction_ring :
    MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)

private lemma adjoin_root_eq_zero_iff (P : MvPolynomial σ ℚ) : adjoin_root_to_fraction_ring 𝔭 P = 0 ↔ P ∈ 𝔭 := by
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hhom

private noncomputable def quotient_polynomial_hom :
    (MvPolynomial σ ℚ ⧸ 𝔭) →+* Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  Ideal.Quotient.lift 𝔭 ((Polynomial.mapRingHom (adjoin_root_to_fraction_ring 𝔭)).comp (weighted_homogenization_1 w).toRingHom)
    fun P hP => by
      ext1 m
      simp [Polynomial.coeff_map, coeff_eq_weighted_component,
        (adjoin_root_eq_zero_iff 𝔭 _).mpr (hhom P hP m)]

private lemma quotient_eval_eq_map (P : MvPolynomial σ ℚ) :
    quotient_polynomial_hom w 𝔭 hhom (Ideal.Quotient.mk 𝔭 P) = (weighted_homogenization_1 w P).map (adjoin_root_to_fraction_ring 𝔭) :=
  rfl

private lemma weighted_quotient_map_injective : Function.Injective (quotient_polynomial_hom w 𝔭 hhom) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := congr_arg (Polynomial.eval 1) hx
  rw [quotient_eval_eq_map, Polynomial.eval_map, Polynomial.eval₂_at_one, weighted_expansion_eval_one,
    Polynomial.eval_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((adjoin_root_eq_zero_iff 𝔭 P).mp this)

variable [𝔭.IsPrime]

private noncomputable def constant_fraction_embedding : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+*
    FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (quotient_polynomial_hom w 𝔭 hhom))
    ((IsFractionRing.injective _ _).comp (weighted_quotient_map_injective w 𝔭 hhom))

private lemma extension_map_algebra_map (x : MvPolynomial σ ℚ ⧸ 𝔭) :
    constant_fraction_embedding w 𝔭 hhom (algebraMap _ _ x) = algebraMap _ _ (quotient_polynomial_hom w 𝔭 hhom x) :=
  IsFractionRing.lift_algebraMap _ x

private lemma map_monomial_fraction {F : MvPolynomial σ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous w n) :
    constant_fraction_embedding w 𝔭 hhom (adjoin_root_to_fraction_ring 𝔭 F) =
      algebraMap _ _ (Polynomial.C (adjoin_root_to_fraction_ring 𝔭 F) * Polynomial.X ^ n) := by
  rw [RingHom.comp_apply, extension_map_algebra_map, quotient_eval_eq_map,
    weighted_series_of_homogeneous w hF, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  rfl

end Twist

section Weights

variable {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)} [𝔭.IsPrime]

private lemma integral_homogeneous_fraction_relation
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (h_arg_3361 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (adjoin_root_to_fraction_ring 𝔭 s / adjoin_root_to_fraction_ring 𝔭 h))
    (h_arg_7775 : adjoin_root_to_fraction_ring 𝔭 s ≠ 0) : d ≤ m := by
  set G := constant_fraction_embedding w 𝔭 hhom
  have hcomp : (algebraMap _ _).comp (quotient_polynomial_hom w 𝔭 hhom) = G.comp (algebraMap _ _) :=
    RingHom.ext fun x => (extension_map_algebra_map w 𝔭 hhom x).symm
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.map_of_comp_eq _ G hcomp)
  have log_height_linear_family : adjoin_root_to_fraction_ring 𝔭 h ≠ 0 := fun h0 => h_arg_3361 ((adjoin_root_eq_zero_iff 𝔭 h).mp h0)
  have has_matrix_derivative_at_ratio : Polynomial.C (adjoin_root_to_fraction_ring 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr log_height_linear_family) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, map_monomial_fraction w 𝔭 hhom hs,
    map_monomial_fraction w 𝔭 hhom hh,
    eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr has_matrix_derivative_at_ratio), ← map_mul] at hz
  have hdvd : Polynomial.X ^ d ∣ Polynomial.C (adjoin_root_to_fraction_ring 𝔭 s) * Polynomial.X ^ m :=
    ⟨z * Polynomial.C (adjoin_root_to_fraction_ring 𝔭 h), by
      rw [← IsFractionRing.injective _ _ hz]
      ring⟩
  by_contra hlt
  have := Polynomial.X_pow_dvd_iff.mp hdvd m (not_le.mp hlt)
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
  exact h_arg_7775 this

private lemma integral_homogeneous_fraction_degree
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (h_arg_3361 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (adjoin_root_to_fraction_ring 𝔭 s / adjoin_root_to_fraction_ring 𝔭 h)) :
    constant_fraction_embedding w 𝔭 hhom (adjoin_root_to_fraction_ring 𝔭 s / adjoin_root_to_fraction_ring 𝔭 h) = algebraMap _ _
      (Polynomial.C (adjoin_root_to_fraction_ring 𝔭 s / adjoin_root_to_fraction_ring 𝔭 h) * Polynomial.X ^ (m - d)) := by
  by_cases h_arg_7775 : adjoin_root_to_fraction_ring 𝔭 s = 0
  · simp [h_arg_7775]
  have log_height_linear_family : adjoin_root_to_fraction_ring 𝔭 h ≠ 0 := fun h0 => h_arg_3361 ((adjoin_root_eq_zero_iff 𝔭 h).mp h0)
  have has_matrix_derivative_at_ratio : Polynomial.C (adjoin_root_to_fraction_ring 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr log_height_linear_family) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, map_monomial_fraction w 𝔭 hhom hs,
    map_monomial_fraction w 𝔭 hhom hh,
    div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr has_matrix_derivative_at_ratio), ← map_mul]
  congr 1
  rw [mul_mul_mul_comm, ← Polynomial.C_mul, div_mul_cancel₀ _ log_height_linear_family, ← pow_add,
    Nat.sub_add_cancel (integral_homogeneous_fraction_relation hhom hs hh h_arg_3361 hint h_arg_7775)]

end Weights

private lemma weighted_expansion_compatibility_of_injective {τ A B : Type*} [CommRing A] [CommRing B] (W : τ → ℕ)
    (f : MvPolynomial τ ℚ →+* A) (G : A →+* B) (ι : Polynomial A →+* B)
    (hι : Function.Injective ι)
    (hG : G.comp f = ι.comp ((Polynomial.mapRingHom f).comp (weighted_homogenization_1 W).toRingHom))
    {P : MvPolynomial τ ℚ} (hP : f P = 0) (m : ℕ) :
    f (weightedHomogeneousComponent W m P) = 0 := by
  have h_loc_7162 := DFunLike.congr_fun hG P
  simp only [RingHom.comp_apply, hP, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at h_loc_7162
  have : (weighted_homogenization_1 W P).map f = 0 := hι (by rw [← h_loc_7162, map_zero])
  rw [← coeff_eq_weighted_component, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

section Presentation

variable {σ η : Type} (𝔭 : Ideal (MvPolynomial σ ℚ))
  (local_sq_error_cutoff_estimate : η → integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))

private noncomputable def bounded_frame_of_valuation_eq : MvPolynomial (σ ⊕ η) ℚ →+*
    integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  eval₂Hom ((algebraMap _ _).comp ((Ideal.Quotient.mk 𝔭).comp C))
    (Sum.elim (fun i => algebraMap _ _ (Ideal.Quotient.mk 𝔭 (X i))) local_sq_error_cutoff_estimate)

private lemma eval_rename_inl_eq_quotient_map (P : MvPolynomial σ ℚ) :
    bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate (rename Sum.inl P) = algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, bounded_frame_of_valuation_eq, eval₂Hom_C, RingHom.comp_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, rename_X, map_mul, map_mul]
    simp only [bounded_frame_of_valuation_eq, eval₂Hom_X', Sum.elim_inl]

private lemma fraction_evaluation_constant (a : ℚ) :
    (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate (C a) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = adjoin_root_to_fraction_ring 𝔭 (C a) := by
  rw [← rename_C Sum.inl, eval_rename_inl_eq_quotient_map, Subalgebra.coe_algebraMap]
  rfl

private lemma fraction_evaluation_left_variable (i : σ) :
    (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate (X (Sum.inl i)) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) =
      adjoin_root_to_fraction_ring 𝔭 (X i) := by
  rw [← rename_X Sum.inl, eval_rename_inl_eq_quotient_map, Subalgebra.coe_algebraMap]
  rfl

private lemma residue_eval_variable_right (y : η) : bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate (X (Sum.inr y)) = local_sq_error_cutoff_estimate y := by
  simp only [bounded_frame_of_valuation_eq, eval₂Hom_X', Sum.elim_inr]

private lemma comap_fraction_evaluation_ker :
    (RingHom.ker (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate)).comap (rename Sum.inl) = 𝔭 := by
  ext P
  rw [Ideal.mem_comap, RingHom.mem_ker, eval_rename_inl_eq_quotient_map, ← ZeroMemClass.coe_eq_zero,
    Subalgebra.coe_algebraMap]
  exact adjoin_root_eq_zero_iff 𝔭 P

private lemma right_variable_relation_mem_ker (y : η) :
    ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ RingHom.ker (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate) := by
  obtain ⟨p, projection_intertwines_matrix, hpe⟩ := (local_sq_error_cutoff_estimate y).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective Ideal.Quotient.mk_surjective p) projection_intertwines_matrix
  refine ⟨q, hqm, ?_⟩
  have hcomp : (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate).comp (rename Sum.inl).toRingHom =
      (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭) := RingHom.ext (eval_rename_inl_eq_quotient_map 𝔭 local_sq_error_cutoff_estimate)
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hq,
    residue_eval_variable_right, ← Polynomial.aeval_def, ← ZeroMemClass.coe_eq_zero,
    Polynomial.aeval_subalgebra_coe]
  exact hpe

private lemma cleared_fraction_relation_mem_ker [𝔭.IsPrime] {y : η} {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭)
    (hy : (local_sq_error_cutoff_estimate y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = adjoin_root_to_fraction_ring 𝔭 P / adjoin_root_to_fraction_ring 𝔭 Q) :
    X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ RingHom.ker (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate) := by
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero, map_sub, map_mul, residue_eval_variable_right,
    eval_rename_inl_eq_quotient_map, eval_rename_inl_eq_quotient_map, AddSubgroupClass.coe_sub,
    MulMemClass.coe_mul, hy, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ fun h0 => hQ ((adjoin_root_eq_zero_iff 𝔭 Q).mp h0))

private lemma finite_integral_closure_presentation {exists_finite_bihomogeneous_relations : Finset
      (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))}
    (h_mem_1227 : Submodule.span (MvPolynomial σ ℚ ⧸ 𝔭) (exists_finite_bihomogeneous_relations : Set (integralClosure
      (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))) = ⊤)
    (hmem : ∀ g ∈ exists_finite_bihomogeneous_relations, g ∈ (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate).range) :
    Function.Surjective (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate) := by
  intro x
  have hx := h_mem_1227 ▸ Submodule.mem_top (x := x)
  induction hx using Submodule.span_induction with
  | mem g hg => exact hmem g hg
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨rename Sum.inl Q * P, by rw [map_mul, eval_rename_inl_eq_quotient_map, Algebra.smul_def]⟩

private lemma integral_generator_image [𝔭.IsPrime] (w : σ → ℕ) (wt : η → ℕ)
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    (h_arg_6268 : ∀ y, constant_fraction_embedding w 𝔭 hhom (local_sq_error_cutoff_estimate y) = algebraMap _ _
      (Polynomial.C (local_sq_error_cutoff_estimate y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) * Polynomial.X ^ wt y))
    {P : MvPolynomial (σ ⊕ η) ℚ} (hP : P ∈ RingHom.ker (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate)) (m : ℕ) :
    weightedHomogeneousComponent (Sum.elim w wt) m P ∈ RingHom.ker (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate) := by
  let ψ := (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).val.toRingHom.comp (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate)
  have hG : (constant_fraction_embedding w 𝔭 hhom).comp ψ =
      (algebraMap _ (FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))))).comp
        ((Polynomial.mapRingHom ψ).comp (weighted_homogenization_1 (Sum.elim w wt)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        weighted_series_of_homogeneous _ (isWeightedHomogeneous_C (Sum.elim w wt) a),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [fraction_evaluation_constant,
        map_monomial_fraction w 𝔭 hhom (isWeightedHomogeneous_C w a)]
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        weighted_series_of_homogeneous _ (isWeightedHomogeneous_X ℚ (Sum.elim w wt) v),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rcases v with i | y
      · rw [fraction_evaluation_left_variable,
          map_monomial_fraction w 𝔭 hhom (isWeightedHomogeneous_X ℚ w i),
          Sum.elim_inl]
      · rw [residue_eval_variable_right, h_arg_6268, Sum.elim_inr]
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero] at hP ⊢
  exact weighted_expansion_compatibility_of_injective _ ψ _ _ (IsFractionRing.injective _ _) hG hP m

end Presentation

theorem integral_multivariate_polynomial_criterion_1 : integral_coordinate_condition_7 := by
  intro hfin h_loc_19293 σ _ w 𝔭 h_prime_4 hhom
  obtain ⟨orbit_height, -, hic, -⟩ := hfin ℚ (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  obtain ⟨exists_finite_bihomogeneous_relations, h_mem_1227⟩ := orbit_height.fg_top
  choose h d hh h_arg_3361 T s hs hsum hint using fun g : exists_finite_bihomogeneous_relations => h_loc_19293 σ w 𝔭 hhom (g : _) g.1.2
  let local_sq_error_cutoff_estimate (y : Σ g : exists_finite_bihomogeneous_relations, T g) :
      integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    ⟨adjoin_root_to_fraction_ring 𝔭 (s y.1 y.2) / adjoin_root_to_fraction_ring 𝔭 (h y.1), hint y.1 y.2 y.2.2⟩
  have hsurj : Function.Surjective (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate) := by
    refine finite_integral_closure_presentation 𝔭 local_sq_error_cutoff_estimate h_mem_1227 fun g hg =>
      ⟨∑ m ∈ (T ⟨g, hg⟩).attach, X (Sum.inr ⟨⟨g, hg⟩, m⟩), Subtype.ext ?_⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [residue_eval_variable_right, local_sq_error_cutoff_estimate]
    exact (Finset.sum_attach _ _).trans (hsum ⟨g, hg⟩).symm
  exact ⟨Σ g : exists_finite_bihomogeneous_relations, T g, inferInstance, fun y => y.2 - d y.1,
    RingHom.ker (bounded_frame_of_valuation_eq 𝔭 local_sq_error_cutoff_estimate), RingHom.ker_isPrime _, comap_fraction_evaluation_ker 𝔭 local_sq_error_cutoff_estimate,
    fun P hP m => integral_generator_image 𝔭 local_sq_error_cutoff_estimate w _ hhom
      (fun y => integral_homogeneous_fraction_degree hhom (hs y.1 y.2) (hh y.1) (h_arg_3361 y.1) (hint y.1 y.2 y.2.2)) hP m,
    right_variable_relation_mem_ker 𝔭 local_sq_error_cutoff_estimate,
    fun y => ⟨s y.1 y.2, h y.1, h_arg_3361 y.1, cleared_fraction_relation_mem_ker 𝔭 local_sq_error_cutoff_estimate (h_arg_3361 y.1) rfl⟩,
    IsIntegrallyClosed.of_equiv (h := hic) (RingHom.quotientKerEquivOfSurjective hsurj).symm⟩

end w_arith.AbelianHeights_1.dedekind_fiber
