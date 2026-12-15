import P.Algebraic_M91589

noncomputable section

open Set Topology Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open w_arith.Hyperbolic_1 (Space_1 SeparatingFormFamily invariant_specialization_condition eval_section_at_point eval_nested_mv_polynomial complexify_polynomial)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

private def point_value_alg_hom (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  eval₂RingHom (MvPolynomial.aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

private lemma eval_section_eq_fraction (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    eval_section_at_point ξ t S = point_value_alg_hom ξ t S := rfl

private lemma point_value_constant (ξ : Fin n → K) (t : K) (c : MvPolynomial (Fin n) k) :
    point_value_alg_hom ξ t (C c) = MvPolynomial.aeval ξ c := by
  simp [point_value_alg_hom]

variable [Algebra k ℂ]

private def eval_integral_coordinates (p : Space_1 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  eval₂RingHom (MvPolynomial.aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

private lemma eval_integral_coordinates_const (p : Space_1 n × ℂ) (c : MvPolynomial (Fin n) k) :
    eval_integral_coordinates p (C c) = MvPolynomial.eval p.1 (MvPolynomial.map (algebraMap k ℂ) c) := by
  simp [eval_integral_coordinates, MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma eval_complexify (S : Polynomial (MvPolynomial (Fin n) k)) (p : Space_1 n × ℂ) :
    eval_nested_mv_polynomial (complexify_polynomial S) p = eval_integral_coordinates p S := by
  simp only [eval_nested_mv_polynomial, complexify_polynomial, eval_integral_coordinates, coe_eval₂RingHom, eval₂_map]
  refine congrArg (fun f => eval₂ f p.2 S) (RingHom.ext fun c => ?_)
  simp [MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma continuous_eval_nested (T : Polynomial (MvPolynomial (Fin n) ℂ)) : Continuous (eval_nested_mv_polynomial T) := by
  unfold eval_nested_mv_polynomial
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma continuous_eval_integral_coordinates (S : Polynomial (MvPolynomial (Fin n) k)) :
    Continuous fun p : Space_1 n × ℂ => eval_integral_coordinates p S := by
  exact (continuous_eval_nested (complexify_polynomial S)).congr fun p => eval_complexify S p

section Points

variable {R : Subalgebra k K}

private def TorusCoordinateRealization.torus_eval_hom (φ : TorusCoordinateRealization R) : R →ₐ[k] ℂ := φ

private lemma TorusCoordinateRealization.val_eq_hom_of_mem (φ : TorusCoordinateRealization R) {s : K} (h : s ∈ R) : φ.val s = φ.torus_eval_hom ⟨s, h⟩ := by
  simp only [TorusCoordinateRealization.val, h, ↓reduceDIte]
  rfl

private lemma TorusCoordinateRealization.val_eq_zero_of_not_mem (φ : TorusCoordinateRealization R) {s : K} (h : s ∉ R) : φ.val s = 0 := by
  simp only [TorusCoordinateRealization.val, h, ↓reduceDIte]

private lemma TorusCoordinateRealization.has_value_at_add (φ : TorusCoordinateRealization R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s + s') = φ.val s + φ.val s' := by
  rw [φ.val_eq_hom_of_mem hs, φ.val_eq_hom_of_mem hs', φ.val_eq_hom_of_mem (add_mem hs hs'), ← map_add]
  rfl

private lemma TorusCoordinateRealization.residue_congr_mul (φ : TorusCoordinateRealization R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s * s') = φ.val s * φ.val s' := by
  rw [φ.val_eq_hom_of_mem hs, φ.val_eq_hom_of_mem hs', φ.val_eq_hom_of_mem (mul_mem hs hs'), ← map_mul]
  rfl

private lemma TorusCoordinateRealization.valuation_bound_of_curve_expansion (φ : TorusCoordinateRealization R) {s : K} (hs : s ∈ R) (m : ℕ) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [φ.val_eq_hom_of_mem hs, φ.val_eq_hom_of_mem (pow_mem hs m), ← map_pow]
  rfl

private lemma TorusCoordinateRealization.specialize_rat (φ : TorusCoordinateRealization R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [φ.val_eq_hom_of_mem (R.algebraMap_mem c), ← φ.torus_eval_hom.commutes c]
  rfl

private lemma TorusCoordinateRealization.val_100 (φ : TorusCoordinateRealization R) : φ.val (1 : K) = 1 := by
  simpa using φ.specialize_rat 1

private lemma TorusCoordinateRealization.place_val_zero (φ : TorusCoordinateRealization R) : φ.val (0 : K) = 0 := by
  simpa using φ.specialize_rat 0

omit [Algebra k ℂ] in
private lemma aeval_mem_of_integral_coeffs {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ c ∈ R := by
  have h : MvPolynomial.aeval ξ c ∈ Algebra.adjoin k (range ξ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c, rfl⟩
  exact Algebra.adjoin_le (range_subset_iff.2 hξ) h

private lemma TorusCoordinateRealization.place_aeval (φ : TorusCoordinateRealization R) {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    φ.val (MvPolynomial.aeval ξ c) = MvPolynomial.aeval (φ.exi_110 ξ) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using φ.specialize_rat a
  | add p q hp hq => rw [map_add, φ.has_value_at_add (aeval_mem_of_integral_coeffs hξ p) (aeval_mem_of_integral_coeffs hξ q), hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, φ.residue_congr_mul (aeval_mem_of_integral_coeffs hξ p) (aeval_mem_of_integral_coeffs hξ _), hp, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    rfl

omit [Algebra k ℂ] in
private lemma point_value_mem_subring {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : point_value_alg_hom ξ t S ∈ R := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a =>
    simp only [point_value_alg_hom, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mul_mem (aeval_mem_of_integral_coeffs hξ a) (pow_mem ht m)

private lemma TorusCoordinateRealization.eval_integral_coordinates_specialize (φ : TorusCoordinateRealization R) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : φ.val (point_value_alg_hom ξ t S) = eval_integral_coordinates (φ.exi_110 ξ, φ.val t) S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, φ.has_value_at_add (point_value_mem_subring hξ ht p) (point_value_mem_subring hξ ht q), hp, hq, map_add]
  | monomial m a =>
    simp only [point_value_alg_hom, eval_integral_coordinates, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [φ.residue_congr_mul (aeval_mem_of_integral_coeffs hξ a) (pow_mem ht m), φ.valuation_bound_of_curve_expansion ht, φ.place_aeval hξ]

end Points

section Cover

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}

omit [Algebra k ℂ] in
private lemma coordinate_mem_localized_algebra (i : Fin n) : ξ i ∈ localized_coordinate_algebra ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self i)))

omit [Algebra k ℂ] in
private lemma parameter_mem_localized_algebra : t ∈ localized_coordinate_algebra ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)

omit [Algebra k ℂ] in
private lemma inv_mem_localized_coordinate_algebra : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ localized_coordinate_algebra ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))

variable {Z : SeparatingFormFamily n}

private lemma rational_eval_of_projective_valuation (int_109 : invariant_specialization_condition ξ t Δ Z) : MvPolynomial.aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, exists_det_difference_representation⟩, -⟩ := int_109
  intro h0
  have hdvd : P ∣ C Δ := (exists_det_difference_representation _).1 (by rw [eval_section_eq_fraction, point_value_constant, h0])
  have h1 : Z.eqn ∣ C Z.scaled_ball_mean_le_integral := by
    rw [hP, hdisc, ← Polynomial.map_C]
    exact Polynomial.map_dvd _ hdvd
  have h2 := Polynomial.natDegree_le_of_dvd h1 (Polynomial.C_ne_zero.2 Z.period_discriminant_ne_zero)
  rw [Polynomial.natDegree_C] at h2
  exact absurd Z.degree_pos (by omega)

private lemma exists_point_value_factorization (int_109 : invariant_specialization_condition ξ t Δ Z) {s : K} (hs : s ∈ localized_coordinate_algebra ξ t Δ) :
    ∃ r : ℕ × Polynomial (MvPolynomial (Fin n) k), point_value_alg_hom ξ t r.2 = MvPolynomial.aeval ξ Δ ^ r.1 * s := by
  have hδ := rational_eval_of_projective_valuation int_109
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨(0, X), by simp [point_value_alg_hom]⟩
    · exact ⟨(1, 1), by simp [hδ]⟩
    · exact ⟨(0, C (MvPolynomial.X i)), by simp [point_value_alg_hom]⟩
  | algebraMap c => exact ⟨(0, C (MvPolynomial.C c)), by simp [point_value_alg_hom]⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', C Δ ^ e' * S + C Δ ^ e * S'), ?_⟩
    simp only [map_add, map_mul, map_pow, point_value_constant] at hS hS' ⊢
    rw [hS, hS']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', S * S'), ?_⟩
    simp only [map_mul] at hS hS' ⊢
    rw [hS, hS']
    ring

private lemma exists_section_clearing_denominator (int_109 : invariant_specialization_condition ξ t Δ Z) {s : K} (hs : s ∈ localized_coordinate_algebra ξ t Δ) :
    ∀ᶠ e : ℕ in Filter.atTop, ∃ S : Polynomial (MvPolynomial (Fin n) k),
      eval_section_at_point ξ t S = MvPolynomial.aeval ξ Δ ^ e * s := by
  obtain ⟨⟨e₀, S⟩, hS⟩ := exists_point_value_factorization int_109 hs
  refine Filter.eventually_atTop.2 ⟨e₀, fun e he => ⟨C Δ ^ (e - e₀) * S, ?_⟩⟩
  rw [eval_section_eq_fraction, map_mul, map_pow, point_value_constant, hS, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he]

end Cover

section Lift

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}

open Classical in
private def pointed_extension_substitution (int_109 : invariant_specialization_condition ξ t Δ Z) (q : Space_1 n × ℂ) (s : K) : ℂ :=
  if h : s ∈ localized_coordinate_algebra ξ t Δ then
    eval_integral_coordinates q (Classical.choose (exists_point_value_factorization int_109 h)).2 / eval_integral_coordinates q (C Δ) ^ (Classical.choose (exists_point_value_factorization int_109 h)).1
  else 0

omit [Algebra k ℂ] in
private lemma point_value_cross_difference_eq_zero {s : K} {e e' : ℕ} {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (h : point_value_alg_hom ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) (h' : point_value_alg_hom ξ t S' = MvPolynomial.aeval ξ Δ ^ e' * s) :
    point_value_alg_hom ξ t (S * C Δ ^ e' - S' * C Δ ^ e) = 0 := by
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, point_value_constant, h, h']
  ring

private lemma localized_specialization_invariant (int_109 : invariant_specialization_condition ξ t Δ Z) {q : Space_1 n × ℂ}
    (exists_det_difference_representation : ∀ S : Polynomial (MvPolynomial (Fin n) k), point_value_alg_hom ξ t S = 0 → eval_integral_coordinates q S = 0) (hd : eval_integral_coordinates q (C Δ) ≠ 0) {s : K}
    (hs : s ∈ localized_coordinate_algebra ξ t Δ) {e : ℕ} {S : Polynomial (MvPolynomial (Fin n) k)}
    (h : point_value_alg_hom ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) :
    pointed_extension_substitution int_109 q s = eval_integral_coordinates q S / eval_integral_coordinates q (C Δ) ^ e := by
  have hc := Classical.choose_spec (exists_point_value_factorization int_109 hs)
  simp only [pointed_extension_substitution, hs, ↓reduceDIte]
  rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd), ← sub_eq_zero]
  have := exists_det_difference_representation _ (point_value_cross_difference_eq_zero hc h)
  rwa [map_sub, map_mul, map_mul, map_pow, map_pow] at this

private def lift_of_relations (int_109 : invariant_specialization_condition ξ t Δ Z) (q : Space_1 n × ℂ)
    (exists_det_difference_representation : ∀ S : Polynomial (MvPolynomial (Fin n) k), point_value_alg_hom ξ t S = 0 → eval_integral_coordinates q S = 0) (hd : eval_integral_coordinates q (C Δ) ≠ 0) :
    localized_coordinate_algebra ξ t Δ →ₐ[k] ℂ where
  toFun r := pointed_extension_substitution int_109 q r
  map_one' := by
    rw [localized_specialization_invariant int_109 exists_det_difference_representation hd (1 : localized_coordinate_algebra ξ t Δ).2 (e := 0) (S := 1) (by simp)]
    simp
  map_mul' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := exists_point_value_factorization int_109 r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := exists_point_value_factorization int_109 r'.2
    rw [localized_specialization_invariant int_109 exists_det_difference_representation hd r.2 h, localized_specialization_invariant int_109 exists_det_difference_representation hd r'.2 h',
      localized_specialization_invariant int_109 exists_det_difference_representation hd (r * r').2 (e := e + e') (S := S * S')
        (by simp only [map_mul, Subalgebra.coe_mul, h, h']; ring)]
    rw [map_mul, pow_add, mul_div_mul_comm]
  map_zero' := by
    rw [localized_specialization_invariant int_109 exists_det_difference_representation hd (0 : localized_coordinate_algebra ξ t Δ).2 (e := 0) (S := 0) (by simp)]
    simp
  map_add' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := exists_point_value_factorization int_109 r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := exists_point_value_factorization int_109 r'.2
    rw [localized_specialization_invariant int_109 exists_det_difference_representation hd r.2 h, localized_specialization_invariant int_109 exists_det_difference_representation hd r'.2 h',
      localized_specialization_invariant int_109 exists_det_difference_representation hd (r + r').2 (e := e + e') (S := C Δ ^ e' * S + C Δ ^ e * S')
        (by simp only [map_add, map_mul, map_pow, point_value_constant, Subalgebra.coe_add, h, h']; ring)]
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    field_simp
    ring
  commutes' c := by
    rw [localized_specialization_invariant int_109 exists_det_difference_representation hd (algebraMap k (localized_coordinate_algebra ξ t Δ) c).2 (e := 0) (S := C (MvPolynomial.C c))
      (by simp [point_value_alg_hom])]
    simp [eval_integral_coordinates]

end Lift

section Embedding

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}

private lemma TorusCoordinateRealization.eval_coordinate_hom (φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ)) (S : Polynomial (MvPolynomial (Fin n) k)) :
    φ.val (point_value_alg_hom ξ t S) = eval_integral_coordinates (φ.exi_110 ξ, φ.val t) S :=
  φ.eval_integral_coordinates_specialize coordinate_mem_localized_algebra parameter_mem_localized_algebra S

private lemma TorusCoordinateRealization.torus_eval_aeval_eq_eval_const (φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ)) :
    φ.val (MvPolynomial.aeval ξ Δ) = eval_integral_coordinates (φ.exi_110 ξ, φ.val t) (C Δ) := by
  rw [← φ.eval_coordinate_hom, point_value_constant]

private lemma TorusCoordinateRealization.reduced_discriminant_ne_zero (int_109 : invariant_specialization_condition ξ t Δ Z) (φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ)) :
    eval_integral_coordinates (φ.exi_110 ξ, φ.val t) (C Δ) ≠ 0 := by
  have hm : MvPolynomial.aeval ξ Δ ∈ localized_coordinate_algebra ξ t Δ := aeval_mem_of_integral_coeffs coordinate_mem_localized_algebra Δ
  have h := φ.residue_congr_mul hm inv_mem_localized_coordinate_algebra
  rw [mul_inv_cancel₀ (rational_eval_of_projective_valuation int_109), φ.val_100, φ.torus_eval_aeval_eq_eval_const] at h
  exact left_ne_zero_of_mul_eq_one h.symm

private lemma TorusCoordinateRealization.eval_integral_eq_zero_of_point_eq_zero (φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ)) {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : point_value_alg_hom ξ t S = 0) : eval_integral_coordinates (φ.exi_110 ξ, φ.val t) S = 0 := by
  rw [← φ.eval_coordinate_hom, hS, φ.place_val_zero]

private lemma TorusCoordinateRealization.section_value_of_cleared_denominator (int_109 : invariant_specialization_condition ξ t Δ Z) (φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ)) (s : K) :
    φ.val s = pointed_extension_substitution int_109 (φ.exi_110 ξ, φ.val t) s := by
  by_cases hs : s ∈ localized_coordinate_algebra ξ t Δ
  · obtain ⟨⟨e, S⟩, h⟩ := exists_point_value_factorization int_109 hs
    have hd := φ.reduced_discriminant_ne_zero int_109
    rw [localized_specialization_invariant int_109 (fun _ => φ.eval_integral_eq_zero_of_point_eq_zero) hd hs h, eq_div_iff (pow_ne_zero _ hd)]
    have h' := congrArg φ.val h
    rw [φ.eval_coordinate_hom, φ.residue_congr_mul (pow_mem (aeval_mem_of_integral_coeffs coordinate_mem_localized_algebra Δ) _) hs,
      φ.valuation_bound_of_curve_expansion (aeval_mem_of_integral_coeffs coordinate_mem_localized_algebra Δ), φ.torus_eval_aeval_eq_eval_const] at h'
    rw [h', mul_comm]
  · simp [pointed_extension_substitution, hs, φ.val_eq_zero_of_not_mem hs]

private lemma range_coordinate_realization (int_109 : invariant_specialization_condition ξ t Δ Z) :
    IsEmbedding fun φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) => (φ.exi_110 ξ, φ.val t) := by
  let D : Set (Space_1 n × ℂ) := {q | eval_integral_coordinates q (C Δ) ≠ 0}
  let F : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) → D := fun φ => ⟨(φ.exi_110 ξ, φ.val t), φ.reduced_discriminant_ne_zero int_109⟩
  let H : D → K → ℂ := fun q s => pointed_extension_substitution int_109 q.1 s
  have hG : (fun φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) => fun s => φ.val s) = H ∘ F :=
    funext fun φ => funext fun s => φ.section_value_of_cleared_denominator int_109 s
  have hind : IsInducing fun φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) => fun s => φ.val s := ⟨rfl⟩
  have hF : Continuous F := Continuous.subtype_mk
    ((continuous_pi fun i => (continuous_apply (ξ i)).comp hind.continuous).prodMk
      ((continuous_apply t).comp hind.continuous)) _
  have hH : Continuous H := continuous_pi fun s => by
    by_cases h : s ∈ localized_coordinate_algebra ξ t Δ
    · simp only [H, pointed_extension_substitution, h, ↓reduceDIte]
      exact ((continuous_eval_integral_coordinates _).comp continuous_subtype_val).div
        (((continuous_eval_integral_coordinates _).comp continuous_subtype_val).pow _) fun q => pow_ne_zero _ q.2
    · simp only [H, pointed_extension_substitution, h, ↓reduceDIte]
      exact continuous_const
  refine ⟨IsInducing.subtypeVal.comp (IsInducing.of_comp hF hH (hG ▸ hind)), fun φ φ' h => ?_⟩
  have wed_100 : ∀ s, φ.val s = φ'.val s := fun s => by
    have := congrFun (congrArg H (Subtype.ext h : F φ = F φ')) s
    rwa [← Function.comp_apply (f := H), ← hG, ← Function.comp_apply (f := H) (g := F), ← hG] at this
  exact AlgHom.ext fun r => by
    have := wed_100 r
    rwa [φ.val_eq_hom_of_mem r.2, φ'.val_eq_hom_of_mem r.2] at this

end Embedding

section Range

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}

private lemma range_eq_homogeneous_system (int_109 : invariant_specialization_condition ξ t Δ Z) :
    range (fun φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) => (φ.exi_110 ξ, φ.val t)) = Z.homogeneous_system_of_integral_extension := by
  obtain ⟨hdisc, ⟨P, hP, -, exists_det_difference_representation⟩, -⟩ := id int_109
  have hdi_100 : ∀ q : Space_1 n × ℂ, MvPolynomial.eval q.1 Z.scaled_ball_mean_le_integral = eval_integral_coordinates q (C Δ) := fun q => by
    rw [hdisc, eval_integral_coordinates_const]
  ext q
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hP, eval_complexify]
      exact φ.eval_integral_eq_zero_of_point_eq_zero ((exists_det_difference_representation P).2 dvd_rfl)
    · rw [hdi_100]
      exact φ.reduced_discriminant_ne_zero int_109
  · rintro ⟨h0, hd⟩
    rw [hdi_100] at hd
    have h_loc_19641 : ∀ S : Polynomial (MvPolynomial (Fin n) k), point_value_alg_hom ξ t S = 0 → eval_integral_coordinates q S = 0 :=
      fun S hS => by
        obtain ⟨Q, rfl⟩ := (exists_det_difference_representation S).1 hS
        rw [map_mul, ← eval_complexify, ← hP, h0, zero_mul]
    let φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) := lift_of_relations int_109 q h_loc_19641 hd
    refine ⟨φ, Prod.ext (funext fun i => ?_) ?_⟩
    · change φ.val (ξ i) = q.1 i
      rw [φ.val_eq_hom_of_mem (coordinate_mem_localized_algebra i)]
      change pointed_extension_substitution int_109 q (ξ i) = q.1 i
      rw [localized_specialization_invariant int_109 h_loc_19641 hd (coordinate_mem_localized_algebra i) (e := 0) (S := C (MvPolynomial.X i)) (by simp [point_value_alg_hom])]
      simp [eval_integral_coordinates]
    · change φ.val t = q.2
      rw [φ.val_eq_hom_of_mem parameter_mem_localized_algebra]
      change pointed_extension_substitution int_109 q t = q.2
      rw [localized_specialization_invariant int_109 h_loc_19641 hd parameter_mem_localized_algebra (e := 0) (S := X) (by simp [point_value_alg_hom])]
      simp [eval_integral_coordinates]

end Range

theorem smooth_hypersurface_implies_continuity_criterion : continuous_model_condition := by
  intro k K _ _ _ _ n ξ t Δ Z int_109
  refine ⟨range_coordinate_realization int_109, range_eq_homogeneous_system int_109, rational_eval_of_projective_valuation int_109,
    fun S => ⟨point_value_mem_subring coordinate_mem_localized_algebra parameter_mem_localized_algebra S, fun φ => ?_⟩,
    fun s hs => exists_section_clearing_denominator int_109 hs⟩
  rw [eval_complexify]
  exact φ.eval_coordinate_hom S

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
