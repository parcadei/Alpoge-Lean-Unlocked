import P.BoundedLatticePairs_M92253
import P.ExistsResidueSpecialization_M32274
import P.ScaledMulMemFiltration_M84421
import P.FactorialMemPrimeOfLogNormBound_M72858
import P.MatrixBoundsOfEntrywiseApprox_M29623
import P.OneMatrixAction_M12715
import P.HomIntertwinesAd_M13423

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.IntegralIdeals
open Matrix finite_scale_index.L finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses arithmetic_function_family_of_intertwining)

section
variable {n : ℕ} {L : IntegralLieBracket n} {R R' : Type} [CommRing R] [CommRing R']
variable (R) in
abbrev extended_coordinate_values : transform_compatible n ℤ →+* transform_compatible n R := (Int.castRingHom R).mapMatrix
theorem ad_single_eq_structure_matrix_1 (i : Fin n) : ad L R (Pi.single i 1) = extended_coordinate_values R (L.c i) := by
  simp [ad, Pi.single_apply]
theorem map_matrix_ad (f : R →+* R') (a : complex_coordinate_condition n R) : f.mapMatrix (ad L R a) = ad L R' (f ∘ a) := by
  ext j k; simp [ad, Matrix.sum_apply]
theorem map_extended_coordinates (f : R →+* R') (A : transform_compatible n ℤ) : f.mapMatrix (extended_coordinate_values R A) = extended_coordinate_values R' A := Matrix.ext fun i j => map_intCast f (A i j)
theorem extended_coordinates_injective [CharZero R] : Function.Injective (extended_coordinate_values R : transform_compatible n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem cast_eq_of_congruence {N : ℕ} {A B : transform_compatible n ℤ} (h : (N : R) = 0) (c : ConjugatePeriodLattice N A B) : extended_coordinate_values R A = extended_coordinate_values R B := by
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Matrix.ext fun i j => ?_))
  obtain ⟨w, e⟩ := c i j
  show (((A - B) i j : ℤ) : R) = 0
  rw [e, Int.cast_mul, Int.cast_natCast, h, zero_mul]
theorem ad_int_cast_real {x : complex_coordinate_condition n R} (h : ad L R x = 0) : (scaled_mul_mem_filtration L ℤ).det • x = 0 := by
  have k : scaled_mul_mem_filtration L R *ᵥ x = 0 := funext fun i => by
    have := dot_killing_mul_vec_eq_trace_2 (L := L) (Pi.single i 1) x
    rwa [h, mul_zero, trace_zero, single_one_dotProduct] at this
  have := congrArg (adjugate (scaled_mul_mem_filtration L R) *ᵥ ·) k
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
  rwa [← Int.cast_smul_eq_zsmul R, (Int.cast_det (scaled_mul_mem_filtration L ℤ) : ((scaled_mul_mem_filtration L ℤ).det : R) = (scaled_mul_mem_filtration L R).det)]

theorem exists_quartic_duplication_matrix {u u' Δ Δ' : transform_compatible n ℤ} {P : transform_compatible n R} {t c : ℤ} {S : Set (transform_compatible n ℤ)} (h1 : extended_coordinate_values R (u * u') = extended_coordinate_values R 1) (h2 : Δ * Δ' = (t * t) • 1)
    (hu : ∀ a, extended_coordinate_values R (u * ad L ℤ a) = extended_coordinate_values R (ad L ℤ (u *ᵥ a) * u)) (hd : ∀ a, t • (Δ * ad L ℤ a) = ad L ℤ (Δ *ᵥ a) * Δ)
    (pu : extended_coordinate_values R u * P = P * extended_coordinate_values R u) (pd : extended_coordinate_values R Δ * P = P * extended_coordinate_values R Δ) (pd' : extended_coordinate_values R Δ' * P = P * extended_coordinate_values R Δ')
    (pc : ∀ i, extended_coordinate_values R (L.c i) * P = P * extended_coordinate_values R (L.c i)) (hs : ∀ i, c • L.c i ∈ Submodule.span ℤ S)
    (hS : ∀ G ∈ S, ∃ d d' g, G = d * g ∧ extended_coordinate_values R g * P = extended_coordinate_values R 1 * P ∧ Δ' * d' = d * Δ' ∧ extended_coordinate_values R (u * d) * P = extended_coordinate_values R (d' * u) * P) :
    extended_coordinate_values R ((c * t * t * (scaled_mul_mem_filtration L ℤ).det) • (t • u - Δ)) * P = 0 := by
  have w : extended_coordinate_values R Δ' * extended_coordinate_values R u * P = P * extended_coordinate_values R Δ' * extended_coordinate_values R u := by rw [mul_assoc, pu, ← mul_assoc, pd']
  have A : ∀ G ∈ Submodule.span ℤ S, extended_coordinate_values R Δ' * extended_coordinate_values R u * extended_coordinate_values R G * P = extended_coordinate_values R G * (extended_coordinate_values R Δ' * extended_coordinate_values R u * P) := fun G m => by
    induction m using Submodule.span_induction with
    | mem G m =>
      obtain ⟨d, d', g, rfl, a, b, e⟩ := hS G m
      have b := congrArg (extended_coordinate_values R) b
      simp only [map_mul, map_one, one_mul] at a b e ⊢
      linear_combination (norm := noncomm_ring) extended_coordinate_values R Δ' * extended_coordinate_values R u * extended_coordinate_values R d * a + extended_coordinate_values R Δ' * e + b * (extended_coordinate_values R u * P) + extended_coordinate_values R d * w -
        extended_coordinate_values R d * a * (extended_coordinate_values R Δ' * extended_coordinate_values R u) - extended_coordinate_values R d * extended_coordinate_values R g * w
    | zero => simp
    | add _ _ _ _ a b => simp only [map_add, mul_add, add_mul, a, b]
    | smul r _ _ a => simp only [map_zsmul, mul_smul_comm, smul_mul_assoc, a]
  have pa : ∀ x, ad L R x * P = P * ad L R x := fun x => by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (pc i)
  have pb : ∀ x, ad L R (P *ᵥ x) = ad L R x * P := fun x => mulVec_injective (funext fun z => by
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, pa, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap z, mulVec_neg, neg_neg, mulVec_mulVec, pa])
  have h2 := congrArg (extended_coordinate_values R) h2
  simp only [map_mul, map_one, map_zsmul] at h1 h2
  have q : extended_coordinate_values R u * P * extended_coordinate_values R u' = P := by rw [pu, mul_assoc, h1, mul_one]
  have pt : extended_coordinate_values R (t • u - Δ) * P = P * extended_coordinate_values R (t • u - Δ) := by
    rw [map_sub, map_zsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pu, pd]
  rw [map_zsmul, smul_mul_assoc, pt]
  ext j i
  have a := A _ (hs i)
  have b := hu (Pi.single i 1)
  have d := congrArg (extended_coordinate_values R) (hd (Pi.single i 1))
  rw [ad_single_eq_structure_matrix_1, show extended_coordinate_values ℤ (L.c i) = L.c i from rfl] at b d
  simp only [map_mul, map_zsmul] at a b d
  have g : (c * t * t) • ((t • extended_coordinate_values R (ad L ℤ (u *ᵥ Pi.single i 1)) - extended_coordinate_values R (ad L ℤ (Δ *ᵥ Pi.single i 1))) * P) = 0 := by
    generalize extended_coordinate_values R (ad L ℤ (u *ᵥ Pi.single i 1)) = A₁ at b
    generalize extended_coordinate_values R (ad L ℤ (Δ *ᵥ Pi.single i 1)) = A₂ at d
    linear_combination (norm := skip) t • (extended_coordinate_values R Δ * a * extended_coordinate_values R u') - (c * t) • (h2 * (extended_coordinate_values R u * extended_coordinate_values R (L.c i) * P * extended_coordinate_values R u')) -
      (c * t * t * t) • (b * (P * extended_coordinate_values R u')) - (c * t * t * t) • (A₁ * q) + c • (d * (extended_coordinate_values R Δ' * extended_coordinate_values R u * P * extended_coordinate_values R u')) +
      c • (A₂ * h2 * (extended_coordinate_values R u * P * extended_coordinate_values R u')) + (c * t * t) • (A₂ * q)
    simp only [sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  rw [← map_zsmul, ← map_sub, ← ad_smul_of_comm_ring, ← ad_sub_1, ← smul_mulVec, ← sub_mulVec, map_matrix_ad, ← pb, ad_eq_structure_matrix, ← map_zsmul] at g
  have := congrFun (ad_int_cast_real g) j
  rw [smul_smul, mul_comm, mulVec_single_one] at this
  exact this

theorem flat [IsDomain R] [CharZero R] (P : transform_compatible n R) :
    P ∈ Submodule.span R (extended_coordinate_values R '' {z | ∀ C, extended_coordinate_values R C * P = P * extended_coordinate_values R C → C * z = z * C}) := by
  let W := Submodule.span ℤ (Set.range fun a : Fin n × Fin n => P a.1 a.2)
  have : Module.Finite ℤ W := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  let b := Module.Free.chooseBasis ℤ W
  let w : Fin n → Fin n → W := fun i j => ⟨P i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩
  have e : ∑ t, (b t : R) • extended_coordinate_values R (of fun i j => b.repr (w i j) t) = P := Matrix.ext fun i j => by
    have := congrArg W.subtype (b.sum_repr (w i j))
    rw [map_sum] at this
    rw [Matrix.sum_apply]
    exact (Finset.sum_congr rfl fun t _ => by simp [mul_comm]).trans this
  have : ∑ t, (b t : R) • extended_coordinate_values R (of fun i j => b.repr (w i j) t) ∈
      Submodule.span R (extended_coordinate_values R '' {z | ∀ C, extended_coordinate_values R C * P = P * extended_coordinate_values R C → C * z = z * C}) :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun C h => Matrix.ext fun i j => by
      have k : ∑ l, C i l • w l j = ∑ l, C l j • w i l := Subtype.ext (by
        simpa [w, mul_apply, mul_comm] using congrFun₂ h i j)
      simpa [mul_apply, mul_comm] using congrArg (b.repr · t) k, rfl⟩)
  rwa [e] at this
end

variable {D : IsHypersurfacePresentation}
theorem frobenius_semilinear_generation (lie_normalizer_bound : scale_valuation_extension_condition) {M e : ℕ} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (e0 : 0 < e) (t : D.ultrafilter_bounded ⊤ D.y₀) : ∃ c : ℤ, c ≠ 0 ∧
    ∀ i, c • D.L.c i ∈ Submodule.span ℤ {G | ∃ γ ∈ D.norm_kronecker_eq_mul M, G = (γ ^ e).1} := by
  let ι : transform_compatible D.n ℤ →ₗ[ℤ] transform_compatible D.n ℚ := (extended_coordinate_values ℚ).toAddMonoidHom.toIntLinearMap
  have k : ∀ i, ι (D.L.c i) ∈ Submodule.span ℚ (ι '' {G | ∃ γ ∈ D.norm_kronecker_eq_mul M, G = (γ ^ e).1}) := fun i => by
    have := lie_normalizer_bound D M M0 lie_word_functional_list t (Pi.single i 1)
    rw [ad_single_eq_structure_matrix_1] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨γ, g, rfl⟩
    have := analytic_matrix_data.IntegralPolynomial_3.pow _ γ e e0 fun i j => (Int.natCast_dvd_natCast.2 lie_word_functional_list).trans ((((canonical_heights D M).1 γ).1 g).2 i j)
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono (fun x m => ?_) this
    obtain ⟨l, rfl⟩ := Submonoid.mem_closure_singleton.1 m
    refine ⟨_, ⟨γ ^ l, pow_mem g l, rfl⟩, ?_⟩
    rw [← pow_mul, ← pow_mul, mul_comm, Units.val_pow_eq_pow_val]
    exact map_pow (extended_coordinate_values ℚ) _ _
  choose s hs using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ (k i)
  refine ⟨∏ i, (s i).1, Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (s i).2, fun i => ?_⟩
  have := hs i
  rw [Submodule.span_image] at this
  obtain ⟨B, m, f⟩ := this
  obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem (fun i => (s i).1) (Finset.mem_univ i)
  rw [g, mul_comm, mul_smul, ← extended_coordinates_injective (R := ℚ) (f.trans (ι.map_smul (s i).1 _).symm)]
  exact Submodule.smul_mem _ _ m

theorem exists_nonzero_twisted_power_sum {n : ℕ} (A : transform_compatible n ℝ) (x : complex_coordinate_condition n ℂ) :
    Complex.ofRealHom.mapMatrix A *ᵥ x = 0 ↔ A *ᵥ (fun i => (x i).re) = 0 ∧ A *ᵥ (fun i => (x i).im) = 0 := by
  simp [funext_iff, mulVec, dotProduct, Complex.ext_iff, forall_and]
theorem proj_comp_smul_add (D : IsHypersurfacePresentation) : ∃ (m : ℤ) (P : transform_compatible D.n ℂ), m ≠ 0 ∧ (∀ i j, IsIntegral ℤ (P i j)) ∧ (∀ y ∈ D.X, D.complex_structure_intertwine y * P = 0) ∧
    (∀ x, (∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0) → P *ᵥ x = m • x) ∧ (∀ a, extended_coordinate_values ℂ (ad D.L ℤ a) * P = P * extended_coordinate_values ℂ (ad D.L ℤ a)) ∧
    ∀ (β β' : transform_compatible D.n ℚ) (t : ℤ) B, D.Hom D β → β * β' = 1 → extended_coordinate_values ℚ B = t • β → extended_coordinate_values ℂ B * P = P * extended_coordinate_values ℂ B := by
  obtain ⟨e, h⟩ := analytic_matrix_data.MatrixNorms.ex D
  have c : ∀ y, D.complex_structure_intertwine y = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := fun y => (map_matrix_ad Complex.ofRealHom y).symm
  choose s s0 hs using fun a : Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 (analytic_matrix_data.MatrixNorms.hypersurface_bound_of_jacobian h analytic_matrix_data.PolynomialShifts.mab_100 a.1 a.2)).exists_integral_multiple
  have k : ∀ B, extended_coordinate_values ℝ B * e = e * extended_coordinate_values ℝ B → extended_coordinate_values ℂ B * Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) =
      Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) * extended_coordinate_values ℂ B := fun B b => by
    rw [← map_extended_coordinates Complex.ofRealHom, ← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, b, mul_one, one_mul]
  refine ⟨∏ a, s a, Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)), Finset.prod_ne_zero_iff.2 fun a _ => s0 a, fun i j => ?_,
    fun y hy => ?_, fun x hx => ?_, fun a => k _ ?_, fun β β' t B b i f => k _ ?_⟩
  · obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ (i, j))
    refine IsIntegral.map (Complex.ofRealAm.restrictScalars ℤ) (?_ : IsIntegral ℤ ((∏ a, s a) • ((1 : transform_compatible D.n ℝ) i j - e i j)))
    rw [smul_sub]
    refine .sub (.smul _ ?_) (by rw [g, mul_comm, mul_smul]; exact (hs (i, j)).smul _)
    rw [one_apply]; split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · rw [c, ← map_mul, mul_smul_comm, show ad D.L ℝ y * (1 - e) = 0 from mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (h.2 v).2 y hy, zero_mulVec]), smul_zero, map_zero]
  · simp only [c, exists_nonzero_twisted_power_sum] at hx
    rw [map_zsmul, map_sub, map_one, smul_mulVec, sub_mulVec, one_mulVec, (exists_nonzero_twisted_power_sum e x).2 ⟨analytic_matrix_data.MatrixNorms.val h (zero_mem _) fun y hy => by
      rw [sub_zero]; exact (hx y hy).1, analytic_matrix_data.MatrixNorms.val h (zero_mem _) fun y hy => by rw [sub_zero]; exact (hx y hy).2⟩, sub_zero]
  · rw [map_matrix_ad]; exact analytic_matrix_data.MatrixNorms.conjugate_commutation_criterion h _
  · rw [← map_extended_coordinates (Rat.castHom ℝ), f, map_zsmul, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (analytic_matrix_data.MatrixNorms.bounded_relation_complexity_of_section_coordinate h (g := exists_positive_trace_ratio β) ⟨⟨isUnit_det_of_right_inverse (B := exists_positive_trace_ratio β') (by rw [← matrix_transform_mul_1, i, trace_ratio_one]), hom_intertwines_ad b⟩, b.2⟩)

theorem exists_congruent_factor {d : ℕ} {δ : transform_compatible D.n ℚ} (h : WeightedPullbackData D D d δ) : ∃ Δ Δ' : transform_compatible D.n ℤ, extended_coordinate_values ℚ Δ = (d : ℤ) • δ ∧ Δ * Δ' = ((d : ℤ) * d) • 1 ∧
    (∀ a, (d : ℤ) • (Δ * ad D.L ℤ a) = ad D.L ℤ (Δ *ᵥ a) * Δ) ∧ (∀ g g', extended_coordinate_values ℚ g' * δ = δ * extended_coordinate_values ℚ g → Δ' * g' = g * Δ') ∧
    ∃ β, D.Hom D β ∧ β * δ = 1 ∧ δ * β = 1 ∧ extended_coordinate_values ℚ Δ' = (d : ℤ) • β := by
  obtain ⟨-, a, β, b, i, i', e⟩ := h
  have k : ∀ α : transform_compatible D.n ℚ, (∀ i j, (d * α i j).den = 1) → ∃ A, extended_coordinate_values ℚ A = (d : ℤ) • α := fun α z =>
    ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => (Rat.coe_int_num_of_den_eq_one (z i j)).trans (by simp)⟩
  obtain ⟨Δ, f⟩ := k δ fun i j => (e i j).1
  obtain ⟨Δ', f'⟩ := k β fun i j => (e j i).2
  refine ⟨Δ, Δ', f, extended_coordinates_injective (R := ℚ) ?_, fun x => extended_coordinates_injective (R := ℚ) ?_, fun g g' s => extended_coordinates_injective (R := ℚ) ?_, β, b, i, i', f'⟩
  · rw [map_mul, map_zsmul, map_one, f, f', smul_mul_smul_comm, i']
  · rw [map_zsmul, map_mul, map_mul, map_matrix_ad, map_matrix_ad, show Int.castRingHom ℚ ∘ (Δ *ᵥ x) = extended_coordinate_values ℚ Δ *ᵥ (Int.castRingHom ℚ ∘ x) from
      funext fun l => (Int.castRingHom ℚ).map_mulVec Δ x l, f, smul_mulVec, ad_eq_structure_matrix (_ • _), map_zsmul, smul_mul_assoc, smul_mul_assoc, a.1,
      mul_smul_comm, ad_eq_structure_matrix]
  · rw [map_mul, map_mul, f', smul_mul_assoc, mul_smul_comm, ← mul_one (extended_coordinate_values ℚ g'), ← i', ← mul_assoc (extended_coordinate_values ℚ g'), s, ← mul_assoc, ← mul_assoc, i,
      one_mul]

theorem exists_monic_division_degree_bound {p : ℕ} (v : PadicComplexValuation p) (hp : p.Prime) {C : ℤ} (C0 : C ≠ 0) : ∃ s : ℕ, (p : ℂ) ^ s / C ∈ v.V := by
  obtain ⟨s, m, a, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 C0) p hp.ne_one
  have : v.V.valuation C = v.V.valuation (C.natAbs : ℂ) := by obtain ⟨m, rfl | rfl⟩ := C.eq_nat_or_neg <;> simp
  refine ⟨s, (v.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, this, e, Nat.cast_mul, map_mul, dist_le_of_observable_family_close.T.valuation_nat_eq_one_of_not_dvd_1 v.V hp v.lt a, mul_one, Nat.cast_pow]
  exact div_le_one_of_le₀ le_rfl zero_le

theorem matrix_entry_criterion (lie_normalizer_bound : scale_valuation_extension_condition) : polynomial_valuation_condition_14 := by
  intro D M e M0 lie_word_functional_list e0 inu_100
  obtain ⟨c, c0, hs⟩ := frobenius_semilinear_generation lie_normalizer_bound M0 lie_word_functional_list e0 inu_100
  have com_109 : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨(c * (scaled_mul_mem_filtration D.L ℤ).det).natAbs, Int.natAbs_pos.2 (mul_ne_zero c0 com_109), fun p v a N₁ i δ u u' hp lie_adjoint_matrix H _ _ wf exists_common_valuation_denominator => ?_⟩
  obtain ⟨Δ, Δ', f, h2, hd, ope_100, β, b, ist_101, ite_101, f'⟩ := exists_congruent_factor H
  have dg : ∀ d γ : matrix_transformation_group D.n, γ.1 = d.1 * (d⁻¹ * γ).1 := fun d γ => by rw [← Units.val_mul, mul_inv_cancel_left]
  refine ⟨fun N is_compatible_lie_extension exists_alg_equiv_of_fixed_values => ?_, fun exists_alg_equiv_of_fixed_values j x xV intermediate_field_data_1 l => ?_⟩
  · have exists_symplectic_action_with_shift : N₁ ≠ 0 := fun z => mul_ne_zero c0 com_109 (Int.natAbs_eq_zero.1 (by rw [lie_adjoint_matrix, z, mul_zero]))
    have K0 := mul_pos is_compatible_lie_extension (Nat.pos_of_ne_zero exists_symplectic_action_with_shift)
    obtain ⟨s, K, nd, eK⟩ := Nat.exists_eq_pow_mul_and_not_dvd K0.ne' p hp.ne_one
    have z : ((N * N₁ : ℕ) : ZMod K) = 0 := by rw [eK, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have := exists_quartic_duplication_matrix (P := (1 : transform_compatible D.n (ZMod K))) (cast_eq_of_congruence z (wf.inv _ K0).2) h2 (fun x => cast_eq_of_congruence z (wf.exists_integral_commutator_expansion _ K0 x).1) hd (by simp) (by simp) (by simp)
      (by simp) hs (by
        rintro _ ⟨γ, g, rfl⟩
        obtain ⟨d, d', m, s, ⟨k, A, q⟩, -⟩ := exists_alg_equiv_of_fixed_values γ g
        refine ⟨d, d', _, dg d _, by rw [cast_eq_of_congruence z (((canonical_heights D _).1 _).1 m.1).2], ope_100 _ _ s, congrArg (· * 1) (cast_eq_of_congruence (ZMod.natCast_self K) fun r r' => ?_)⟩
        rw [pow_zero, mul_one] at q
        have q : (p : ℤ) ^ k • (u (N * N₁) * d.1 - d'.1 * u (N * N₁)) = ((N * N₁ : ℕ) : ℤ) • A := extended_coordinates_injective (R := ℚ) (by
          rw [map_zsmul, map_zsmul, map_sub, map_mul, map_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow,
            Int.cast_natCast, Int.cast_natCast]; exact q)
        refine (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 nd).symm).pow_right.dvd_of_dvd_mul_left (?_ : _ ∣ (p : ℤ) ^ k * _)
        rw [show (p : ℤ) ^ k * _ = ((N * N₁ : ℕ) : ℤ) * A r r' from congrFun₂ q r r']
        exact (Int.natCast_dvd_natCast.2 (Dvd.intro_left _ eK.symm)).mul_right _)
    rw [mul_one] at this
    have w : ∀ r r', (N : ℤ) ∣ (p : ℤ) ^ (s + a + i + i) * (Δ r r' - p ^ i * u N r r') := fun r r' => by
      have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).1 (congrFun₂ this r r')
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Nat.cast_pow] at y
      have mixed_anticommutator_eq_scaled_delta : c * (scaled_mul_mem_filtration D.L ℤ).det ∣ (p : ℤ) ^ a * N₁ := Int.natAbs_dvd.1 (by rw [lie_adjoint_matrix]; simp)
      obtain ⟨o, mixed_anticommutator_eq_scaled_delta⟩ := mixed_anticommutator_eq_scaled_delta
      obtain ⟨o', y⟩ := y
      obtain ⟨h_arg_10390, y2⟩ := (wf.cyclotomic_exponents_compatible N _ K0 (Dvd.intro _ rfl)).1 r r'
      rw [Matrix.sub_apply] at y2
      have eK : (N : ℤ) * N₁ = p ^ s * K := by exact_mod_cast eK
      refine ⟨-(o * o') - p ^ (s + a + i + i) * p ^ i * h_arg_10390, mul_left_cancel₀ (Int.natCast_ne_zero.2 exists_symplectic_action_with_shift) ?_⟩
      linear_combination (-(p : ℤ) ^ s * o) * y - p ^ s * p ^ i * p ^ i * (p ^ i * u (N * N₁) r r' - Δ r r') * mixed_anticommutator_eq_scaled_delta + o * o' * eK -
        N₁ * p ^ (s + a + i + i) * p ^ i * y2
    choose A w using w
    refine ⟨s + a + i + i + i, of A, Matrix.ext fun r r' => ?_⟩
    have w := congrArg (Int.cast : ℤ → ℚ) (w r r')
    have f : (Δ r r' : ℚ) = p ^ i * δ r r' := (congrFun₂ f r r').trans (by simp)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_apply, of_apply]
    push_cast at w
    linear_combination w - p ^ (s + a + i + i) * f
  obtain ⟨m, Q, m0, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := proj_comp_smul_add D
  have t0 : ((p ^ i : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (pow_pos hp.pos i).ne'
  have C0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c0 t0) t0) com_109) t0) m0
  obtain ⟨s, sum_mul_map_sub_sum⟩ := exists_monic_division_degree_bound v hp C0
  choose P₀ component_mul_projection_apply using fun r r' => IsIntegrallyClosed.algebraMap_eq_of_integral ((bracket_quadratic_form_le r r').tower_top (A := v.V))
  obtain ⟨P, rfl⟩ : ∃ P : transform_compatible D.n v.V, v.V.subtype.mapMatrix P = Q := ⟨of P₀, Matrix.ext component_mul_projection_apply⟩
  let q := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ (j + s)})
  have complex_block_matrix := pow_pos hp.pos (j + s)
  have z : ((p ^ (j + s) : ℕ) : v.V ⧸ Ideal.span {(p : v.V) ^ (j + s)}) = 0 := by
    rw [← map_natCast q, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have sum_imaginary_smul_eq : ∀ B, extended_coordinate_values _ B * q.mapMatrix P = 0 ↔ ∀ r r', ∃ w ∈ v.V, (extended_coordinate_values ℂ B * v.V.subtype.mapMatrix P) r r' = p ^ (j + s) * w := fun B => by
    rw [← map_extended_coordinates q, ← map_mul, ← map_extended_coordinates v.V.subtype, ← map_mul, ← Matrix.ext_iff]
    refine forall₂_congr fun r r' => (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).trans
      ⟨fun ⟨w, e⟩ => ⟨w, w.2, (congrArg v.V.subtype e).trans (by simp)⟩, fun ⟨w, a, e⟩ => ⟨⟨w, a⟩, Subtype.ext (e.trans (by simp))⟩⟩
  have off : ∀ A B, uniform_polynomial_criterion v D (j + s) (extended_coordinate_values ℚ A) (extended_coordinate_values ℚ B) → extended_coordinate_values _ A * q.mapMatrix P = extended_coordinate_values _ B * q.mapMatrix P := fun A B o => by
    rw [← sub_eq_zero, ← sub_mul, ← map_sub, sum_imaginary_smul_eq]
    intro r r'
    have := o (fun k => P k r') (fun k => (P k r').2) (fun y hy => funext fun k => congrFun₂ (definable_formula_exists_arrays y hy) k r') r
    rwa [← map_sub, show intermediate_field_of_polynomial_hypotheses (extended_coordinate_values ℚ (A - B)) = extended_coordinate_values ℂ (A - B) from map_extended_coordinates (Rat.castHom ℂ) _] at this
  have up : ∀ B, extended_coordinate_values ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * extended_coordinate_values ℂ B → extended_coordinate_values _ B * P = P * extended_coordinate_values _ B := fun B h =>
    Matrix.map_injective v.V.subtype_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by rwa [map_mul, map_mul, map_extended_coordinates])
  have exi_145 : ∀ B, extended_coordinate_values ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * extended_coordinate_values ℂ B → extended_coordinate_values _ B * q.mapMatrix P = q.mapMatrix P * extended_coordinate_values _ B :=
    fun B h => by rw [← map_extended_coordinates q, ← map_mul, up B h, map_mul]
  have pu : ∀ X ∈ Submodule.span v.V (extended_coordinate_values v.V '' {z | ∀ C, extended_coordinate_values v.V C * P = P * extended_coordinate_values v.V C → C * z = z * C}),
      extended_coordinate_values _ (u (p ^ (j + s))) * q.mapMatrix X = q.mapMatrix X * extended_coordinate_values _ (u (p ^ (j + s))) := fun X h => by
    induction h using Submodule.span_induction with
    | mem X h =>
      obtain ⟨Z, h, rfl⟩ := h
      rw [map_extended_coordinates, ← map_mul, ← map_mul, cast_eq_of_congruence z (exists_common_valuation_denominator Z (fun x => (h _ (up _ (definable_exists_finite_coefficient_data x))).symm) _ complex_block_matrix)]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, mul_add, add_mul, a, b]
    | smul r X _ a =>
      rw [show q.mapMatrix (r • X) = q r • q.mapMatrix X from Matrix.ext fun k k' => map_mul q r (X k k'), mul_smul_comm, smul_mul_assoc, a]
  have := (sum_imaginary_smul_eq _).1 (exists_quartic_duplication_matrix (cast_eq_of_congruence z (wf.inv _ complex_block_matrix).2) h2 (fun x => cast_eq_of_congruence z (wf.exists_integral_commutator_expansion _ complex_block_matrix x).1) hd (pu _ (flat P)) (exi_145 _ (normal_level_polynomial_bound _ _ _ _ H.2.1 ite_101 f))
    (exi_145 _ (normal_level_polynomial_bound _ _ _ _ b ist_101 f')) (fun k => exi_145 _ (by have := definable_exists_finite_coefficient_data (Pi.single k 1); rwa [ad_single_eq_structure_matrix_1] at this)) hs (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨d, d', m, s, -, o⟩ := exists_alg_equiv_of_fixed_values (j + s) γ g
      rw [one_mul] at o
      exact ⟨d, d', _, dg d _, off _ _ (by rw [map_one]; exact m.2), ope_100 _ _ s, off _ _ (by rw [map_mul, map_mul]; exact o)⟩)) l
  choose w h_mem_587 weighted_idempotent_presentation using this
  choose B eB using (wf.cyclotomic_exponents_compatible (p ^ j) _ complex_block_matrix (pow_dvd_pow p (Nat.le_add_right j s))).1 l
  have y : ((extended_coordinate_values ℂ ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (scaled_mul_mem_filtration D.L ℤ).det) • (((p ^ i : ℕ) : ℤ) • u (p ^ (j + s)) - Δ)) *
      v.V.subtype.mapMatrix P) *ᵥ x) l = p ^ (j + s) * ∑ r, w r * x r := by
    simp only [mulVec, dotProduct, weighted_idempotent_presentation]
    simp only [Finset.mul_sum, mul_assoc]
  rw [← mulVec_mulVec, eva_104 x intermediate_field_data_1, mulVec_smul, map_zsmul, map_sub, map_zsmul, ← map_extended_coordinates (Rat.castHom ℂ) Δ, f, map_zsmul, ← smul_sub, smul_smul,
    smul_mulVec, smul_smul, mul_comm m, Pi.smul_apply, zsmul_eq_mul, sub_mulVec, Pi.sub_apply] at y
  have y' : (extended_coordinate_values ℂ (u (p ^ j) - u (p ^ (j + s))) *ᵥ x) l = p ^ j * ∑ r, B r * x r := by
    simp [mulVec, dotProduct, eB, Finset.mul_sum, mul_assoc, -Matrix.sub_apply, -map_sub]
  rw [map_sub, sub_mulVec, Pi.sub_apply] at y'
  refine ⟨_, sub_mem (neg_mem (mul_mem sum_mul_map_sub_sum (sum_mem (t := Finset.univ) fun r _ => mul_mem (h_mem_587 r) (xV r))))
    (sum_mem (t := Finset.univ) fun r _ => mul_mem (intCast_mem _ (B r)) (xV r)), ?_⟩
  rw [show intermediate_field_of_polynomial_hypotheses (δ - pairing_condition_of_abs_det_le (u (p ^ j))) = (Rat.castHom ℂ).mapMatrix δ - extended_coordinate_values ℂ (u (p ^ j)) from (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans
    (congrArg _ (map_extended_coordinates (Rat.castHom ℂ) _)), sub_mulVec, Pi.sub_apply]
  have C0 := Int.cast_ne_zero (α := ℂ).2 C0
  generalize ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (scaled_mul_mem_filtration D.L ℤ).det * (p ^ i : ℕ) * m : ℤ) : ℂ) = C at y C0
  linear_combination -C⁻¹ * y - y' + (((extended_coordinate_values ℂ (u (p ^ (j + s)))) *ᵥ x) l - ((Rat.castHom ℂ).mapMatrix δ *ᵥ x) l) * inv_mul_cancel₀ C0

end finite_scale_index.ValuationLinearAlgebra.IntegralIdeals
