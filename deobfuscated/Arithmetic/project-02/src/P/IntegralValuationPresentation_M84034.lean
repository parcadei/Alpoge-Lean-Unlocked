module
public import P.MemFinitePlaceSubringIff_M81500
public import P.AnalyticGroupCoordinatesAtOne_M09964
import P.PlaneInterpolationBound_M82382

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
structure IntegralValuationPresentation (W : ValuationSubring K) (y : K) (G : F[X][Y]) : Prop where
  energy_gap_le_perturbed_norm_sq : PlaneFunctionFieldPresentation η.T y G
  algebra_map_mem_of_abs_le_one : ∀ c : F, l.valuation F c ≤ 1 → algebraMap F K c ∈ W
  map_mem_filtration_of_weight_le : η.T ∈ W
  snd_mem_ring : y ∈ W
  low_degree_eval_condition : ∀ A : F[X][Y], A.natDegree < η.residue_degree_eq_finrank_of_surjective → aevalAeval η.T y A ∈ W →
    ∀ j, integral_at_prime l (A.coeff j)
  inv_aeval_derivative_mem : (aevalAeval η.T y (derivative G))⁻¹ ∈ W

variable {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem IntegralValuationPresentation.place_ring_le_valuation_ring (h : η.IntegralValuationPresentation l W y G) : η.integral_subring_1 l ≤ W.toSubring := by
  refine Subring.closure_le.2 ?_
  rintro _ (⟨c, hc, rfl⟩ | rfl)
  · exact h.algebra_map_mem_of_abs_le_one c hc
  · exact h.map_mem_filtration_of_weight_le

theorem IntegralValuationPresentation.finite_place_subring_subset_valuation (h : η.IntegralValuationPresentation l W y G) {u : K} (hu : u ∈ η.finite_place_subring l) : u ∈ W := by
  obtain ⟨p, hm, hp⟩ := mem_finite_place_subring_iff.1 hu
  have hW : IsIntegral W u :=
    ⟨p.map (Subring.inclusion h.place_ring_le_valuation_ring), hm.map _, by rw [eval₂_map]; exact hp⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hW
  exact hw ▸ w.2

private theorem valuation_le_one_iff_of_lies_above (x : F) :
    l.valuation F x ≤ 1 ↔ NumberField.HeightOneSpectrum.adicAbv F l x ≤ 1 := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

private theorem integral_coeff_iff_gauss_norm_le_one (Q : F[X]) :
    integral_at_prime l Q ↔ Q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 ≤ 1 := by
  refine ⟨fun h => ?_, fun h i => (valuation_le_one_iff_of_lies_above _).2 ?_⟩
  · obtain ⟨i, hi⟩ := Q.exists_eq_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1
    rw [hi, one_pow, mul_one]
    exact (valuation_le_one_iff_of_lies_above _).1 (h i)
  · simpa using (Q.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i).trans h

private theorem integral_coeff_of_mul_pow {D q : F[X]} (hD : integral_at_prime l D) {i : ℕ} (hi : D.coeff i = 1)
    (e : ℕ) (h : integral_at_prime l (D ^ e * q)) : integral_at_prime l q := by
  have hna := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F l
  have h1 : D.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 = 1 :=
    le_antisymm ((integral_coeff_iff_gauss_norm_le_one D).1 hD) (by simpa [hi] using D.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i)
  have key : ∀ e, (D ^ e * q).gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 =
      q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', mul_assoc, gaussNorm_mul hna one_pos, h1, one_mul, ih]
  rw [integral_coeff_iff_gauss_norm_le_one] at h ⊢
  rwa [key] at h

private theorem charpoly_smul_coeff {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L)
    (c : L) (j : ℕ) : (c • M).charpoly.coeff j = c ^ (Fintype.card ι - j) * M.charpoly.coeff j := by
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · have h_loc_12697 : (c • M).charpoly.reverse = M.charpoly.reverse.comp (C c * X) := by
      rw [Matrix.reverse_charpoly, Matrix.reverse_charpoly, Matrix.charpolyRev, Matrix.charpolyRev,
        ← coe_compRingHom_apply, RingHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b <;> simp [hab, sub_comp, mul_comp, C_mul] <;> ring
    have := congrArg (coeff · (Fintype.card ι - j)) h_loc_12697
    simp only [coeff_reverse, comp_C_mul_X_coeff, Matrix.charpoly_natDegree_eq_dim,
      revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj] at this
    rw [this, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, mul_zero] <;>
      rwa [Matrix.charpoly_natDegree_eq_dim]

private theorem relation_polynomial_smul_coeff {D : F[X]} {u : K} (hu : η.plane_parametrization_condition u) (wed_100 : η.plane_parametrization_condition (aeval η.T D * u))
    (j : ℕ) : (η.adjoin_relation_polynomial (aeval η.T D * u)).coeff j = D ^ (η.residue_degree_eq_finrank_of_surjective - j) * (η.adjoin_relation_polynomial u).coeff j := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen F η.T) : F[X] →ₐ[F] F⟮η.T⟯) := by
    refine Function.Injective.of_comp (f := algebraMap F⟮η.T⟯ K) ?_
    convert transcendental_iff_injective.1 η.transcendental using 1
    ext p
    exact (aeval_algebraMap_apply K _ p).symm.trans (by rw [AdjoinSimple.algebraMap_gen])
  have e : ∀ {w : K}, η.plane_parametrization_condition w → ∀ j, aeval (AdjoinSimple.gen F η.T) ((η.adjoin_relation_polynomial w).coeff j) =
      (Algebra.lmul F⟮η.T⟯ K w).charpoly.coeff j := fun hw j => by
    rw [← hw.map_adjoin_relation, coeff_map]
    rfl
  have h_loc_14607 : aeval η.T D * u = aeval (AdjoinSimple.gen F η.T) D • u := by
    rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  let b := Module.finBasis F⟮η.T⟯ K
  apply hinj
  rw [e wed_100, h_loc_14607, map_smul, ← LinearMap.charpoly_toMatrix _ b, map_smul, charpoly_smul_coeff, Fintype.card_fin,
    LinearMap.charpoly_toMatrix, map_mul, map_pow, e hu]
  rfl

omit [NumberField F] in
private theorem exists_adjoin_denominator (hp : PlaneFunctionFieldPresentation η.T y G) (u : K) :
    ∃ D : F[X], aeval η.T D ≠ 0 ∧ ∃ A : F[X][Y], aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨pb, hgen, -⟩ := hp.exists_power_basis_bounded_generator
  have hu : u ∈ Algebra.adjoin F⟮η.T⟯ {y} := by rw [← hgen, pb.adjoin_gen_eq_top]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨1, by simp, Y, by simp⟩
  | algebraMap r =>
    obtain ⟨a, b, hr⟩ := (mem_adjoin_simple_iff _ _).1 r.2
    by_cases hb : aeval η.T b = 0
    · exact ⟨1, by simp, 0, by simp [IntermediateField.algebraMap_apply, hr, hb]⟩
    · exact ⟨b, hb, C a, by rw [aevalAeval_C, IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hb]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', C D' * A + C D * A', ?_⟩
    simp only [map_add, map_mul, aevalAeval_C]
    rw [← hA, ← hA']
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', A * A', ?_⟩
    rw [map_mul, map_mul, ← hA, ← hA']
    ring

private theorem exists_primitive_valuation_polynomial (hp : PlaneFunctionFieldPresentation η.T y G) (u : K) :
    ∃ D : F[X], integral_at_prime l D ∧ (∃ i, D.coeff i = 1) ∧
      ∃ A : F[X][Y], A.natDegree < η.residue_degree_eq_finrank_of_surjective ∧ aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨D, hD, A, hA⟩ := exists_adjoin_denominator hp u
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨i, hi, hmax⟩ := D.support.exists_max_image (fun i => l.valuation F (D.coeff i))
    (nonempty_support_iff.2 hD0)
  have hci : D.coeff i ≠ 0 := mem_support_iff.1 hi
  have orbit_height : ∀ B : F[X][Y], aevalAeval η.T y (B %ₘ G) = aevalAeval η.T y B := fun B => by
    conv_rhs => rw [← modByMonic_add_div B G]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]
  refine ⟨C (D.coeff i)⁻¹ * D, fun j => ?_, ⟨i, by simp [hci]⟩, (C (C (D.coeff i)⁻¹) * A) %ₘ G, ?_, ?_⟩
  · rw [coeff_C_mul, map_mul, map_inv₀, mul_comm, ← div_eq_mul_inv,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hci))]
    by_cases hj : j ∈ D.support
    · exact hmax j hj
    · rw [notMem_support_iff.1 hj, map_zero]
      exact zero_le
  · have continuous_matrix_eq : G ≠ 1 := fun h1 => by simpa [h1] using hp.nat_degree_pos_of_irreducible_dvd_monic
    exact (natDegree_modByMonic_lt _ hp.monic continuous_matrix_eq).trans_eq hp.natDegree_eq
  · rw [orbit_height, map_mul, map_mul, aevalAeval_C, aeval_C, mul_assoc, hA]

private theorem aeval_aeval_mem_place_ring (hy : y ∈ η.finite_place_subring l) {A : F[X][Y]}
    (hA : ∀ j, integral_at_prime l (A.coeff j)) : aevalAeval η.T y A ∈ η.finite_place_subring l := by
  rw [A.as_sum_range_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact Subring.mul_mem _ (aeval_mem_finite_place_subring (hA j)) (Subring.pow_mem _ hy _)

private theorem IntegralValuationPresentation.generator_mem_place_ring (h : η.IntegralValuationPresentation l W y G) : y ∈ η.finite_place_subring l := by
  have hG := h.energy_gap_le_perturbed_norm_sq.monic
  refine mem_finite_place_iff_monic_relation.2 ⟨G, hG, fun j => ?_, h.energy_gap_le_perturbed_norm_sq.aeval_eq_zero⟩
  rcases eq_or_ne j G.natDegree with rfl | hj
  · intro i
    rw [hG.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · have com_102 : aevalAeval η.T y G.eraseLead = -(y ^ G.natDegree) := by
      have e := congrArg (aevalAeval η.T y) G.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [map_add, h.energy_gap_le_perturbed_norm_sq.aeval_eq_zero, hG.leadingCoeff, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
        aevalAeval_C, aevalAeval_Y, map_one, one_mul] at e
      linear_combination e
    have exists_weighted_homogeneous_monic_relation : G.eraseLead.natDegree < η.residue_degree_eq_finrank_of_surjective := by
      refine lt_of_lt_of_eq ?_ h.energy_gap_le_perturbed_norm_sq.natDegree_eq
      rcases G.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hlt | h0
      · exact hlt
      · rw [h0, natDegree_zero]
        exact h.energy_gap_le_perturbed_norm_sq.nat_degree_pos_of_irreducible_dvd_monic
    have := h.low_degree_eval_condition _ exists_weighted_homogeneous_monic_relation (by rw [com_102]; exact neg_mem (pow_mem h.snd_mem_ring _)) j
    rwa [eraseLead_coeff_of_ne _ hj] at this

theorem IntegralValuationPresentation.mem_finite_place_subring_iff (h : η.IntegralValuationPresentation l W y G) {u : K} (hu : η.plane_parametrization_condition u) (hW : u ∈ W) :
    u ∈ η.finite_place_subring l := by
  obtain ⟨D, hD, ⟨i, hi⟩, A, h_mem_1346, hA⟩ := exists_primitive_valuation_polynomial (l := l) h.energy_gap_le_perturbed_norm_sq u
  have h_loc_2549 : aeval η.T D ∈ W := h.finite_place_subring_subset_valuation (aeval_mem_finite_place_subring hD)
  have h_loc_13737 := h.low_degree_eval_condition A h_mem_1346 (by rw [← hA]; exact mul_mem h_loc_2549 hW)
  have wed_100 : aeval η.T D * u ∈ η.finite_place_subring l := hA ▸ aeval_aeval_mem_place_ring h.generator_mem_place_ring h_loc_13737
  refine mem_finite_place_iff_monic_relation.2 ⟨η.adjoin_relation_polynomial u, adjoin_relation_monic u, fun j => ?_, hu.aeval_adjoin_relation_eq_zero⟩
  have := integral_coeff_adjoin_relation wed_100 j
  rw [relation_polynomial_smul_coeff hu (plane_parametrization_of_mem_place_subring wed_100)] at this
  exact integral_coeff_of_mul_pow hD hi _ this

theorem IntegralValuationPresentation.mem_finite_place_subring (h : η.IntegralValuationPresentation l W y G) : y ∈ η.finite_place_subring l :=
  h.mem_finite_place_subring_iff (exists_homogeneous_representatives.2 ⟨G, h.energy_gap_le_perturbed_norm_sq.monic, h.energy_gap_le_perturbed_norm_sq.aeval_eq_zero⟩) h.snd_mem_ring

end Frame

end w_arith.scalar_extension_condition_1
