import P.AffineRatioCoverBounds_M31453

namespace w_arith.UniformTestBounds
namespace ValuationSubmodule_1
open has_bounded_polynomial_representation.V IsLocalRing WithZero
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem residue_sum_smul_2 (V : ValuationExtensionWithFrame L W) {ι : Type} (s : Finset ι) (a : ι → W) {e : ι → L} (he : ∀ i, e i ∈ V.V) :
    V.dist_le_of_rare_residue_error (∑ i ∈ s, (a i : K) • e i) = ∑ i ∈ s, residue W (a i) • V.dist_le_of_rare_residue_error (e i) := by
  have m : ∀ i, (a i : K) • e i ∈ V.V := fun i => by
    rw [Algebra.smul_def]; exact mul_mem ((V.above _).2 (a i).2) (he i)
  induction s using Finset.induction_on with
  | empty => simp [V.ad_mul_vec_eq_zero_map]
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, V.residue_reduction_add (m i) (sum_mem fun j _ => m j), ih, Algebra.smul_def,
      Algebra.smul_def, V.reduce_prime_pow_mul ((V.above _).2 (a i).2) (he i), V.map_algebra_map_eq_algebra_map_residue]

section Field
variable [IsAlgClosed K] [Mie_100 K L]

theorem coordinate_pow_mem_of_homogeneous_system (pair_eq_code_of_equality : f ≠ 0) (P : PadicComplexValuation K L) : P.1 f ≤ 1 ∧ (exists_monic_division_degree_bound K f)⁻ P = 0 ∨ 1 < P.1 f ∧ exp ((exists_monic_division_degree_bound K f)⁻ P) = P.1 f := by
  have := inverse_degree_bound_condition (k := K) pair_eq_code_of_equality P
  refine (le_or_gt (P.1 f) 1).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, by rwa [max_eq_right h.le] at this⟩
  rwa [max_eq_left h, ← exp_zero, exp_inj] at this

theorem mem_residue_set_of_plane_le (pair_eq_code_of_equality : f ≠ 0) : f ∈ galois_double_theta_translate (exists_monic_division_degree_bound K f)⁻ := mem_divisor_space_iff.2 fun P => inverse_degree_bound_condition (k := K) pair_eq_code_of_equality P ▸ le_max_right _ _

theorem presentation_support_restriction (pair_eq_code_of_equality : f ≠ 0) {D : Isr_100 K L} {y : L} (h : y ∈ galois_double_theta_translate (D + (exists_monic_division_degree_bound K f)⁻)) (h' : f * y ∈ galois_double_theta_translate (D + (exists_monic_division_degree_bound K f)⁻)) :
    y ∈ galois_double_theta_translate D := mem_divisor_space_iff.2 fun P => by
  rcases coordinate_pow_mem_of_homogeneous_system pair_eq_code_of_equality P with ⟨-, e⟩ | ⟨l, e⟩
  · simpa only [Finsupp.add_apply, e, add_zero] using mem_divisor_space_iff.1 h P
  · have := mem_divisor_space_iff.1 h' P
    rw [Finsupp.add_apply, exp_add, e, map_mul, mul_comm] at this
    exact le_of_mul_le_mul_right this (zero_lt_one.trans l)

theorem bound (pair_eq_code_of_equality : f ≠ 0) {x : L} (h : ∀ P : PadicComplexValuation K L, P.1 f ≤ 1 → P.1 x ≤ 1) : ∃ n : ℕ, x ∈ galois_double_theta_translate (n • (exists_monic_division_degree_bound K f)⁻) := by
  obtain ⟨E, -, hE⟩ := exists_effective_divisor (k := K) x
  obtain ⟨M, hM⟩ := E.finite_range.bddAbove
  refine ⟨M.toNat, mem_divisor_space_iff.2 fun P => ?_⟩
  rw [Finsupp.smul_apply]
  rcases coordinate_pow_mem_of_homogeneous_system pair_eq_code_of_equality P with ⟨l, e⟩ | ⟨l, e⟩
  · rw [e, smul_zero]; exact h P l
  · rw [← e, ← exp_zero, exp_lt_exp] at l
    refine (mem_divisor_space_iff.1 hE P).trans (exp_le_exp.2 ((hM ⟨P, rfl⟩).trans ?_))
    rw [nsmul_eq_mul]
    nlinarith [Int.self_le_toNat M, Int.natCast_nonneg M.toNat]

theorem split [CharZero K] (h : NormalizedMomentBounds) (pair_eq_code_of_equality : f ≠ 0) {D : Isr_100 K L} (hD : 2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) - 1 ≤ D.degree) {x : L}
    (hx : x ∈ galois_double_theta_translate (D + (exists_monic_division_degree_bound K f)⁻ + (exists_monic_division_degree_bound K f)⁻)) : ∃ b ∈ galois_double_theta_translate (D + (exists_monic_division_degree_bound K f)⁻), x - f * b ∈ galois_double_theta_translate (D + (exists_monic_division_degree_bound K f)⁻) := by
  obtain ⟨b, hb, hα⟩ := (h K L).2 (D + (exists_monic_division_degree_bound K f)⁻) D (le_add_of_nonneg_right (negPart_nonneg _)) hD
    (fun P => if P.1 f ≤ 1 then 0 else x / f) fun P => by
      rcases coordinate_pow_mem_of_homogeneous_system pair_eq_code_of_equality P with ⟨l, e⟩ | ⟨l, e⟩
      · simp [l]
      · have := mem_divisor_space_iff.1 hx P
        rw [Finsupp.add_apply, exp_add, e] at this
        simpa only [l.not_ge, ite_false, map_div₀, div_le_iff₀ (zero_lt_one.trans l)] using this
  refine ⟨b, hb, mem_divisor_space_iff.2 fun P => ?_⟩
  rcases coordinate_pow_mem_of_homogeneous_system pair_eq_code_of_equality P with ⟨l, e⟩ | ⟨l, e⟩
  · refine P.1.map_sub_le (by simpa only [Finsupp.add_apply, e, add_zero] using mem_divisor_space_iff.1 hx P) ?_
    simpa using mul_le_mul' l (mem_divisor_space_iff.1 hb P)
  · have := hα P
    simp only [Pi.sub_apply, l.not_ge, ite_false] at this
    rw [show x - f * b = (x / f - b) * f by field_simp, map_mul, Finsupp.add_apply, exp_add, e]
    exact mul_le_mul' this le_rfl

end Field

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L] (h : ResidueSeparation) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem exists_local_analytic_factorization (hf : Transcendental K f) (E : Submodule K L) [FiniteDimensional K E] (b : L)
    (H : ∀ (l : K), ∀ u ∈ E, W.valuation l < 1 → (∀ V ∈ exists_bounded_irreducible_cover W f, l • (b - u) ∈ V.V) →
      ∃ u' ∈ E, ∀ V ∈ exists_bounded_irreducible_cover W f, u' ∈ V.V ∧ V.dist_le_of_rare_residue_error u' = V.dist_le_of_rare_residue_error (l • (b - u))) :
    ∃ u ∈ E, ∀ V ∈ exists_bounded_irreducible_cover W f, b - u ∈ V.V := by
  by_cases hb : b ∈ E
  · exact ⟨b, hb, fun V _ => by simp⟩
  obtain ⟨l, analytic_at_of_local_condition, hl⟩ := E.exists_dual_map_eq_bot_of_notMem hb inferInstance
  have hl : ∀ u ∈ E, l u = 0 := fun u hu => hl.le ⟨u, hu, rfl⟩
  obtain ⟨e, -, sp, ind, he⟩ := h.lattice K L W hW f hf (E ⊔ K ∙ b) inferInstance
  have mul_idempotent_both := fun i => (he (e i)).1 ⟨Pi.single i 1, fun j => by
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have : ∃ j, l (e j) ≠ 0 := by
    by_contra! z
    have : Submodule.span K (Set.range e) ≤ LinearMap.ker l := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact z j)
    exact analytic_at_of_local_condition (this (sp.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
  obtain ⟨j, hj⟩ := this
  obtain ⟨i, -, top⟩ := Finset.univ.exists_max_image (fun i => W.valuation (l (e i))) ⟨j, Finset.mem_univ j⟩
  have i0 : W.valuation (l (e i)) ≠ 0 := fun z => hj (by simpa [z] using top j (Finset.mem_univ j))
  obtain ⟨u, hu, _, hc, eq⟩ := Submodule.mem_sup.1 (mul_idempotent_both i).1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have c0 : c ≠ 0 := fun z => i0 (by simp [← eq, z, hl u hu])
  have m : -(c⁻¹ • u) ∈ E := E.neg_mem (E.smul_mem _ hu)
  have eq' : c • (b - -(c⁻¹ • u)) = e i := by rw [← eq, sub_neg_eq_add, smul_add, smul_inv_smul₀ c0, add_comm]
  rcases lt_or_ge (W.valuation c) 1 with lt | ge
  · obtain ⟨u', hu', r⟩ := H c _ m lt (eq' ▸ (mul_idempotent_both i).2)
    rw [eq'] at r
    obtain ⟨a, ha, complex_linear_part_basis⟩ := (he (e i - u')).2 ⟨sub_mem (mul_idempotent_both i).1 (Submodule.mem_sup_left hu'),
      fun V mem_range_iff_mul_vec_eq => sub_mem ((mul_idempotent_both i).2 V mem_range_iff_mul_vec_eq) (r V mem_range_iff_mul_vec_eq).1⟩
    have z := Fintype.linearIndependent_iff.1 ind (fun j => residue W ⟨a j, ha j⟩) (funext fun V => by
      have := residue_sum_smul_2 V.1 Finset.univ (fun j => ⟨a j, ha j⟩) fun j => (mul_idempotent_both j).2 _ V.2
      rw [← complex_linear_part_basis, V.1.red_sub ((mul_idempotent_both i).2 _ V.2) (r _ V.2).1, (r _ V.2).2, sub_self] at this
      simpa using this.symm)
    have := congrArg l complex_linear_part_basis
    rw [map_sub, hl u' hu', sub_zero, map_sum] at this
    refine absurd (congrArg W.valuation this) (ne_of_gt (W.valuation.map_sum_lt i0 fun j _ => ?_))
    have lt := (W.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 (z j))
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_mul' le_rfl (top j (Finset.mem_univ j))).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 i0) lt)
  · refine ⟨_, m, fun V mem_range_iff_mul_vec_eq => ?_⟩
    rw [(eq_inv_smul_iff₀ c0).2 eq', Algebra.smul_def]
    refine mul_mem ((V.above _).2 ((W.valuation_le_one_iff _).1 ?_)) ((mul_idempotent_both i).2 V mem_range_iff_mul_vec_eq)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ ge

theorem residue_derivation_span_bound {c c' : ResidueDerivationData_1 W f} (ht : ∀ O, c'.t O = c.t O * if f ∈ O then 1 else f)
    (hE : ∀ V ∈ exists_bounded_irreducible_cover W f, c'.E V = c.E V + (exists_monic_division_degree_bound (ResidueField W) (V.dist_le_of_rare_residue_error f))⁻) {y y' : ∀ V : ValuationExtensionWithFrame L W, V.extended_coordinate_values}
    (e : ∀ V ∈ exists_bounded_irreducible_cover W f, y' V = V.dist_le_of_rare_residue_error f * y V) (hy : c'.extension_values_compatible y) (hy' : c'.extension_values_compatible y') : c.extension_values_compatible y := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  have pair_eq_code_of_equality : ∀ V ∈ exists_bounded_irreducible_cover W f, V.dist_le_of_rare_residue_error f ≠ 0 := fun V m z => ((hV V).2.2.1 f).1 m (z ▸ isAlgebraic_zero)
  refine ⟨fun V m => ?_, fun b b' m m' q => ?_⟩
  · obtain ⟨_, -⟩ := hV V
    exact presentation_support_restriction (pair_eq_code_of_equality V m) (hE V m ▸ hy.1 V m) (hE V m ▸ e V m ▸ hy'.1 V m)
  by_cases n : f ∈ b.exists_column_choice_for_det_product f
  · have := hy.2 b b' m m' q
    rwa [ht, ht, ite_eq_left n, ite_eq_left (q ▸ n), mul_one, mul_one] at this
  · have := hy'.2 b b' m m' q
    rwa [ht, ht, ite_eq_right n, ite_eq_right (q ▸ n), e _ m, e _ m', mul_comm _ f, mul_comm _ f,
      b.1.reduce_prime_pow_mul m.1 ((b.1.V.valuation_le_one_iff _).1 (c.unit b m).le),
      b'.1.reduce_prime_pow_mul m'.1 ((b'.1.V.valuation_le_one_iff _).1 (c.unit b' m').le), mul_div_mul_left _ _ (pair_eq_code_of_equality _ m),
      mul_div_mul_left _ _ (pair_eq_code_of_equality _ m')] at this

variable {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

theorem residue_degree_eq_finrank_of_surjective (c : ResidueDerivationData_1 W f) (hc : ∀ V ∈ exists_bounded_irreducible_cover W f, 2 * V.g - 1 + ν.filtration_data_of_injective_cast V ≤ (c.E V).degree) :
    2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) - 1 ≤ c.D.degree := by
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  have e := (h.exact K L W hW f m Q ν).2.2.1 c
  have n := ν.count
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at e n
  have s := Finset.card_eq_sum_card_fiberwise (f := fun b : PolynomialIdentityWitness L W => b.1) (s := ν.N) (t := fin.toFinset)
    fun b hb => fin.mem_toFinset.2 (ν.on b hb)
  have : ∑ V ∈ fin.toFinset, (2 * V.g - 2 + ν.filtration_data_of_injective_cast V) < ∑ V ∈ fin.toFinset, (c.E V).degree :=
    Finset.sum_lt_sum_of_nonempty (fin.toFinset_nonempty.2 ne) fun V m => by
      have := hc V (fin.mem_toFinset.1 m); omega
  rw [Finset.sum_add_distrib] at this
  have : (ν.N.card : ℤ) = ∑ V ∈ fin.toFinset, ν.filtration_data_of_injective_cast V := by rw [s]; simp [TranscendentalPlaceData.filtration_data_of_injective_cast]
  omega

theorem con_101 (c : ResidueDerivationData_1 W f) (hc : ∀ V ∈ exists_bounded_irreducible_cover W f, 2 * V.g - 1 + ν.filtration_data_of_injective_cast V ≤ (c.E V).degree) {x : L}
    (hx : x ∈ galois_double_theta_translate (c.D + (exists_monic_division_degree_bound K f)⁻ + (exists_monic_division_degree_bound K f)⁻)) (homogeneous_relation_matrix : ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) :
    ∃ b ∈ galois_double_theta_translate (c.D + (exists_monic_division_degree_bound K f)⁻), x - f * b ∈ galois_double_theta_translate (c.D + (exists_monic_division_degree_bound K f)⁻) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, b ∈ V.V := by
  have pair_eq_code_of_equality : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨sec, ⟨p, pt, map_polynomial_coefficients_2, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨c', ht, hD, hE⟩ := add c p 1
  simp only [one_smul, zpow_one, pt, map_polynomial_coefficients_2] at ht hD hE
  obtain ⟨b, hb, ha⟩ := split h.exists_nonsingular_derivative_matrix pair_eq_code_of_equality (residue_degree_eq_finrank_of_surjective h hW ν c hc) hx
  have m₁ : ∀ u ∈ galois_double_theta_translate c.D, b - u ∈ galois_double_theta_translate (c.D + (exists_monic_division_degree_bound K f)⁻) := fun u hu =>
    sub_mem hb (theta_translate_mono (le_add_of_nonneg_right (negPart_nonneg _)) hu)
  have m₂ : ∀ u ∈ galois_double_theta_translate c.D, x - f * (b - u) ∈ galois_double_theta_translate (c.D + (exists_monic_division_degree_bound K f)⁻) := fun u hu => by
    convert add_mem ha (mul_mem_divisor_space_add hu (mem_residue_set_of_plane_le pair_eq_code_of_equality)) using 1; ring
  obtain ⟨u, hu, r⟩ := exists_local_analytic_factorization h hW ν.tr (galois_double_theta_translate c.D) b fun l u hu lt r => by
    have scaled_det_eq_of_mem_span : ∀ V : ValuationExtensionWithFrame L W, algebraMap K L l ∈ V.V := fun V => (V.above l).2 ((W.valuation_le_one_iff _).1 lt.le)
    refine h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V mem_range_iff_mul_vec_eq _ => hc V mem_range_iff_mul_vec_eq) _
      (residue_derivation_span_bound h hW ht (fun V mem_range_iff_mul_vec_eq => pE V mem_range_iff_mul_vec_eq ▸ hE V) (fun V mem_range_iff_mul_vec_eq => ?_)
        ((sec c').2 _ (hD ▸ Submodule.smul_mem _ l (m₁ u hu)) r).2
        ((sec c').2 (f * l • (b - u) - algebraMap K L l * x) ?_ fun V mem_range_iff_mul_vec_eq =>
          sub_mem (mul_mem mem_range_iff_mul_vec_eq.1 (r V mem_range_iff_mul_vec_eq)) (mul_mem (scaled_det_eq_of_mem_span V) (homogeneous_relation_matrix V mem_range_iff_mul_vec_eq))).2)
    · rw [V.red_sub (mul_mem mem_range_iff_mul_vec_eq.1 (r V mem_range_iff_mul_vec_eq)) (mul_mem (scaled_det_eq_of_mem_span V) (homogeneous_relation_matrix V mem_range_iff_mul_vec_eq)), V.reduce_prime_pow_mul mem_range_iff_mul_vec_eq.1 (r V mem_range_iff_mul_vec_eq),
        V.reduce_prime_pow_mul (scaled_det_eq_of_mem_span V) (homogeneous_relation_matrix V mem_range_iff_mul_vec_eq), V.map_algebra_map_eq_algebra_map_residue ⟨l, (V.above l).1 (scaled_det_eq_of_mem_span V)⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 lt), map_zero, zero_mul, sub_zero]
    · rw [hD]
      convert Submodule.smul_mem _ (-l) (m₂ u hu) using 1
      simp only [Algebra.smul_def, map_neg]; ring
  exact ⟨_, m₁ u hu, m₂ u hu, r⟩

end ValuationSubmodule_1
open ValuationSubmodule_1 has_bounded_polynomial_representation.V

theorem generation_of_residue_separation (h : ResidueSeparation) : Generate_1 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hd x hx
  have pair_eq_code_of_equality : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, top, cl, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨hx', homogeneous_relation_matrix⟩ := (cl x).1 hx
  obtain ⟨n, hn⟩ := bound pair_eq_code_of_equality ((top x).1 hx')
  have pos : 0 ≤ (exists_monic_division_degree_bound K f)⁻ := negPart_nonneg _
  replace hn : x ∈ galois_double_theta_translate ((n + 2) • (exists_monic_division_degree_bound K f)⁻) := theta_translate_mono (nsmul_le_nsmul_left pos (by omega)) hn
  clear hx hx'
  obtain ⟨-, ⟨p, -, map_polynomial_coefficients_2, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  induction n generalizing x with
  | zero => exact coordinate_mem_generated_field ⟨hn, homogeneous_relation_matrix⟩
  | succ n ih =>
    obtain ⟨c, -, hD, hE⟩ := add p p n
    have e : c.D + (exists_monic_division_degree_bound K f)⁻ = (n + 2) • (exists_monic_division_degree_bound K f)⁻ := by rw [hD, map_polynomial_coefficients_2, natCast_zsmul, add_smul, two_smul]; abel
    obtain ⟨b, hb, ha, combine_algebra_blocks⟩ := con_101 h hW ν c (fun V mem_range_iff_mul_vec_eq => by
      rw [hE, pE V mem_range_iff_mul_vec_eq, map_add]
      exact le_add_of_le_of_nonneg (hd V mem_range_iff_mul_vec_eq) (ValuationExtension_1.degree_nonneg_of_effective (smul_nonneg (by simp) (negPart_nonneg _))))
      (by rw [e, ← succ_nsmul]; exact hn) homogeneous_relation_matrix
    rw [e] at ha hb
    have matrix_coordinate_polynomial_of_nondegenerate : f ∈ galois_double_theta_translate (2 • (exists_monic_division_degree_bound K f)⁻) := theta_translate_mono (by rw [two_smul]; exact le_add_of_nonneg_right pos) (mem_residue_set_of_plane_le pair_eq_code_of_equality)
    simpa using add_mem (ih (fun V mem_range_iff_mul_vec_eq => sub_mem (homogeneous_relation_matrix V mem_range_iff_mul_vec_eq) (mul_mem mem_range_iff_mul_vec_eq.1 (combine_algebra_blocks V mem_range_iff_mul_vec_eq))) ha)
      (mul_mem (coordinate_mem_generated_field (x := f) (by exact ⟨matrix_coordinate_polynomial_of_nondegenerate, fun V mem_range_iff_mul_vec_eq => mem_range_iff_mul_vec_eq.1⟩)) (ih combine_algebra_blocks hb))

end w_arith.UniformTestBounds
