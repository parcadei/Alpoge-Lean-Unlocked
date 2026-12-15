module
public import P.ExistsColumnChoiceForDetProduct_M10995
public import P.FrobeniusScalingOfPowMemSubring_M79967
public import P.HeightSubModularConstant_M75586
public import P.FinrankMulHeightEqPlaceSum_M82330
public import P.FiniteOrderSupport_M34248
public import P.ProdPowMultEqProdComplexEmbeddings_M18835

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace PrimeValuations.I
open H A
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]

def integral_matrix_candidates (p : ℕ) (τ : ℍ) : Set ℂ := {z | z ^ 3 = modular_discriminant τ} ∪ {z | z ^ 2 = modular_discriminant τ - 1728} ∪ (invariant_form_matrix p · τ) '' {a | a ≠ 0}

theorem finite_integral_matrix_candidates (τ : ℍ) : (integral_matrix_candidates p τ).Finite :=
  have h : ∀ (n : ℕ) (t : ℂ), {z | z ^ (n + 1) = t}.Finite := fun n t =>
    (Polynomial.nthRoots (n + 1) t).finite_toSet.subset fun _ => (Polynomial.mem_nthRoots n.succ_pos).2
  ((h 2 _).union (h 1 _)).union (Set.toFinite _)

theorem integral_of_mem_matrix_candidates {τ : ℍ} (h : IsIntegral ℚ (modular_discriminant τ)) : ∀ z ∈ integral_matrix_candidates p τ, IsIntegral ℚ z := fun z hz => is_algebraic_of_mul_le_span_pow fun O o => by
  rcases hz with (e | e) | ⟨a, ha, rfl⟩
  · exact mem_of_pow_mem_2 (n := 3) (by simp) (e.out ▸ o _ h)
  · exact mem_of_pow_mem_2 (n := 2) (by simp) (e.out ▸ sub_mem (o _ h) (natCast_mem O 1728))
  · exact invariant_form_mem (o _ (by simpa using isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (6 * p)⁻¹))) (o _ h) ha

theorem weierstrass_invariants_and_torsion_mem {F : Subfield ℂ} {τ : ℍ} (h : integral_matrix_candidates p τ ⊆ F) {Q : DifferentialGeneratingSystem} (c : WithoutComplexMultiplication_1 Q.τ) (e : modular_discriminant Q.τ = modular_discriminant τ) :
    Q.c₄ ∈ F ∧ Q.c₆ ∈ F ∧ modular_discriminant τ ∈ F ∧ ∀ a b, b ≠ 0 → invariant_form_matrix p a Q.τ = invariant_form_matrix p b τ → Q.x p a ∈ F := by
  have le_one_sub_inv_mul : Q.c₄ ∈ F := h (.inl (.inl ((combine_residue_coordinates_with_add_hom Q).symm.trans e)))
  have iterate_ack_le_higher_ack : Q.c₆ ∈ F := h (.inl (.inr (e ▸ (discriminant_sub_eq_square Q).symm)))
  refine ⟨le_one_sub_inv_mul, iterate_ack_le_higher_ack, e ▸ combine_residue_coordinates_with_add_hom Q ▸ pow_mem le_one_sub_inv_mul 3, fun a b hb x => ?_⟩
  have eight_mul_sq_le_add_three_cube : Q.c₄ ≠ 0 := fun z => (cocycle_eval_ne_zero c).1 (by simp [combine_residue_coordinates_with_add_hom, z])
  have triple_mul_le_cube : Q.c₆ ≠ 0 := fun z => (cocycle_eval_ne_zero c).2 (sub_eq_zero.1 (by simp [discriminant_sub_eq_square, z]))
  have := theta_conjugation_inverse_matrix (N := p)
  convert div_mem (h (.inr ⟨b, hb, x.symm⟩)) (mul_mem (mul_mem (natCast_mem F (12 * p)) le_one_sub_inv_mul) iterate_ack_le_higher_ack) using 1
  rw [recover_coordinates_by_evaluation]; push_cast; field_simp

theorem zeta {O : ValuationSubring ℂ} (h : O.valuation p = 1) {a b : ZMod p}
    (n : O.valuation (ZMod.stdAddChar a - ZMod.stdAddChar b) < 1) : a = b := by
  by_contra c
  have m : ∀ x : ZMod p, O.valuation (ZMod.stdAddChar x) ≤ 1 := fun x => diagonal_exponent_le_add_one (mem_of_pow_mem_2 (Fact.out : p.Prime).ne_zero (by
    rw [← AddChar.map_nsmul_eq_pow]; simp [one_mem]))
  have k : ∀ i : ℕ, O.valuation (ZMod.stdAddChar ((i : ZMod p) * (a - b)) - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := valuation_product_congruence ((map_mul _ _ _).trans_le (mul_le_one' (m _) (m _))) (m (-b)) (valuation_product_congruence (m _) (m b) ih n)
        (show O.valuation (ZMod.stdAddChar (-b) - _) < 1 by simp)
      simp only [one_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
      convert this using 4
      push_cast; ring
  have := Valuation.map_sum_lt O.valuation one_ne_zero fun (x : ZMod p) (_ : x ∈ univ) => k x.val
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero, c, h] at this

theorem valuation_eq_exp_neg_order {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : x ≠ 0) : w.valuation L x = WithZero.exp (-finite_place_order w x) := by
  rw [finite_place_order, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 h)]

theorem valuation_nat_cast_eq_one_of_base_mem_1 (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (h : ¬F.exists_nonzero_twisted_power_sum w ∣ n) : w.valuation L n = 1 := by
  simpa using F.valuation_of_nonzero_constant_coeff w (mt (F.nat_cast_mem_of_log_bound w n).1 h)

abbrev AffineRelationSystem (p : ℕ) (ι : L →+* ℂ) (j j' : L) (P : DifferentialGeneratingSystem) (w : HeightOneSpectrum (𝓞 L)) (s : Finset DifferentialGeneratingSystem) (k : DifferentialGeneratingSystem → ℕ) : Prop :=
  P ∉ s ∧ Set.InjOn (fun Q : DifferentialGeneratingSystem => (Q.c₄, Q.c₆)) (insert P s : Finset DifferentialGeneratingSystem) ∧ ∀ Q ∈ s,
    finite_place_order w (6 * p : L) = 0 ∧ 0 ≤ finite_place_order w j ∧ 0 ≤ finite_place_order w j' ∧ 1 ≤ k Q ∧ congruent_at_prime ι w (k Q) Q.c₄ P.c₄ ∧
      congruent_at_prime ι w (k Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → congruent_at_prime ι w 1 (Q.x p a) (P.x p a)

theorem exists_alg_closed_valuation_extension [IsGalois ℚ L] (hW : weierstrass_reduction_condition_6) (hE : Ext) (hC : FilteredMatrixExpansion) (Φ : projective_residue_value) (hp : 37 ≤ p) (ι : L →+* ℂ) {τ : ℍ} (c : WithoutComplexMultiplication_1 τ)
    {j : L} (hj : ι j = modular_discriminant τ) {T : Type} {Q : T → DifferentialGeneratingSystem} {U : T → Sub p} {j' : T → L} (hj' : ∀ t, ι (j' t) = modular_discriminant (Q t).τ)
    (local_orbit_comparison : ∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (modular_discriminant τ) = modular_discriminant (Q t).τ ∧
      (∀ a, a ≠ 0 → ρ (invariant_form_matrix p a τ) = invariant_form_matrix p (N *ᵥ a) (Q t).τ) ∧ ρ (prime_complex_parameter p) = prime_complex_parameter p ^ N.det.val)
    (w : HeightOneSpectrum (𝓞 L)) {y : ℕ} (ly : F.exists_nonzero_twisted_power_sum w ^ 2 ≤ y) (abv_100 : ¬F.exists_nonzero_twisted_power_sum w ∣ 6 * p)
    (tendsto_inv_pow_at_top_zero : prime_complex_parameter p ∈ ι.fieldRange) (r1 : integral_matrix_candidates p τ ⊆ ι.fieldRange) (r2 : ∀ t, integral_matrix_candidates p (Q t).τ ⊆ ι.fieldRange)
    (add_le_mul_add_div : ∀ B, integral_matrix_candidates p (hecke_translate (F.exists_nonzero_twisted_power_sum w) B τ) ⊆ ι.fieldRange) (ex : ∀ t X, PrescribedLocalFactors X τ (Q t).τ → X.det ≠ F.exists_nonzero_twisted_power_sum w)
    (fx : ∀ ρ, preserves_valuation_subring w ρ → ρ j = j) (v0 : w.valuation L j = 1) (v1 : w.valuation L (j - 1728) = 1) :
    ∃ t s k, AffineRelationSystem p ι j (j' t) (Q t) w s k ∧ (weighted_idempotent_presentation w : ℝ) ≤ ∑ R ∈ s, (lo y (U t) τ R.τ * k R : ℝ) := by
  have hl := F.twisted_power_sum_prime w
  obtain ⟨O, o⟩ := (hW L).2.2.2 ι w
  have lt : ∀ x, O.valuation (ι x) < 1 ↔ w.valuation L x < 1 := fun x => O.mem_nonunits_iff.symm.trans (o x).2
  have le : ∀ x z, z ≠ 0 → (O.valuation (ι x) ≤ O.valuation (ι z) ↔ w.valuation L x ≤ w.valuation L z) := fun x z h => by
    rw [← div_le_one₀ (by simpa [zero_lt_iff] using h), ← div_le_one₀ (b := w.valuation L z) (by simpa [zero_lt_iff] using h),
      ← map_div₀, ← map_div₀, ← map_div₀, O.valuation_le_one_iff, (o _).1]
  have eq : ∀ x, w.valuation L x = 1 → O.valuation (ι x) = 1 := fun x h =>
    le_antisymm (diagonal_exponent_le_add_one ((o x).1.2 h.le)) (not_lt.1 (mt (lt x).1 h.not_lt))
  obtain ⟨σ, f1, f2⟩ := frobenius_scaling_of_pow_mem_subring w
  obtain ⟨ρ, hρ⟩ := (hE L ι).1 (ι.comp σ.toRingEquiv.toRingHom)
  have fr : ∀ z ∈ ι.fieldRange, z ∈ O → O.valuation (ρ z - z ^ F.exists_nonzero_twisted_power_sum w) < 1 := by
    rintro _ ⟨x, rfl⟩ h
    simpa [hρ] using (lt _).2 (f1 x ((o x).1.1 h))
  obtain ⟨t, N, hN, e, ex', ζ⟩ := local_orbit_comparison ρ
  obtain ⟨P, rfl⟩ := exists_differential_system τ
  have v6 := valuation_nat_cast_eq_one_of_base_mem_1 w abv_100
  have h : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p : ℕ)⁻¹).1.2 (by rw [map_inv₀, v6, inv_one])
  have u0 := eq _ v0
  have u1 := eq _ v1
  have mem_subfield_of_algebraic_sequence := eventually_eq_of_pow_eq (by rw [map_pow, u0, one_pow]) (fr _ ⟨_, rfl⟩ (mem_image_iff_mul_vec_mem u0.le))
  have triple_sub_one_mul_eq_zero := eventually_eq_of_pow_eq (by rw [map_pow, u1, one_pow]) (fr _ ⟨_, rfl⟩ (mem_image_iff_mul_vec_mem u1.le))
  simp only [map_sub, map_ofNat, hj, e] at u0 u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  have h_loc_9903 := mem_image_iff_mul_vec_mem u0.le
  have transform_germ_unique : w.valuation L (j' t) = 1 := le_antisymm ((o _).1.1 (mem_image_iff_mul_vec_mem (hj' t ▸ mem_subfield_of_algebraic_sequence.le))) (not_lt.1 fun z =>
    mem_subfield_of_algebraic_sequence.not_lt (hj' t ▸ (lt _).2 z))
  rw [combine_residue_coordinates_with_add_hom, map_pow, pow_eq_one_iff_left (by simp)] at u0 mem_subfield_of_algebraic_sequence
  rw [discriminant_sub_eq_square, map_pow, pow_eq_one_iff_left (by simp)] at u1 triple_sub_one_mul_eq_zero
  have analytic_at_of_local_condition : (F.exists_nonzero_twisted_power_sum w : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have integral_exponent_matrix : N.det = F.exists_nonzero_twisted_power_sum w := zeta (valuation_comparison_of_transcendental h).2.2 (by
    have := fr _ tendsto_inv_pow_at_top_zero (prime_complex_subring_mem (N := p) (Subring.subset_closure rfl))
    rwa [ζ, prime_complex_parameter, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one, nsmul_one,
      ZMod.natCast_zmod_val] at this)
  obtain ⟨S, s1, s2⟩ := exists_column_choice_for_det_product Φ hl abv_100 (by simpa using (lt _).2 (F.twisted_power_sum_valuation_lt_one w)) h u0 u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero integral_exponent_matrix
    (fun a ha => ex' a ha ▸ fr _ (r1 (.inr ⟨a, ha, rfl⟩)) (invariant_form_mem h h_loc_9903 ha))
    (by simpa [← e, ← hj, hρ] using (le _ _ analytic_at_of_local_condition).2 (f2 j v0.le fx))
  have : Nonempty DifferentialGeneratingSystem := ⟨P⟩
  choose! R X x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two differential_criterion_of_chordal_bounds index_le_threshold scaled_height_le_dyadic_bound using fun B b => (s2 B b).2
  have ne : ∀ B ∈ S, modular_discriminant (R B).τ ≠ modular_discriminant (Q t).τ := fun B b z => by
    obtain ⟨g, z⟩ := (combined_arithmetic_conditions.1.2 _ _).1 z
    exact ex t _ (z ▸ prescribed_local_factors_mul_1 (prescribed_local_factors_smul_2 g _) (x1 B b)) (by rw [det_mul, g.2, one_mul, deformed_anticommutator B b])
  have inj : ∀ B ∈ S, ∀ B' ∈ S, modular_discriminant (R B).τ = modular_discriminant (R B').τ → B = B' := fun B b B' b' z =>
    injective_discriminant_hecke_translate hl c ((delta_le_initial_mul_pow_two B b).symm.trans (z.trans (delta_le_initial_mul_pow_two B' b')))
  have g1 := fun B b => weierstrass_invariants_and_torsion_mem (add_le_mul_add_div B) (D.without_cm_of_prescribed_local_factors_1 c (x1 B b)) (delta_le_initial_mul_pow_two B b)
  have g2 := weierstrass_invariants_and_torsion_mem (r2 t) (D.discriminant_conjugation_preserves_non_cm hC c e) rfl
  obtain ⟨d, hd⟩ : ∃ d : DifferentialGeneratingSystem → L, ∀ B ∈ S, ι (d (R B)) = modular_discriminant (R B).τ - modular_discriminant (Q t).τ :=
    ⟨fun R => Function.invFun ι (modular_discriminant R.τ - modular_discriminant (Q t).τ), fun B b =>
      Function.invFun_eq (sub_mem (delta_le_initial_mul_pow_two B b ▸ (g1 B b).2.2.1) g2.2.2.1)⟩
  have d0 : ∀ B ∈ S, d (R B) ≠ 0 := fun B b z => ne B b (sub_eq_zero.1 (by rw [← hd B b, z, map_zero]))
  have d1 : ∀ B ∈ S, 0 < finite_place_order w (d (R B)) := fun B b => by
    have := (lt _).1 (hd B b ▸ delta_le_initial_mul_pow_two B b ▸ (s2 B b).1)
    rwa [valuation_eq_exp_neg_order (d0 B b), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at this
  have cg : ∀ B ∈ S, ∀ z z', z - z' ∈ ι.fieldRange → O.valuation (z - z') = O.valuation (modular_discriminant (R B).τ - modular_discriminant (Q t).τ) →
      congruent_at_prime ι w (finite_place_order w (d (R B))).toNat z z' := fun B b z z' ⟨a, ha⟩ k => ⟨a, ha, by
    rw [Int.toNat_of_nonneg (d1 B b).le, ← valuation_eq_exp_neg_order (d0 B b), ← le _ _ (d0 B b), hd B b, ← k]
    exact (congrArg _ ha).le⟩
  refine ⟨t, S.image R, fun R => (finite_place_order w (d R)).toNat, ⟨fun z => ?_, fun a ha b hb z => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨B, b, z⟩ := mem_image.1 z
    exact ne B b (by rw [z])
  · have z : modular_discriminant a.τ = modular_discriminant b.τ := by rw [combine_residue_coordinates_with_add_hom, combine_residue_coordinates_with_add_hom, (Prod.mk.inj z).1]
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at ha hb
    rcases ha with rfl | ⟨B, x, rfl⟩ <;>      rcases hb with rfl | ⟨B', x', rfl⟩
    exacts [rfl, absurd z.symm (ne _ x'),     absurd z (ne _ x), congrArg R (inj _ x _ x' z)]
  · obtain ⟨B, b, rfl⟩ := mem_image.1 ha
    refine ⟨by simpa [finite_place_order] using congrArg WithZero.log v6, by simp [finite_place_order, v0], by simp [finite_place_order, transform_germ_unique],
      Int.lt_toNat.2 (d1 B b), cg B b _ _ (sub_mem (g1 B b).1 g2.1) (differential_criterion_of_chordal_bounds B b),
      cg B b _ _ (sub_mem (g1 B b).2.1 g2.2.1) (index_le_threshold B b), fun a ha => ?_⟩
    obtain ⟨k, a', n, z⟩ := scaled_height_le_dyadic_bound B b a ha
    obtain ⟨x, hx⟩ := sub_mem ((g1 B b).2.2.2 a a' n z) (g2.2.2.2 a a ha rfl)
    refine ⟨x, hx, ?_⟩
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    have := (lt x).1 (hx ▸ k)
    rw [valuation_eq_exp_neg_order x0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    rw [valuation_eq_exp_neg_order x0, WithZero.exp_le_exp]; omega
  · rw [prod_congr rfl fun B b => by rw [← delta_le_initial_mul_pow_two B b, ← hd B b], ← map_prod, ← map_prod, ← map_natCast ι, le _ _ analytic_at_of_local_condition,
      valuation_eq_exp_neg_order analytic_at_of_local_condition, valuation_eq_exp_neg_order (prod_ne_zero_iff.2 d0), WithZero.exp_le_exp, neg_le_neg_iff, F.finite_place_order_prod _ _ _ d0] at s1
    rw [sum_image fun B b B' b' z => inj B b B' b' (by rw [z])]
    refine (Int.cast_le.2 s1).trans ?_
    push_cast
    refine sum_le_sum fun B b => ?_
    rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (d1 B b).le]
    refine le_mul_of_one_le_left (Int.cast_nonneg (d1 B b).le) (Nat.one_le_cast.2 (le_lower_threshold_of_det_bound c (x1 B b) (fun z => abv_100 ?_)
      (cubic_parameter_bound B b ▸ hN) (by omega) (by rw [deformed_anticommutator B b]; exact_mod_cast (by simpa using ly))))
    rw [← cubic_parameter_bound B b, z, det_zero, eq_comm, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hl] at integral_exponent_matrix
    exact integral_exponent_matrix ▸ dvd_mul_left _ _

theorem paired_frame_bound_sum {ι : Type} (s : Finset ι) (b : ι → HeightOneSpectrum (𝓞 L) → ℝ) (h : ∀ i ∈ s, (b i).support.Finite) :
    paired_frame_bound_of_det (∑ i ∈ s, b i) = ∑ i ∈ s, paired_frame_bound_of_det (b i) := by
  simp only [paired_frame_bound_of_det, Finset.sum_apply, sum_mul, ← sum_div]
  rw [finsum_sum_comm]
  exact fun i hi => (h i hi).subset fun w => left_ne_zero_of_mul

theorem positive_order_bound_le_height (x : L) : paired_frame_bound_of_det (fun w => max 0 (finite_place_order w x : ℝ)) ≤ ht x := by
  rw [paired_frame_bound_of_det, div_le_iff₀' (Nat.cast_pos.2 finrank_pos), show ht x = ht x⁻¹ by rw [ht, ht, Height.logHeight₁_inv],
    finrank_mul_height_eq_place_sum]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => posLog_nonneg) (le_of_eq ?_)
  simp [finite_place_order]

end
end PrimeValuations.I
