import P.HomogeneousMemSpanOfDegreeGt_M69156
import P.DefinableCoordinateBounds_M95363
import P.EventualLinearChangeHeightCriterion_M46262
import P.ExistsUniformValuationBoundOfIsAlgebra_M74127
import P.EquivariantCoordinateAlgebra_M96394
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_polynomial_data_condition_1
open Module IntermediateField NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200)
open has_prescribed_valuation_exponents (One InvariantTensorStabilizer)
open Top (BoundedLieFiltration)
variable {Y : Set ℂ} {M : ℕ}

theorem ext' (K : BoundedLieFiltration) [FiniteDimensional ℚ K] (ι : K →ₐ[ℚ] ℂ) : ∃ σ : InvariantTensorStabilizer, ∀ a : K, σ a = ι a :=
  (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 K.toSubfield (finBasis ℚ K).equivFun.injective.countable).1 ι.toRingHom
def matrix_transform_compatible (Y : Set ℂ) : Prop := ∀ σ : InvariantTensorStabilizer, ∀ a ∈ Y, σ a ∈ Y
def mem_and_fixed_by_compatible_automorphisms (Y : Set ℂ) (M : ℕ) : Prop := 0 < M ∧ ∀ (l : ℕ) (O : ValuationSubring ℂ) σ, l.Prime → O.valuation l < 1 → SiegelGeometry.weighted_degree_sequence_condition.preserves_tagged_data O σ →
  ¬ l ∣ M → ∀ a ∈ Y, σ a = a
theorem successor_submodule_condition {O σ} (h : SiegelGeometry.weighted_degree_sequence_condition.preserves_tagged_data O σ) {a : ℂ} (i : IsIntegral ℤ a) : O.valuation (σ a - a) < 1 :=
  h a (i.tower_top (A := ℚ)).isAlgebraic (mem_valuation_subring_of_is_integral O i)
theorem exists_base_value_of_inertia_fixed (f : Y.Finite) (s : matrix_transform_compatible Y) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M, mem_and_fixed_by_compatible_automorphisms Y M :=
  (eq_or_square_valuation_lt_one f h).imp fun M e => ⟨e.1, fun l O σ p v i d a m => ((e.2 a m).2 _ (s σ a m) O (by
    simpa using successor_submodule_condition i (e.2 a m).1)).resolve_left fun t => d (p.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 (val_100 O p v t)))⟩
theorem weighted_monomial_mem (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (derivative_transformed_section : SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis) (matrix_map_mul_1 : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) (ch : E.analytic_matrix_condition_17) (pl : IntegralValuations_3.valuation_conditions_comap_iff) (m : ℕ) : ∃ c : ℕ, ∀ Y M, Y.Finite →
    Y.ncard ≤ m → matrix_transform_compatible Y → mem_and_fixed_by_compatible_automorphisms Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ r, 0 < r → ∃ p,
      (¬ p ∣ M ∧ ∃ v : Pad_200 p, One v (adjoin ℚ Y)) ∧ 0 < p ∧ ¬ p ∣ r ∧ (p : ℝ) ≤ (Real.log M + Real.log r + 2) ^ c := by
  classical
  obtain ⟨c, ch⟩ := ch
  obtain ⟨c', derivative_transformed_section⟩ := derivative_transformed_section
  refine ⟨((m + 1) ^ m + ((m + 1) ^ m) ^ c' + 1 + 1) * c, fun Y M f hm s ⟨M0, u⟩ => ?_⟩
  have := f.fintype
  obtain ⟨k, _, -, shifted_commutator_sandwich_eq_zero, mul_106⟩ := f1 ⊥ Y Subtype.val (Fintype.piFinset fun _ => Y.toFinset) fun σ _ =>
    Fintype.mem_piFinset.2 fun a => Set.mem_toFinset.2 (s σ a a.2)
  have le : adjoin ℚ Y ≤ k := adjoin_le_iff.2 fun a m => mul_106 ⟨a, m⟩
  have : FiniteDimensional ℚ (adjoin ℚ Y) := .of_injective (inclusion le).toLinearMap (inclusion_injective le)
  have dg : (finrank ℚ (adjoin ℚ Y) : ℝ) ≤ ((m + 1) ^ m : ℕ) := Nat.cast_le.2 ((finrank_le_of_le_right le).trans (shifted_commutator_sandwich_eq_zero.trans (by
    rw [IntermediateField.finrank_bot, one_mul, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Set.toFinset_card,
      Set.fintypeCard_eq_ncard]
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le hm) _).trans (Nat.pow_le_pow_right m.succ_pos hm))))
  refine ⟨this, galois_of_embeddings_mem _ fun ι a => ?_, fun r tendsto_inv_pow_at_top_zero => ?_⟩
  · obtain ⟨σ, e⟩ := ext' _ ι
    exact e a ▸ adjoin_le_iff (T := (adjoin ℚ Y).comap σ.toRingHom.toRatAlgHom).2 (fun b m => subset_adjoin ℚ Y (s σ b m)) a.2
  have : NumberField (adjoin ℚ Y) := {}
  have exists_monic_division_degree_bound : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ discr (adjoin ℚ Y) → l ∣ M := fun l p d => by_contra fun z =>
    let ⟨O, σ, a, b, x, x1, deformed_anticommutator⟩ := matrix_map_mul_1 _ l p d
    deformed_anticommutator (adjoin_le_iff (T := ((σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
      (u l O σ p a b z) x1)
  generalize adjoin ℚ Y = L at *
  obtain ⟨p, Q, p1, p2, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, projection_eq_of_bracket_eq_zero⟩ := ch L L 1 (M * r) (mul_pos M0 tendsto_inv_pow_at_top_zero)
  obtain ⟨v, v1, -, -, v2⟩ := pl L L (algebraMap L ℂ) 1 p Q p1 (fun z => p2 ((exists_monic_division_degree_bound p p1 z).mul_right r)) bracket_quadratic_form_le definable_formula_exists_arrays eva_104
  refine ⟨p, ⟨fun z => p2 (z.mul_right r), v, v1, fun a m => v2 ⟨a, m⟩⟩, p1.pos, fun z => p2 (z.mul_left M), projection_eq_of_bracket_eq_zero.trans ?_⟩
  have d1 := derivative_transformed_section L
  rw [← Real.log_prod fun l a => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors a).ne', ← Nat.cast_prod] at d1
  have d2 := d1.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) dg c') (Real.log_le_log (Nat.cast_pos.2 (Finset.prod_pos
    fun l a => Nat.pos_of_mem_primeFactors a)) (Nat.cast_le.2 (Nat.le_of_dvd M0 (Finset.prod_primes_dvd M
      (fun l a => (Nat.prime_of_mem_primeFactors a).prime) fun l a => exists_monic_division_degree_bound l (Nat.prime_of_mem_primeFactors a)
        (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors a)))))) (Real.log_natCast_nonneg _) (by positivity))
  have d3 : 0 ≤ Real.log |(discr L : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have l1 := Real.log_natCast_nonneg M
  have exists_square_decomposition_of_quartic := Real.log_natCast_nonneg r
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 tendsto_inv_pow_at_top_zero.ne'), pow_mul, pow_succ _ (_ + 1)]
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right (le_of_le_off_zero (by linarith) _) (by linarith))) c
  generalize (m + 1) ^ m = e at *
  push_cast
  have : (0 : ℝ) ≤ e := e.cast_nonneg
  have : (0 : ℝ) ≤ e ^ c' := by positivity
  nlinarith
theorem exists_rescaled_parameter_bounds (local_valuation_bound_holds_2 : SiegelGeometry.finite_place_chordal_distance_properties.valuation_esymm_at_threshold_card) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (derivative_transformed_section : SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis) (matrix_map_mul_1 : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) (ch : E.analytic_matrix_condition_17) (pl : IntegralValuations_3.valuation_conditions_comap_iff) (m : ℕ) : ∃ c : ℕ, ∀ Y M,
    Y.Finite → Y.ncard ≤ m → matrix_transform_compatible Y → mem_and_fixed_by_compatible_automorphisms Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ k : BoundedLieFiltration,
      FiniteDimensional ℚ k → ∃ (p p' : ℕ) (v : Pad_200 p) (v' : Pad_200 p'), p ≠ p' ∧ (¬ p ∣ M ∧ One v (adjoin ℚ Y)) ∧
        (¬ p' ∣ M ∧ One v' (adjoin ℚ Y)) ∧ (∀ a ∈ k, v.σ a = v'.σ a) ∧ p * p' ≤ (⌈Real.log M⌉₊ + finrank ℚ k + 2) ^ c := by
  obtain ⟨c, h⟩ := weighted_monomial_mem f1 derivative_transformed_section matrix_map_mul_1 ch pl m
  obtain ⟨b, g⟩ := local_valuation_bound_holds_2.2 c
  refine ⟨b + b, fun Y M f hm s u => (h Y M f hm s u).imp_right (.imp_right fun h k _ => ?_)⟩
  obtain ⟨t, t1, t2⟩ := homogeneous_mem_span_of_degree_gt g (Real.log_natCast_nonneg M) h _ (le_refl (finrank ℚ k + 1))
  choose v wed_100 using fun p : t => (t2 p p.2).1.2
  obtain ⟨p, p', d, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun p : t => (v p).σ.toRingHom.toRatAlgHom.comp k.val)
    (by rw [AlgHom.card, Fintype.card_coe, t1]; exact Nat.lt_succ_self _)
  exact ⟨p, p', v p, v p', Subtype.coe_ne_coe.2 d, ⟨(t2 p p.2).1.1, wed_100 p⟩, ⟨(t2 p' p'.2).1.1, wed_100 p'⟩,
    fun a m => AlgHom.congr_fun e ⟨a, m⟩, (Nat.mul_le_mul (t2 p p.2).2.2 (t2 p' p'.2).2.2).trans_eq (pow_add _ _ _).symm⟩
end finite_scale_index.analytic_polynomial_data_condition_1
