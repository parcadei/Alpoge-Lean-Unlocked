import P.ExistsMapOfAevalEqZeroIff_M03775

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix Finset Polynomial finite_scale_index.L Module NumberField H IntermediateField
open Real (log log_le_log log_pow log_mul log_le_self log_le_sub_one_of_pos log_natCast_nonneg log_intCast_nonneg log_abs log_prod
  log_nonneg)
section
variable {F Γ : Type} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
theorem valuation_le_of_mul_mem {q r : ℕ} (h : q.Prime) (l : v q < 1) (nd : ¬ q ∣ r) (k : ℤ) (d : k ∣ r) : v k = 1 := by
  refine (show v k ≤ 1 from intCast_mem v.integer k).eq_or_lt.resolve_right fun w => ?_
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (h.coprime_iff_not_dvd.2 nd)).of_isCoprime_of_dvd_right d
  have i : ∀ (a : ℤ) (u : F), v u < 1 → v (a * u) < 1 := fun a u s => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' (show v a ≤ 1 from intCast_mem v.integer a)).trans_lt s)
  refine (v.map_add_lt (i a _ l) (i b _ w)).ne ?_
  rw [show (a : F) * q + b * k = 1 by exact_mod_cast e, map_one]
theorem lie_word_functional_of_index_bounds {n c N j : ℕ} {L : IntegralLieBracket n} {h : complex_coordinate_condition n F} {E} {π δ : transform_compatible n ℚ} {R : ℤ} {ν : ℤ[X]} (H : ExtendedAuxiliaryPolynomialBounds L c h E) (e : E 0 = quadratic_form_eq_neg_trace F π)
    (d : multivariate_polynomial_analytic_hypothesis.polynomial_ideal_point_set_condition (N ^ j) δ) (t : aeval ((N : ℚ) • δ) ν = (R : ℚ) • π)
    (u : ∀ k : ℤ, k ∣ (N * R.natAbs * ((2 * c).factorial * (scaled_mul_mem_filtration L ℤ).det.natAbs) : ℕ) → v k = 1) :
    (∀ a, h a ∈ v.integer) ∧ (∀ i, GeneratedFunctionAlgebra v.integer (E i)) ∧ ∀ k : ℤ, k ∣ ((2 * c).factorial : ℕ) → v k = 1 := by
  obtain ⟨-, -, A, -, hA, -⟩ := d
  have s : ∀ (k : ℚ) (Y : transform_compatible n ℚ), v k = 1 → (GeneratedFunctionAlgebra v.integer (quadratic_form_eq_neg_trace F (k • Y)) ↔ GeneratedFunctionAlgebra v.integer (quadratic_form_eq_neg_trace F Y)) := fun k Y w =>
    forall₂_congr fun a b => by
      rw [map_smul, Matrix.smul_apply, Rat.smul_def, Valuation.mem_integer_iff, map_mul, w, one_mul, Valuation.mem_integer_iff]
  have exists_symplectic_action_with_shift := u N (Int.natCast_dvd_natCast.2 ((Dvd.intro _ rfl).mul_right _))
  rw [Int.cast_natCast] at exists_symplectic_action_with_shift
  have i0 : GeneratedFunctionAlgebra v.integer (quadratic_form_eq_neg_trace F (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A)) := fun a b =>
    Set.mem_of_eq_of_mem (map_intCast (algebraMap ℚ F) (A a b)) (intCast_mem v.integer _)
  rw [hA, s _ δ (by rw [Rat.cast_natCast, Nat.cast_pow, map_pow, exists_symplectic_action_with_shift, one_pow]), ← s N δ (by rwa [Rat.cast_natCast])] at i0
  have ist_101 := i0.polynomial_intertwine_of_linear ν
  rw [show aeval (quadratic_form_eq_neg_trace F ((N : ℚ) • δ)) ν = quadratic_form_eq_neg_trace F (aeval ((N : ℚ) • δ) ν) from aeval_algHom_apply (quadratic_form_eq_neg_trace F).toRingHom.toIntAlgHom _ ν, t,
    s R π (by rw [Rat.cast_intCast]; exact u R (Int.dvd_natCast.2 ((Dvd.intro_left _ rfl).mul_right _))), ← e] at ist_101
  have ite_101 := H.int v (u _ (Int.dvd_natCast.2 ((Dvd.intro_left _ rfl).mul_left _))) ist_101
  have u' := fun (k : ℤ) (w : k ∣ ((2 * c).factorial : ℕ)) => u k (w.trans (Int.natCast_dvd_natCast.2 ((Dvd.intro _ rfl).mul_left _)))
  exact ⟨ite_101, H.pow_mul_mem_of_span_mul_le (fun k w => by rw [Valuation.mem_integer_iff, map_inv₀, u' k w, inv_one]) ite_101, u'⟩
end
theorem exists_exponential_counting_parameters (m e n W c : ℕ) : ∃ K : ℕ, ∀ a b d l t q : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → 0 ≤ d + l → d ≤ m → t ≤ (n + 1 : ℕ) * a + n + W →
    l ≤ (m ^ e : ℕ) * t → q ≤ (d + l + (b + t) + 2) ^ c → q ≤ (a + b + 2) ^ K :=
  ⟨_, fun a b d l t q a0 exi_122 t0 d0 hd ht hl hq =>
    have z : 2 ≤ a + b + 2 := by linarith
    have T := ((((Le.c z (n + 1)).mul (j := 1) ⟨z, a0, by linarith⟩).add (Le.c z n)).add (Le.c z W)).reindex_bounded_family t0 ht
    hq.trans ((((((Le.c z m).add ((Le.c z (m ^ e)).mul T)).add (Le.add (i := 1) ⟨z, exi_122, by linarith⟩ T)).add (Le.c z 2)).reindex_bounded_family
      (b := d + l + (b + t) + 2) (by linarith) (by rw [Nat.cast_two]; linarith)).pow c).2.2⟩
def WeightFiltrationSplitting (D : IsHypersurfacePresentation) (c : ℕ) (π : transform_compatible D.n ℚ) (q : ℕ) : Prop := ∃ (_ : Fact q.Prime) (h : complex_coordinate_condition D.n ℚ_[q]) (E : ℤ → transform_compatible D.n ℚ_[q]),
  ExtendedAuxiliaryPolynomialBounds D.L c h E ∧ E 0 = quadratic_form_eq_neg_trace _ π ∧ ∀ i a b, ‖E i a b‖ ≤ 1
theorem exists_uniform_fixed_space_bounds (wr : intermediate_field_property_1) (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (exists_integral_tuple_nonvanishing : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) (van_200 : SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis) (ch : E.analytic_matrix_condition_17) (D : IsHypersurfacePresentation) : ∃ c c' : ℕ,
    ∀ 𝔱 x δ (N j : ℕ), root_coordinate_condition_2 D 𝔱 x → root_datum_compatible D 𝔱 δ → (∀ z, δ *ᵥ z = z → z ∈ 𝔱) → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → multivariate_polynomial_analytic_hypothesis.polynomial_ideal_point_set_condition (N ^ j) δ →
      ∃ π, IsScaledOrthogonalProjection 𝔱 π ∧ ∀ r : ℕ, 0 < r → ∃ q, WeightFiltrationSplitting D c π q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (log N + log r + 2) ^ c' := by
  classical
  obtain ⟨c, hc⟩ := exists_extended_auxiliary_polynomial wr D
  obtain ⟨e, he⟩ := van_200
  obtain ⟨cH, ch⟩ := ch
  have eventually_zero_of_wronskian_eq_zero : 0 < (2 * c).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs := mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z =>
    killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))
  refine ⟨c, (exists_exponential_counting_parameters (Fintype.card (I c → I c)) e D.n ((2 * c).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs) cH).imp
    fun K hK 𝔱 x δ N j mt i f is_compatible_lie_extension g exi_145 => ?_⟩
  obtain ⟨π, R, ν, pj, local_pair_relation, CanonicalAnticommutationRelations, t⟩ := proj weighted_projectors_mul_inverse mt i f is_compatible_lie_extension g
  obtain ⟨h, E, H, e0⟩ := hc 𝔱 x π mt pj
  refine ⟨π, pj, fun r tendsto_inv_pow_at_top_zero => ?_⟩
  have Hσ := fun σ : ℂ ≃+* ℂ => (auxiliary_bounds_map_iff σ.toRingHom).2 H
  have h_loc_2624 : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom.mapMatrix (E 0) = E 0 := fun σ => e0 ▸ Matrix.ext fun a b => map_ratCast σ _
  choose u h_loc_11538 hu using fun σ => H.differential_bound_of_chart_power (Hσ σ) (h_loc_2624 σ)
  obtain ⟨k, _, -, shifted_commutator_sandwich_eq_zero, mul_106⟩ := f1 ⊥ _ h (univ.image fun w : I c → I c => Function.invFun (ad D.L ℂ) (∑ i, (w i : ℤ) • E i))
    fun σ _ => mem_image.2 ⟨fun i => ⟨u σ i, h_loc_11538 σ i⟩, mem_univ _, (congrArg _ (by
      rw [← mul_one (ad _ _ _), ← H.sum, mul_sum, ← sum_coe_sort (I c)]
      exact sum_congr rfl fun i _ => ((hu σ i.1).trans (Int.cast_smul_eq_zsmul _ _ _)).symm)).trans
        (Function.leftInverse_invFun (ad_injective_1 D.mem) _)⟩
  have le : adjoin ℚ (Set.range h) ≤ k := adjoin_le_iff.2 (Set.range_subset_iff.2 mul_106)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  have dg := (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
    (shifted_commutator_sandwich_eq_zero.trans (Nat.mul_le_mul IntermediateField.finrank_bot.le card_image_le))
  have mul_height_le_exp_of_log_height : ∀ a, h a ∈ adjoin ℚ (Set.range h) := fun a => subset_adjoin _ _ ⟨a, rfl⟩
  have fx : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom ∘ h = h → ∀ b ∈ adjoin ℚ (Set.range h), σ b = b := fun σ s b m =>
    adjoin_le_subfield ℚ _ (K := σ.toRingHom.eqLocusField (.id ℂ)) (Set.range_subset_iff.2 fun a => map_ratCast σ a)
      (Set.range_subset_iff.2 (congrFun s)) m
  generalize adjoin ℚ (Set.range h) = L at this dg mul_height_le_exp_of_log_height fx
  haveI : NumberField L := {}
  have maximal_valuation_difference := Int.natAbs_pos.2 local_pair_relation
  have g_of_lefschetz_and_symmetric_operators := fun (F Γ : Type) [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) h E
    (H : ExtendedAuxiliaryPolynomialBounds D.L c h E) e => lie_word_functional_of_index_bounds v H e exi_145 t
  have lt : log (N * R.natAbs * ((2 * c).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs) : ℕ) ≤ (D.n + 1 : ℕ) * log N + D.n +
      ((2 * c).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs : ℕ) := by
    have := log_le_log (Nat.cast_pos.2 maximal_valuation_difference) (Nat.cast_le.2 CanonicalAnticommutationRelations)
    have exists_square_decomposition_of_quartic := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos two_pos) (D.n.cast_nonneg (α := ℝ))
    generalize (2 * c).factorial * _ = W at eventually_zero_of_wronskian_eq_zero
    rw [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_two, log_mul two_ne_zero (by positivity)] at this
    rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), Nat.cast_succ]
    linarith [log_le_self (W.cast_nonneg (α := ℝ))]
  have r1 := mul_pos (mul_pos is_compatible_lie_extension maximal_valuation_difference) eventually_zero_of_wronskian_eq_zero
  generalize N * R.natAbs * _ = r₁ at g_of_lefschetz_and_symmetric_operators lt r1
  have un : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr L → q ∣ r₁ := fun q qp d => by_contra fun nd => by
    obtain ⟨O, σ, v, successor_submodule_condition, b, evr_100, blm_100⟩ := exists_integral_tuple_nonvanishing _ q qp d
    obtain ⟨g1, -, g2⟩ := g_of_lefschetz_and_symmetric_operators _ _ O.valuation h E H e0 (valuation_le_of_mul_mem _ qp v nd)
    exact blm_100 (fx σ (ad_injective_1 D.mem (H.germ_rigidity_of_local_constancy _ (Hσ σ) (h_loc_2624 σ) g2 fun a => successor_submodule_condition _
      (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, mul_height_le_exp_of_log_height a⟩ : L))) ((O.valuation_le_one_iff _).1 (g1 a)))) b evr_100)
  obtain ⟨q, Q, qp, nd, hQ, hn, -, l⟩ := ch L L 1 (r * r₁) (mul_pos tendsto_inv_pow_at_top_zero r1)
  haveI := Fact.mk qp
  have n1 : ¬ q ∣ r₁ := fun z => nd (z.mul_left r)
  obtain ⟨ι⟩ := exists_map_of_aeval_eq_zero_iff (fun d => n1 (un q qp d)) (Ideal.IsMaximal.under _ Q) hn
  have analytic_condition_on_extension := H.pow_mul_mem_of_span_mul_le (S := L.toSubfield.toSubring) (fun k _ => L.inv_mem (intCast_mem L k)) mul_height_le_exp_of_log_height
  have H' := (auxiliary_bounds_map_iff ι).2 ((auxiliary_bounds_map_iff (algebraMap L ℂ) (h := fun a => ⟨_, mul_height_le_exp_of_log_height a⟩) (E := fun i => of fun a b => ⟨_, analytic_condition_on_extension i a b⟩)).1 H)
  have e1 : ι.mapMatrix (of fun a b => (⟨_, analytic_condition_on_extension 0 a b⟩ : L)) = quadratic_form_eq_neg_trace ℚ_[q] π := Matrix.ext fun a b =>
    (congrArg ι (Subtype.ext ((congrFun₂ e0 a b).trans (map_ratCast (algebraMap L ℂ) _).symm))).trans (map_ratCast ι (π a b))
  have eta_100 : ∀ q : ℕ, 0 ≤ log q := log_natCast_nonneg
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at l
  refine ⟨q, ⟨_, _, _, H', e1, (g_of_lefschetz_and_symmetric_operators _ _ NormedField.valuation _ _ H' e1 (valuation_le_of_mul_mem _ qp (Padic.norm_p_lt_one (p := q)) n1)).2.1⟩,
    fun z => nd (z.mul_right _), hK _ _ _ _ _ _ (eta_100 _) (eta_100 _) (eta_100 _) (add_nonneg (Nat.cast_nonneg _) (by
      rw [log_abs]; exact log_intCast_nonneg _)) (by exact_mod_cast dg.trans_eq (one_mul _)) lt ((he L).trans (mul_le_mul
        (by exact_mod_cast Nat.pow_le_pow_left (dg.trans_eq (one_mul _)) e) ?_ (sum_nonneg fun q _ => eta_100 q) (Nat.cast_nonneg _))) l⟩
  refine (sum_le_sum_of_subset_of_nonneg (fun q m => Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors m, un q
    (Nat.prime_of_mem_primeFactors m) (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors m)), r1.ne'⟩) fun q _ _ => eta_100 q).trans ?_
  have p0 := fun q (m : q ∈ r₁.primeFactors) => Nat.pos_of_mem_primeFactors m
  rw [← log_prod fun q m => Nat.cast_ne_zero.2 (p0 q m).ne', ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (prod_pos p0)) (Nat.cast_le.2 (Nat.le_of_dvd r1 r₁.prod_primeFactors_dvd))
theorem homogeneous_mem_span_of_degree_gt {Q : ℕ → Prop} {a Y : ℝ} {c A p : ℕ} (entry_condition : ∀ q, Q q → 0 < q) (p0 : 0 < p) (a0 : 0 ≤ a) (AnalyticPolynomials_1 : 1 ≤ Y)
    (h : ∀ r : ℕ, 0 < r → ∃ q, Q q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (a + log r + 2) ^ c) (l : (a + (p + A * log Y) + 2) ^ c ≤ Y) :
    ∀ i ≤ A, ∃ s : Finset ℕ, s.card = i ∧ ∀ q ∈ s, Q q ∧ q ≠ p ∧ (q : ℝ) ≤ Y := fun i => by
  induction i with
  | zero => exact fun _ => ⟨∅, rfl, by simp⟩
  | succ i ih =>
    intro m
    obtain ⟨s, rfl, t⟩ := ih (by omega)
    have s0 := fun q (m : q ∈ s) => Nat.cast_pos (α := ℝ).2 (entry_condition q (t q m).1)
    obtain ⟨q, u, nd, w⟩ := h (p * ∏ q ∈ s, q) (mul_pos p0 (prod_pos fun q m => entry_condition q (t q m).1))
    refine ⟨insert q s, card_insert_of_notMem fun z => nd ((dvd_prod_of_mem _ z).mul_left p), forall_mem_insert _ _ _ |>.2
      ⟨⟨u, fun z => nd (z ▸ Dvd.intro _ rfl), w.trans ((pow_le_pow_left₀ (by linarith [log_natCast_nonneg (p * ∏ q ∈ s, q)]) ?_ c).trans l)⟩, t⟩⟩
    have := sum_le_card_nsmul s (fun q : ℕ => log q) _ fun q m => log_le_log (s0 q m) (t q m).2.2
    rw [Nat.cast_mul, Nat.cast_prod, log_mul (by positivity) (prod_pos s0).ne', log_prod fun q m => (s0 q m).ne']
    rw [nsmul_eq_mul] at this
    linarith [log_le_self (p.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show s.card ≤ A by omega))
      (log_nonneg AnalyticPolynomials_1)]

end finite_scale_index.RankedValueSpace.A
