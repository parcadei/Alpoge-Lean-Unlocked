import P.ExistsSimultaneousValuationWitness_M65830
import P.IsUnitOfSpecializedBlockMatrix_M88099

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.PolynomialValuation_9
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 finite_scale_index.H.ValuedFieldIntegration finite_scale_index.H.PolynomialValuations
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100
variable {σ κ K L F R : Type} [Field K] [Field L] [Field F] [CommRing R]

def exists_prime_support_log_norm_le (α : R →+* L) (β : R →+* F) : Subring (L × F) where
  carrier := {z | ∃ d f, β d ≠ 0 ∧ α d * z.1 = α f ∧ β d * z.2 = β f}
  mul_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', f * f', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_mul, map_mul, ← b, ← b', Prod.fst_mul]; ring, by rw [map_mul, map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', d' * f + d * f', by rw [map_mul]; exact mul_ne_zero a a',
    by simp only [map_mul, map_add, ← b, ← b', Prod.fst_add]; ring, by simp only [map_mul, map_add, ← c, ← c', Prod.snd_add]; ring⟩
  zero_mem' := ⟨1, 0, by simp⟩
  neg_mem' := fun ⟨d, f, a, b, c⟩ => ⟨d, -f, a, by simp [b], by simp [c]⟩
theorem exists_valuation_preserving_hom [IsAlgClosed F] (α : R →+* L) (β : R →+* F) (h : ∀ f, α f = 0 → β f = 0) {w : κ → L} {w' : κ → F}
    (m : ∀ k, (w k, w' k) ∈ exists_prime_support_log_norm_le α β) : ∃ φ : mem_valuation_subring_of_over w →+* F, ∀ k, val φ (w k) = w' k := by
  have key : ∀ f : MvPolynomial κ ℤ, (aeval w f, aeval w' f) ∈ exists_prime_support_log_norm_le α β := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨1, a, by simp⟩
    | add f g a b => simpa using add_mem a b
    | mul_X f k a => simpa using mul_mem a (m k)
  obtain ⟨φ, e⟩ := ApproximateDerivation_1.ext _ (mem_valuation_subring_of_over w) F ((eval_int_mv_polynomial w).codRestrict _ (aeval_mem_of_integral_coeffs _ (generator_mem_1 w))) (eval_int_mv_polynomial w') (fun a =>
    SiegelGeometry.weighted_degree_sequence_condition.Int_100.is_integral_of_comp_injective (i := (mem_valuation_subring_of_over w).subtype) Subtype.val_injective (mem_iff_is_integral.1 a.2)) fun f hf => by
      obtain ⟨d, g, a, b, c⟩ := key f
      rw [show aeval w f = 0 from congrArg Subtype.val hf, mul_zero] at b
      exact (mul_eq_zero.1 (c.trans (h g b.symm))).resolve_left a
  exact ⟨φ, fun k => by
    rw [val_of_cross_mul φ (generator_mem_1 w k), ← aeval_X (R := ℤ) w' k]
    exact (congrArg φ (Subtype.ext (aeval_X (R := ℤ) w k).symm)).trans (RingHom.congr_fun e (X k))⟩
theorem prime_quotient_substitution_relations (j : R →+* L) (hj : Function.Injective j) (q : R →+* F) (W : ValuationSubring F) (hq : ∀ x, q x ∈ W) :
    ∃ O : ValuationSubring L, ∀ x, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ W.valuation (q x) < 1) := by
  let β := (IsLocalRing.residue W).comp (q.codRestrict W hq)
  have hβ : ∀ x, β x = 0 ↔ W.valuation (q x) < 1 := fun x => (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let A := (exists_prime_support_log_norm_le j β).map (RingHom.fst _ _)
  have hA : ∀ x, j x ∈ A := fun x => ⟨(j x, β x), ⟨1, x, by simp⟩, rfl⟩
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A) ⟨⟨⟨{a | (a.1, 0) ∈ exists_prime_support_log_norm_le j β}, fun a b => by
    simpa using (exists_prime_support_log_norm_le j β).add_mem a b⟩, zero_mem (exists_prime_support_log_norm_le j β)⟩, fun ⟨_, z, a, rfl⟩ _ b => by simpa [Prod.mul_def] using (exists_prime_support_log_norm_le j β).mul_mem a b⟩ (by
      rw [Ne, Ideal.eq_top_iff_one]
      rintro ⟨d, f, a, b, c⟩
      exact a (hj ((mul_one _).symm.trans b) ▸ c.symm.trans (mul_zero _)))
  refine ⟨O, fun x => ⟨h1 (hA x), fun h => ?_, fun h => O.mem_nonunits_iff.1 (h2 ⟨⟨_, hA x⟩, ⟨1, x, by simp [(hβ x).2 h]⟩, rfl⟩)⟩⟩
  by_contra hn
  rw [← hβ] at hn
  have h0 : j x ≠ 0 := fun e => hn (by rw [hj (e.trans (map_zero j).symm), map_zero])
  rcases O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 h) with e | e
  exacts [h0 e, e (h1 ⟨((j x)⁻¹, (β x)⁻¹), ⟨x, 1, hn, by simp [h0], by simp [hn]⟩, rfl⟩)]
theorem map_mem_valuation_subring_of_forall_mem (i : K →+* L) {t : κ → K} {T : σ → L} (h : ∀ r, i (t r) ∈ mem_valuation_subring_of_over T) {a : K} (ha : a ∈ mem_valuation_subring_of_over t) : i a ∈ mem_valuation_subring_of_over T :=
  mem_valuation_intersection_iff.2 fun O hO => mem_valuation_intersection_iff.1 ha (O.comap i) fun r => mem_valuation_intersection_iff.1 (h r) O hO
theorem mem_valuation_subring_of_pow_mem_1 {T : σ → L} {a : L} {E : ℕ} (inverse_matrix_relations : 0 < E) (h : a ^ E ∈ mem_valuation_subring_of_over T) : a ∈ mem_valuation_subring_of_over T := mem_valuation_intersection_iff.2 fun O hO =>
  (O.valuation_le_one_iff _).1 ((pow_le_one_iff_of_nonneg zero_le' inverse_matrix_relations.ne').1
    (map_pow O.valuation a E ▸ (O.valuation_le_one_iff _).2 (mem_valuation_intersection_iff.1 h O hO)))
theorem galois_action_on_tuples_locally_constant [Algebra K L] [Algebra.IsAlgebraic K L] [Finite κ] (x : κ → L) : IsLocallyConstant fun (g : L ≃ₐ[K] L) k => g (x k) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (Filter.eventually_all.2 fun k => (finite_scale_index.N.eventually_eq_of_finite (x k)).eventually_eq g).mono fun _ => _root_.funext

variable [CharZero K] [IsAlgClosed K]
theorem exists_chart_for_parameter_fiber {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (j : K →+* ℂ) (k : Fin n → ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L),
      IsTranscendenceBasis ℚ T ∧ (∀ a, J (i a) = j a) ∧ (∀ r, i (t r) = T (.inl 0) ^ k r * T (.inr r)) ∧
      ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0 := by
  obtain ⟨L, _, _, _, τ, hτ⟩ := derivation_submodule_transfer K 1
  have := charZero_of_injective_algebraMap (algebraMap K L).injective
  have tr := transcendental_iff.1 (hτ.1.transcendental 0)
  have e : ∀ r, algebraMap K L (t r) = τ 0 ^ k r * (algebraMap K L (t r) / τ 0 ^ k r) := fun r =>
    (mul_div_cancel₀ _ (pow_ne_zero _ (hτ.1.ne_zero 0))).symm
  have b := ht.sumElim_comp hτ
  obtain ⟨z, hz⟩ := (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 (1 + n)
  obtain ⟨J, -⟩ := exists_map_of_aeval_eq_zero_iff b ((hz.restrictScalars (R := ℚ) (algebraMap ℚ _).injective).comp _ finSumFinEquiv.injective)
  have := ht.isAlgebraic_field
  have submodule_size_bound : Countable (matrix_submodule t) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range t).le_aleph0) le_rfl))
  have extension_set_of_finset : Countable K := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (matrix_submodule t) K).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  let f := J.comp (algebraMap K L)
  obtain ⟨s, hs⟩ := (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 f.fieldRange f.rangeRestrictFieldEquiv.symm.injective.countable).1
    (j.comp f.rangeRestrictFieldEquiv.symm.toRingHom)
  refine ⟨L, _, ‹_›, ‹_›, algebraMap K L, s.toRingHom.comp J, Sum.elim τ fun r => algebraMap K L (t r) / τ 0 ^ k r, prime_condition_change_point b ?_,
    fun a => (hs (f.rangeRestrictFieldEquiv a)).trans (congrArg j (f.rangeRestrictFieldEquiv.symm_apply_apply a)), e, tr⟩
  rintro (r | r)
  exacts [coordinate_mem_generated _ (Sum.inl r), Set.mem_of_eq_of_mem (e r) (mul_mem (pow_mem (coordinate_mem_generated _ (Sum.inl 0)) _) (coordinate_mem_generated _ (Sum.inr r)))]
theorem exists_integral_polynomial_relation_1 [Fintype σ] {T : σ → K} (hT : IsTranscendenceBasis ℚ T) {x : K} {Z : ℕ} (x0 : x ≠ 0) (h : BoundedAlgebraicInteger T x Z) (d : finrank_adjoin_le_card_of_galois_labels T x ≤ Z) :
    ∃ (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ) (N : ℕ), Q.eval₂ (eval_int_mv_polynomial T) x = 0 ∧ ν.degree = (Q.coeff 0).totalDegree ∧
      N = ((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν).natAbs ∧ 0 < N ∧ N ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) := by
  have := hT.isAlgebraic_field
  obtain ⟨Q, -, -, eva_104, definable_exists_finite_coefficient_data⟩ := box_parametrization_principle.binary_cubic_covariant_holds σ K T hT x h.1
  obtain ⟨a, b⟩ := level_subgroup.analytic_composition_bound σ _ _ _ (definable_exists_finite_coefficient_data _ _ (one_le_two_pow_1 Z) h 0)
  have ne : Q.coeff 0 ≠ 0 := fun e => minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral (R := matrix_submodule T) x) x0
    ((algebraMap (matrix_submodule T) K).injective (by rw [← Polynomial.coeff_map, ← eva_104, Polynomial.coeff_map, e, map_zero, map_zero]))
  obtain ⟨ν, n1, power_growth_estimate_of_le_pow⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 ne) fun s : σ →₀ ℕ => s.sum fun _ e => e
  have dg : ν.degree = (Q.coeff 0).totalDegree := power_growth_estimate_of_le_pow.symm
  refine ⟨Q, ν, _, by rw [← Polynomial.eval_map, eva_104, Polynomial.eval_map_algebraMap, minpoly.aeval], dg, rfl,
    Int.natAbs_pos.2 (mul_ne_zero (Int.natCast_ne_zero.2 (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne')
      (mem_support_iff.1 n1)), ?_⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have le : ∑ i, ν i ≤ Z * Z := (Finsupp.degree_eq_sum ν).symm.trans_le (dg.trans_le (a.trans (Nat.mul_le_mul_right _ d)))
  refine finite_span_pow_mul_and_finrank_le ((Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)).trans ((Nat.factorial_le le).trans
    ((Nat.factorial_le_pow _).trans (by rw [pow_mul 2]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)))) ?_
  have := (b ν).trans (show _ ≤ (2 : ℝ) ^ ((Z + 1) * Z) by rw [← pow_succ', ← pow_mul]; exact effective_bound_of_prime_power_window (Nat.mul_le_mul_left _ d))
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

end finite_scale_index.H.PolynomialValuation_9
