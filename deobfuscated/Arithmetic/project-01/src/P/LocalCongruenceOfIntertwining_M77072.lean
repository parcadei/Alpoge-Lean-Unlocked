import P.RadicalModuleHypotheses_M20782
import P.ExistsExponentialCountingParameters_M85387
set_option autoImplicit false

open MvPolynomial NumberField SmoothHypersurfaces_1

namespace ProjectiveVarieties_1
namespace siegel_locus_condition
open SmoothHypersurfaces_1.ValuedPolynomialMaps

theorem matrix_coordinate_polynomial_of_nondegenerate {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : relation_monomials s N d → A) : map f (sum_relation_monomials x) = sum_relation_monomials fun α => f (x α) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)

attribute [local irreducible] relation_monomials sum_relation_monomials matrix_action_on_polynomial

theorem local_congruence_of_intertwining {L : Type} [Field L] {A B : ℝ} {t : L} (l : A ≤ B) (s : Pol_100 A t) : Pol_100 B t :=
  ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩

theorem exists_common_exceptional_integer (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) {s N n d a b : ℕ} {θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)} (𝒞 : AdmissiblePolynomialFamily s N n d a b θ) {K : Type} [Field K] [CharZero K]
    (x : relation_monomials s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (valuation_eq_uniformizer_pow_2 : ¬ 𝒞.P K (sum_relation_monomials x)) :
    ∃ u : MvPolynomial (relation_monomials s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : relation_monomials s N d → F),
      (∀ P : MvPolynomial (relation_monomials s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ 𝒞.P F (sum_relation_monomials y) := by
  let f : MvPolynomial (relation_monomials s N d) ℚ →+* K := (aeval x : MvPolynomial (relation_monomials s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := 𝒞.tangent_finrank_eq_trdeg_of_adjoin_eq_top (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K (sum_relation_monomials fun α => Ideal.Quotient.mk _ (X α))
    ((exists_subst_hom_preserving_constant s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y h ne p => valuation_eq_uniformizer_pow_2 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (relation_monomials s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (by
    rw [matrix_coordinate_polynomial_of_nondegenerate]
    exact (congrArg (fun t => 𝒞.P F (sum_relation_monomials t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [matrix_coordinate_polynomial_of_nondegenerate] at r
  exact (congrArg (fun t => 𝒞.P K (sum_relation_monomials t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem elim (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) (eval_product_coeff_relation : arithmetic_action_intermediate_valuation) (s N c d : ℕ) : ∃ (q : ℕ) (ψ : Fin q → MvPolynomial (relation_monomials s N d) ℚ),
    ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : relation_monomials s N d → F),
      (iterated_derivative_bound c d O (sum_relation_monomials y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := by
  obtain ⟨e⟩ := eval_product_coeff_relation s N c d
  refine ⟨e.t, fun l => coefficient_eval_hom (sum_relation_monomials (X : relation_monomials s N d → MvPolynomial (relation_monomials s N d) ℚ)) (e.φ l), fun F _ _ O y => ?_⟩
  obtain ⟨m1, dot_product_singleton_words⟩ := (exists_subst_hom_preserving_constant s N F 0).2.2.2.2.1 d y
  have c1 : (∀ α, (sum_relation_monomials y).coeff α ∈ O) ↔ ∀ i, y i ∈ O := by
    refine ⟨fun h α => ?_, fun h β => ?_⟩
    · rw [← dot_product_singleton_words α]
      exact h _
    · by_cases m : β ∈ relation_monomials s N d
      · have e := dot_product_singleton_words ⟨β, m⟩
        rw [show (sum_relation_monomials y).coeff β = y ⟨β, m⟩ from e]
        exact h _
      · rw [notMem_support_iff.1 fun z => m (m1 z)]
        exact O.zero_mem
  have ev : ∀ l, coefficient_eval_hom (sum_relation_monomials y) (e.φ l) = aeval y (coefficient_eval_hom (sum_relation_monomials (X : relation_monomials s N d → MvPolynomial (relation_monomials s N d) ℚ)) (e.φ l)) := fun l => by
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (relation_monomials s N d) ℚ →+* F, ∀ P, aeval y P = f P :=
      ⟨(aeval y : MvPolynomial (relation_monomials s N d) ℚ →ₐ[ℚ] F).toRingHom, fun _ => rfl⟩
    have h := ((exists_subst_hom_preserving_constant s N _ (sum_relation_monomials (X : relation_monomials s N d → MvPolynomial (relation_monomials s N d) ℚ))).2.2.2.2.2.1 F f).2.2.2.1 (e.φ l)
    have e' : (fun α => f (X α)) = y := funext fun α => (hf _).symm.trans (aeval_X y α)
    rw [matrix_coordinate_polynomial_of_nondegenerate, e'] at h
    rw [h, hf]
  rw [e.good F O (sum_relation_monomials y) m1, c1]
  exact and_congr_right fun _ => exists_congr fun l => by rw [ev]

end siegel_locus_condition
open siegel_locus_condition SmoothHypersurfaces_1.ValuedPolynomialMaps

theorem translated_threshold_of_radical_hypotheses : RadicalModuleHypotheses → arithmetic_action_intermediate_valuation → PointSubgroupData → SmoothHypersurfaces_1.log_height_ratio_bound_by_discriminant → SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition → local_dedekind_condition → uniform_bound_of_local_polynomial_conditions → TranslatedThresholdFamily := by
  intro analytic_growth_bound_of_local_estimates eval_product_coeff_relation fb exists_support_pairing sh sp st s N n d a b c₀ θ 𝒞 mul_idempotent_both r
  have exists_subst_hom_preserving_constant := analytic_growth_bound_of_local_estimates.matrix_action_on_polynomial
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, g_of_lefschetz_and_symmetric_operators⟩ := elim exists_subst_hom_preserving_constant eval_product_coeff_relation s N (N - (n + 1)) d
  have valuation_bound_weighted_family : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => valuation_eq_one_iff_mem_and_inv.2 ⟨h, trivial, trivial⟩
  obtain ⟨c, hc⟩ := st (relation_monomials s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → 𝒞.P F (sum_relation_monomials y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → iterated_derivative_bound (N - (n + 1)) d O (sum_relation_monomials y)) → bounded_number_field_polynomial c M (sum_relation_monomials y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨L, _, _, _, γ, l, z⟩ := h hr M M0 p go
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => local_congruence_of_intertwining (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (z α)⟩) (by
    intro K _ _ x top
    by_cases base_bound_of_witness : 𝒞.P K (sum_relation_monomials x)
    swap
    · obtain ⟨u, u0, h⟩ := exists_common_exceptional_integer exists_subst_hom_preserving_constant 𝒞 x top base_bound_of_witness
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    by_cases z : ∃ l, aeval x (ψ l) ≠ 0
    swap
    · refine ⟨1, 0, by simp, fun F _ _ y h _ _ M M0 _ go => ?_⟩
      obtain ⟨l, u⟩ := ((g_of_lefschetz_and_symmetric_operators F ⊤ y).1 (go ⊤ (valuation_bound_weighted_family (Nat.cast_ne_zero.2 M0.ne')))).2
      exact (z ⟨l, mt (h _) (valuation_eq_one_iff_mem_and_inv.1 u).1⟩).elim
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuation_eq_one_iff_mem_and_inv]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, pow_mul_mem_of_span_mul_le o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, f, g, ind, pair_eq_code_of_equality, al, fr⟩ := fb s N n d a b c₀ θ 𝒞 mul_idempotent_both ℚ K (sum_relation_monomials x) _ base_bound_of_witness ((Set.toFinite _).image _) fun T u O o v => ⟨sum_relation_monomials x, 1,
      (g_of_lefschetz_and_symmetric_operators K O x).2 ((tt O o).1 ⟨T, u, v⟩), (exists_subst_hom_preserving_constant s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw, h1⟩ := exists_support_pairing K _ q p m x ψ τ f top z ind pair_eq_code_of_equality fun O o => by
      simpa only [tt O o] using fr O o
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := sp s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨a', h1⟩ := h1 r
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, h_loc_19123, h3⟩ := exists_exponential_counting_parameters a' one_pos b'
    refine ⟨u * u₀, c, by rw [map_mul]; exact mul_ne_zero u1 u0, fun F _ _ y h ne hr M M0 _ go => ?_⟩
    obtain ⟨H, H1, l1, exists_square_decomposition_of_quartic⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y H hr H1 h ne fun j => local_congruence_of_intertwining (l1 _ (h1 F y M hr M0 h
      (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (g_of_lefschetz_and_symmetric_operators F O y).1 (go O v)) j)) (sh F _).1
    exact ⟨L, _, ‹_›, _, g', rk.trans h_loc_19123, fun α => local_congruence_of_intertwining exists_square_decomposition_of_quartic (z' α)⟩)
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : relation_monomials s N d → K, sum_relation_monomials y = F := ⟨_, ((exists_subst_hom_preserving_constant s N K F).2.2.2.1 d (𝒞.basic K F p).1).2.2.2⟩
  exact hc K y hr M M0 p go
end ProjectiveVarieties_1
