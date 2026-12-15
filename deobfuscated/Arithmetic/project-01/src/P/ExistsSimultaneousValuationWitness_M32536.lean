import P.PolynomialSizeBounds_M82975
import P.IsIntegralOfPrimeLocalTests_M99478
set_option autoImplicit false

namespace SmoothHypersurfaces_1
open MvPolynomial NumberField IsDedekindDomain
namespace ArithmeticPolynomials_9
variable {n : ℕ}
theorem succ_mul_choose {A : Type} [CommRing A] {u : A} (h : IsUnit u) {F : MvPolynomial (Fin n) A} (s : IsSmoothForm_1 F) : IsSmoothForm_1 (C u * F) :=
  fun k _ φ x a b => by
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, (h.map φ).mul_right_eq_zero] at a b
    exact s k φ x a b
theorem subst_C_mul {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (a : A) (F : MvPolynomial (Fin n) A) : subst g (C a * F) = C a * subst g F :=
  (map_mul _ _ _).trans (congrArg (· * subst g F) (aeval_C _ a))
variable (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) {K : Type} [Field K]
include exists_subst_hom_preserving_constant
theorem exists_simultaneous_valuation_witness (F : MvPolynomial (Fin n) K) (a α : Kˣ) (g γ : GL (Fin n) K) :
    C (α : K) * subst γ.val F = C ((α * a⁻¹ : Kˣ) : K) * subst (g⁻¹ * γ).val (C (a : K) * subst g.val F) := by
  rw [subst_C_mul, (exists_subst_hom_preserving_constant n K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel_right]
theorem move (O : ValuationSubring K) {a : K} {m : GL (Fin n) K} {G : MvPolynomial (Fin n) K} (v : O.valuation a = 1)
    (h : ∀ i j, m.val i j ∈ O ∧ (m⁻¹).val i j ∈ O) (g : iterated_derivative_bound O G) : iterated_derivative_bound O (C a * subst m.val G) := by
  obtain ⟨F, rfl, s⟩ := g
  obtain ⟨m₀, e⟩ := ArithmeticPolynomials_9.lift O m h
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : O, O.subtype a₀ = a := ⟨⟨a, (O.valuation_le_one_iff a).1 v.le⟩, rfl⟩
  exact ⟨C a₀ * subst m₀.val F, by rw [map_mul, map_C, ((exists_subst_hom_preserving_constant n O F).2.2.2.2.2.1 K O.subtype).1, e],
    succ_mul_choose ((O.valuation_eq_one_iff a₀).2 v) ((exists_subst_hom_preserving_constant n O F).2.2.2.2.1 m₀ s)⟩
end ArithmeticPolynomials_9

theorem szpiro_of_ideal_bound : arithmetic_action_intermediate_valuation → substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → polynomial_size_local_condition → polynomial_size_dedekind_prime_condition → PoleBoundData → ideal_parameter_bound → Szpiro_1 := by
  classical
  intro el exists_subst_hom_preserving_constant gi rel_index_eq_map_mul_ker sh admissible_polynomial_family_estimate map_tensor_action_1 n d r d3
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, g1⟩ := admissible_polynomial_family_estimate n r
  obtain ⟨c₂, g2⟩ := admissible_polynomial_family_estimate 1 r
  obtain ⟨c, hc⟩ := map_tensor_action_1 n d r d3
  refine ⟨r * (c * (1 + c₁ + c₂)), fun K _ _ hr S F hF transfer_invariant_valuation_predicate => ?_⟩
  obtain ⟨P0, D1, residue_polynomial_1⟩ := ArithmeticPolynomials_9.isi_100 S
  obtain ⟨ist_101, ite_101⟩ := rel_index_eq_map_mul_ker.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (rel_index_eq_map_mul_ker.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := ist_101 O
      · exact ValuationSubring.mem_top _
      · exact (ite_101 S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (ArithmeticPolynomials_9.integer_specialization_nonvanishing q)
  have eighth_power_derivation_relation : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (exists_subst_hom_preserving_constant n K F).1]
  have cont_diff_at_smul_fderiv_apply : ∀ (α : Kˣ) (γ : GL (Fin n) K), IsSmoothForm_1 (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := transfer_invariant_valuation_predicate v₀ n0
    rw [ArithmeticPolynomials_9.exists_simultaneous_valuation_witness exists_subst_hom_preserving_constant F a α g γ, ← q]
    exact ArithmeticPolynomials_9.succ_mul_choose (Units.isUnit _) ((exists_subst_hom_preserving_constant n K _).2.2.2.2.1 _ (((exists_subst_hom_preserving_constant n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, padic_value_prime_zpow⟩ := e.ne K F d0 hF (eighth_power_derivation_relation ▸ cont_diff_at_smul_fderiv_apply 1 1)
  obtain ⟨S₀, h₀⟩ := ArithmeticPolynomials_9.exists_common_exceptional_integer (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → iterated_derivative_bound (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := transfer_invariant_valuation_predicate v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [eighth_power_derivation_relation]
      exact (gi n d e K _ F hF (ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ padic_value_prime_zpow k.1 k.2.1⟩
  choose a g def_101 ist_100 using ch
  obtain ⟨s, hs⟩ := ArithmeticPolynomials_9.scalar_of_preserves_annihilator K
  obtain ⟨γ, b, exi_122, block_diagonal_adjoint, hb⟩ := g1 K hr S₀ g fun v m => (def_101 v m).2
  obtain ⟨γ', b', h_loc_8465, bl', hb'⟩ := g2 K hr S₀ (fun v => s (a v)) fun v m => (congrArg s (def_101 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((exists_subst_hom_preserving_constant n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K hr (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos exi_122 h_loc_8465) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := ist_101 O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (cont_diff_at_smul_fderiv_apply α γ)).imp fun _ => t _⟩
    obtain ⟨u, triple_sub_one_mul_eq_zero⟩ := ArithmeticPolynomials_9.factorial_mem_prime_of_log_norm_bound _ o
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := ArithmeticPolynomials_9.factorial_mem_prime_of_log_norm_bound _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [ArithmeticPolynomials_9.exists_simultaneous_valuation_witness exists_subst_hom_preserving_constant F (a v) α (g v) γ]
    refine ArithmeticPolynomials_9.move exists_subst_hom_preserving_constant _ (ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ (Units.ne_zero _) (mm _ w.1) (ArithmeticPolynomials_9.compressed_linear_combination _ mem_subfield_of_algebraic_sequence (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (ist_100 v fun m => ite_101 S v m triple_sub_one_mul_eq_zero)
    rw [mul_inv_rev, inv_inv]
    exact ArithmeticPolynomials_9.compressed_linear_combination _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, binary_cubic_covariant⟩ := ArithmeticPolynomials_9.exists_exponential_counting_parameters c D1 exi_122 h_loc_8465 P0 block_diagonal_adjoint bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [ArithmeticPolynomials_9.subst_C_mul, (exists_subst_hom_preserving_constant n K F).2.1, hr] at y
  rw [mul_assoc (r : ℝ), ← residue_polynomial_1]
  exact y.trans (mul_le_mul_of_nonneg_left binary_cubic_covariant r.cast_nonneg)

end SmoothHypersurfaces_1
