module
public import P.AlgOfSizeMono_M06204
public import P.EffectiveFormBoundMono_M94007

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1 number_field_valuation_condition_17.PolynomialHomomorphism

namespace absolute_value_condition_4

variable {K τ : Type} [Field K]

def specialise_1 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ H).map (aeval y).toRingHom

theorem eval_specialise (y : τ → K) (H : MvPolynomial (Option τ) ℤ) (a : K) :
    (specialise_1 y H).eval a = aeval (fun o : Option τ => o.elim a y) H := by
  induction H using MvPolynomial.induction_on with
  | C n => simp [specialise_1, optionEquivLeft_C]
  | add p q hp hq =>
    simp only [specialise_1, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [specialise_1, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem specialise_ne_zero [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial (Option τ) ℤ}
    (hH : H ≠ 0) : specialise_1 y H ≠ 0 := by
  have h0 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    hH ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ τ H).coeff k ≠ 0 := by
    by_contra h
    push_neg at h
    exact h0 (Polynomial.ext fun k => by rw [h k, Polynomial.coeff_zero])
  intro hs
  apply hk
  have h1 : aeval y ((optionEquivLeft ℤ τ H).coeff k) = 0 := by
    have := congrArg (fun p => Polynomial.coeff p k) hs
    simpa [specialise_1, Polynomial.coeff_map] using this
  rw [← aeval_map_algebraMap ℚ] at h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hy.eq_zero_of_aeval_eq_zero _ h1, map_zero])

open Classical in
def bounded_coordinate_values [Fintype τ] (y : τ → K) (g : ℕ) : Finset K :=
  ((auxiliary_polynomial_family_1 (Option τ) g).filter fun H => H ≠ 0 ∧ Bounded_1 g H).biUnion fun H => (specialise_1 y H).roots.toFinset

theorem mem_bounded_algebraic_set [CharZero K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {a : K}
    (ha : Alg_102 g y a) : a ∈ bounded_coordinate_values y g := by
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_analytic_40⟩ := ha
  unfold bounded_coordinate_values
  refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨mem_polynomial_finset_of_bounded h_loc_24104, h_ne_zero_173, h_loc_24104⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialise_ne_zero hy h_ne_zero_173), Polynomial.IsRoot, eval_specialise]
  exact h_analytic_40

theorem alg_of_size_of_mem [Fintype τ] {y : τ → K} {g : ℕ} {a : K} (ha : a ∈ bounded_coordinate_values y g) : Alg_102 g y a := by
  classical
  unfold bounded_coordinate_values at ha
  obtain ⟨H, hH, ha⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨-, h_ne_zero_173, h_loc_24104⟩ := Finset.mem_filter.1 hH
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot, eval_specialise] at ha
  exact ⟨H, h_ne_zero_173, h_loc_24104, ha.2⟩

theorem card_bounded_algebraic_set_le [Fintype τ] (y : τ → K) (g : ℕ) :
    (bounded_coordinate_values y g).card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
  classical
  unfold bounded_coordinate_values
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ H ∈ (auxiliary_polynomial_family_1 (Option τ) g).filter (fun H => H ≠ 0 ∧ Bounded_1 g H), (specialise_1 y H).roots.toFinset.card
      ≤ ∑ _H ∈ (auxiliary_polynomial_family_1 (Option τ) g).filter (fun H => H ≠ 0 ∧ Bounded_1 g H), g := by
        refine Finset.sum_le_sum fun H hH => ?_
        have h_loc_24104 := (Finset.mem_filter.1 hH).2.2
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        refine Polynomial.natDegree_map_le.trans ?_
        rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans h_loc_24104.1
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        simpa using card_auxiliary_polynomial_family_le (σ := Option τ) (e := g)

end absolute_value_condition_4

open absolute_value_condition_4 absolute_value_bound_of_growth_duality in
theorem absolute_value_estimate_1 : absolute_value_condition_4 := by
  classical
  intro G G' blo_104 hT E g ι _ w hw hgen
  have hG := blo_104.1
  have h_loc_23921 : Pol_100.EquivariantRadialContraction G := hT.1
  have two_le : ∀ x, 2 * x + 2 ≤ G x := fun x => by
    have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 x
    nlinarith
  set S := bounded_coordinate_values E.y g with hS
  set 𝒢 := S ∪ S.image (fun x : E.K => x⁻¹) with h𝒢
  have hgm : g ≤ G^[5] g := (Nat.le_add_right g 5).trans (add_le_iterate_succ_of_le_iterate_2 hG g 5)
  have h_measurable_43 : G g ≤ G^[5] g := by simpa using maj_100 hG g (show 1 ≤ 5 by norm_num)
  have hcard : 𝒢.card ≤ G^[5] g := by
    have h1 : S.card ≤ G^[4] g := by
      refine (card_bounded_algebraic_set_le E.y g).trans ((lifted_growth_product_bound hG g _).trans ?_)
      rw [show G^[4] g = G^[3] (G g) from Function.iterate_succ_apply G 3 g]
      refine (hG.1.iterate 3) ?_
      have := hw.1
      have := two_le g
      omega
    have h2 : 2 * G^[4] g ≤ G^[5] g := by
      have := two_le (G^[4] g)
      rw [show G^[5] g = G (G^[4] g) from Function.iterate_succ_apply' G 4 g]
      omega
    calc 𝒢.card ≤ S.card + (S.image fun x : E.K => x⁻¹).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ G^[5] g := by omega
  have h_loc_20058 : ∀ x ∈ 𝒢, Alg_102 (G^[5] g) E.y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact alg_111 (alg_of_size_of_mem hx) hgm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have dependent_of_height_axioms := alg_of_size_of_mem ha
      exact alg_111 (h_loc_23921.1 E g a a dependent_of_height_axioms dependent_of_height_axioms).2.2.2.1 h_measurable_43
  have h_lt_729 : E.Inv_100 (G^[5] g) w := ⟨hw.1.trans hgm, hw.2.1.trans hgm, fun l => alg_111 (hw.2.2 l) hgm⟩
  obtain ⟨h, h_loc_13043, log_height_linear_family, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hT.2.2.1 E (G^[5] g) ι w 𝒢 h_lt_729 hgen ⟨hcard, h_loc_20058⟩
  have intermediate_field_integrality_33 : G (G^[5] g) ≤ G' g := by
    have := iterate_le_majorant blo_104 g (n := 6) (by norm_num)
    rwa [Function.iterate_succ_apply'] at this
  refine ⟨h, effective_form_bound_mono h_loc_13043 intermediate_field_integrality_33, log_height_linear_family, fun F _ w' hs hw' => ?_⟩
  obtain ⟨z, h_loc_22566, hzw⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F w' hs hw'
  refine ⟨z, fun a ha => ?_, fun l => (hzw l).2⟩
  have haS : a ∈ S := mem_bounded_algebraic_set E.indep ha
  have h_le_6884 : a ∈ z.A := h_loc_22566 a (Finset.mem_union_left _ haS)
  refine ⟨h_le_6884, fun h0 wed_100 => ?_⟩
  have h_loc_1265 : a⁻¹ ∈ z.A := h_loc_22566 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS))
  have hφ : z.φ ⟨a, h_le_6884⟩ * z.φ ⟨a⁻¹, h_loc_1265⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hva : z.val a = z.φ ⟨a, h_le_6884⟩ := by simp [w_arith.V.FieldValuedPoint.val, h_le_6884]
  rw [hva] at wed_100
  rw [wed_100, zero_mul] at hφ
  exact zero_ne_one hφ

end Corollaries_1.LogCotangent_1
