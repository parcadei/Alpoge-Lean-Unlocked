import P.PolynomialSizeBounds_M30886
import P.BoundedAdjoinMono_M97791
import P.EvalMonomialMemWeightFiltration_M71251
import P.GaloisModelCoefficientBound_M48973
import P.MemBinaryPadicWeightFiltrationOfLe_M36589

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Fintype (card)
open w_arith.AllDegreesForm_1

namespace polynomial_size_arithmetic_bound

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem witt_submodule_add_le (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (x : η → WittVector p S) (a b : ℝ) :
    SeparatingFormFamily.witt_evaluation_submodule p K n x a * SeparatingFormFamily.witt_evaluation_submodule p K n x b ≤ SeparatingFormFamily.witt_evaluation_submodule p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem le_mul_witt_evaluation_submodule (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (x : η → WittVector p S) (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * SeparatingFormFamily.witt_evaluation_submodule p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem witt_coordinate_span_mono {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    witt_coordinate_span_1 p K n k r ≤ witt_coordinate_span_1 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans (by exact_mod_cast h))

private theorem sum_power_bound_of_le_genus {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end polynomial_size_arithmetic_bound

open polynomial_size_arithmetic_bound in
theorem arithmetic_polynomial_bound_13 : polynomial_size_arithmetic_bound := by
  intro hL relative_integrality_2 γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g pro_100 den cof num ρ' hn hP hg hsize hb h_loc_17569 p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) S).injective p
  obtain ⟨t, IntegralFieldExtensions_4, u, hX, h_le_1681, hu, ht, h_arg_3886, hus, hDs, h_loc_19268, -, h_le_42⟩ :=
    galois_model_size_bound hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, exists_square_parameter_configuration, hlast⟩ := hchain S t IntegralFieldExtensions_4 h_le_1681
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a)
  let J := SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y
  let h_loc_14657 := SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n (fun o : Option ι => o.elim IntegralFieldExtensions_4 t) k
  let h_loc_1953 := witt_coordinate_span_1 p (padic_matrix_set_transform p) n k fun i => eval_nested_mv_polynomial cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (padic_matrix_set_transform p) n _ S y
  have h_lt_130 : k ≤ g := by omega
  have h_le_2554 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := sum_power_bound_of_le_genus h_lt_130
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans h_le_2554)
  have h_le_4764 : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans h_le_2554)
  have hO : h_loc_14657 ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim IntegralFieldExtensions_4 t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [h_arg_3886, ht _]
    simpa using this
  have hρ : ∀ i, eval_nested_mv_polynomial cS t (𝒜.ρ i) = witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [is_adapted_family.witt_discriminant_condition.witt_eval_specialize, h_loc_17569 (WittVector p S)
      (fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-eval_nested_mv_polynomial cS t (𝒜.ρ i)) * hu
  have hR : h_loc_1953 ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => witt_coordinate_span_1 p (padic_matrix_set_transform p) n k r) (funext hρ)).le.trans
      ((witt_elimination_of_invariance hL _ _ u hus k).trans (mul_le_mul' (witt_coordinate_span_mono _ (h_lt_130.trans h_le_4764)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (padic_matrix_set_transform p) S, (C ⊔ h_loc_1953) * h_loc_14657 ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ h_loc_1953) * h_loc_14657
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((le_mul_witt_evaluation_submodule hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (witt_submodule_add_le hL _ _ _)
  have h_le_3601 : ∀ C : Submodule (padic_matrix_set_transform p) S,
      (C ⊔ h_loc_1953) * h_loc_14657 * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((witt_submodule_add_le hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans h_le_2554
  refine ⟨𝒞, h0, fun a ha => ⟨(exists_square_parameter_configuration a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, h_loc_6642, h_loc_6280, h_loc_23653, h_loc_17231, hPR⟩ := galois_model_coefficient_bound relative_integrality_2 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' h_le_2554 S x E hE hnum t IntegralFieldExtensions_4 hX h_le_1681 hDs h_le_42 (pro_100 a) q
      ((𝒞 a ⊔ h_loc_1953) * h_loc_14657) fun f => (exists_square_parameter_configuration a ha).2 f hq
    exact ⟨P, R, h_loc_6642, h_loc_6280, h_loc_23653, sup_le_sup_left (h_le_3601 _) _ h_loc_17231, h_le_3601 _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end w_arith.FixedDegree_1
