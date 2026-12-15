import P.IsNumberRingBound_M64382
import P.ConjugateFrameSections_M50403
import P.MemBinaryPadicWeightFiltrationOfLe_M36589
import P.HeightMulLe_M26584
import P.NumberFieldPolynomialBoundHolds_M93010
import P.ModularSizeMulLe_M66370
import P.MulMemWeightFiltrationAdd_M46901
import P.MemBinaryPadicWeightFiltrationOfLe_M70218
import P.MulEqIffOfUnitRelation_M26415
import P.GrowthDuality_M77097

noncomputable section
namespace w_arith.IndependentTriple.four_term_bounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition Height
open V V.is_adapted_family
open V.is_adapted_family.witt_discriminant_condition V.is_adapted_family.analytic_image_condition_3
open V.EffectiveForm_1 V.EffectiveForm_1.FiniteIndexData
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)


def witt_polynomial_family {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ σ ν ζ φ : Type}
    (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (c : γ → WittVector p (padic_matrix_set_transform p)) (A : Fin m → Pol_101 (padic_matrix_set_transform p) fun _ : σ => n)
    (R : Fin m → φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n) (h : MvPolynomial σ (padic_matrix_set_transform p)) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S)
    (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → WittCoordinateLift p ζ S),
    let c' := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)
    (eval_nested_mv_polynomial c' x 𝒜.D).coeff 0 ≠ 0 → eval_polynomial_mv_polynomial c' x Θ 𝒜.W = 0 →
    (∀ f i, eval_nested_mv_polynomial c' x 𝒜.D * Z f i = eval_polynomial_mv_polynomial c' x Θ (𝒜.z f i)) →
    (∀ f, eval_nested_mv_polynomial c' x 𝒜.D * β f = eval_polynomial_mv_polynomial c' x Θ (𝒜.β f)) →
    ∃ q : Fin m → S, (∀ i f, q i = padic_coordinate_eval (β f) (R i f) (Z f)) ∧
      ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (disjoint_average_norm_dist_bounds p (fun _ : σ => n) _ h) =
        ∑ i, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (A i) * q i

section Input

open Classical in
theorem polynomial_jet_growth_estimate (growth_duality_hypotheses_of_size_bounds : GrowthDualityHypotheses) {γ σ ν ζ φ : Type}
    [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ is_adapted_family.IndependentTriple (σ ⊕ ν) φ) ℤ)
    (num : pol_104 ζ φ → MvPolynomial (Option γ ⊕ is_adapted_family.IndependentTriple (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : CompatiblePolynomialPresentation 𝒜 (n * k) e den cof num) (h_arg_6635 : ℕ)
    (h_loc_15881 : ∀ (R : Type) [CommRing R] (c : Option γ → R), (specialize c cof).totalDegree ≤ h_arg_6635) :
    ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (padic_matrix_set_transform p))
      (c : γ → WittVector p (padic_matrix_set_transform p)),
      (∀ g, c' (some g) = c' none * c g) → ∀ (m : ℕ) (A : Fin m → Pol_101 (padic_matrix_set_transform p) fun _ : σ => n)
      (R : Fin m → φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n) (h : MvPolynomial σ (padic_matrix_set_transform p)), h ≠ 0 →
      h.totalDegree ≤ e →
      (∀ i, A i ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 k) → witt_polynomial_family 𝒜 c A R h →
      ∀ (τ : is_adapted_family.IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (is_adapted_family.IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ n * k + 2 + h_arg_6635, witt_homogeneous_certificate p _ n (specialize c' den) (fun l => specialize c' (num l))
        is_adapted_family.IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'' := by
  intro p _ c' c hc m A R h h0 he h_le_1577 com_102 τ s s' hs hτ k'' hk''
  obtain ⟨-, -, -, positive_matrix_family_data, h_loc_20170⟩ := growth_duality_hypotheses_of_size_bounds p (PrimeLocalAnalysis.padic_matrix_set_transform p) n
  choose R' hR' using fun i f => h_loc_20170 k (R i f) hn ((h_le_1577 i).2 f)
  choose A' hA' using fun i => h_loc_20170 k (A i) hn (h_le_1577 i).1
  have hk : ((n * k + 2 + h_arg_6635 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have lie_103 : (0 : ℝ) ≤ h_arg_6635 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_1137 : ∀ i f b, pull p _ n (optional_variable_index_1 (ι := σ ⊕ ν) b f) (R' i f) ∈
      weight_filtration_1 p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (positive_matrix_family_data _ (variable_inclusion_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact Alg_101.mem_weight_filtration_of_mem_unit_submodule (hR' i f).1)
  have h_loc_17797 : ∀ i j b, extend_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weight_filtration_1 p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_1137 i f b)
  have h_loc_3702 : ∀ i f, pull p _ n (optional_variable_index_1 (ι := σ ⊕ ν) true f) (R' i f) ∈
      weight_filtration_1 p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (positive_matrix_family_data _ (variable_inclusion_injective true f)).1 τ _ _ (mem_weight_filtration_of_le_3 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
      (x : WittCoordinateLift p (IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ) S),
      (witt_vector_mv_polynomial_eval p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, witt_vector_mv_polynomial_eval p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        witt_vector_mv_polynomial_eval p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (extend_coordinate_data_1 p _ n (R' i) -
        integral_model_variable p _ n (.inl (.inr (.inr 0))) * combine_coordinate_data p _ n (R' i)) = 0) ∧
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (sum_coordinate_data p _ n (β := pol_104 ζ φ) (specialize c' den) *
          disjoint_average_norm_dist_bounds p _ _ (rename (fun s => Sum.inl (IndependentTriple.exists_torsion_scalar_translate s)) (exists_homogeneous_extension e h)) -
        ∑ i, pull p _ n Sum.inl (lift_analytic_coordinates p _ n c' cof (A' i)) * extend_coordinate_data_1 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
    simp only [witt_eval_specialize] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c' g) with h_mem_621
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g) with hcc
    have hden : IsUnit (eval_nested_mv_polynomial cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨h_arg_681, h_loc_3586⟩ := hN.exists_left_inv
    have h_loc_23925 : h_arg_681 * x (.inl (.inl none)) = 1 := h_loc_3586
    set t : σ ⊕ ν → WittVector p S := fun l => h_arg_681 * x (.inl (.inl (some l))) with h_arg_6956
    have h_loc_15872 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_loc_23925
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -eval_nested_mv_polynomial cc t (𝒜.W.coeff 0) with h_arg_6060
    have hΘ : eval_polynomial_mv_polynomial cc t Θ 𝒜.W = 0 := by
      rw [eval_polynomial_mv_polynomial, 𝒜.monic.eq_X_add_C hW]
      simp [h_arg_6060]
    obtain ⟨hunit, local_valuation_transfer_of_variable_family, h_loc_8005⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_loc_15872 ht hΘ
    obtain ⟨-, -, hD, hB, h_loc_6260, -, -⟩ := hunit.1 hden
    obtain ⟨hz, number_field_polynomial_4⟩ := (h_loc_8005 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz number_field_polynomial_4 local_valuation_transfer_of_variable_family h_loc_6260
    obtain ⟨h_loc_9331, h_mem_583⟩ := hD.exists_left_inv
    obtain ⟨q, hqv, h_le_3097⟩ := com_102 S t Θ (fun f => h_loc_9331 * eval_polynomial_mv_polynomial cc t Θ (𝒜.β f))
      (fun f j => h_loc_9331 * eval_polynomial_mv_polynomial cc t Θ (𝒜.z f j)) (witt_coeff_zero_ne_zero_of_mul_eq_one hD) hΘ
      (fun f j => cancel_inverse_factors h_mem_583 _) (fun f => cancel_inverse_factors h_mem_583 _)
    have hQ : ∀ i f, q i = witt_ghost_component p n S (h_loc_9331 * eval_polynomial_mv_polynomial cc t Θ (𝒜.β f)) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun j => h_loc_9331 * eval_polynomial_mv_polynomial cc t Θ (𝒜.z f j)) (R i f) := fun i f => hqv i f
    have h_loc_10036 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f b)) * (h_loc_9331 * eval_polynomial_mv_polynomial cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination h_loc_9331 * hz f b j - x (.inr (some (f, b, j))) * h_mem_583
    have h_loc_16840 : ∀ i f b, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (pull p _ n (optional_variable_index_1 b f) (R' i f)) =
        witt_ghost_component p n S (x (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f b))) ^ (n * k) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun j => h_loc_9331 * eval_polynomial_mv_polynomial cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(positive_matrix_family_data _ (variable_inclusion_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ optional_variable_index_1 b f) _ (witt_coeff_zero_ne_zero_of_mul_eq_one (h_loc_6260 f b)) (fun j => h_loc_10036 f b j)
    have hd : witt_ghost_component p n S h_loc_9331 * witt_ghost_component p n S (eval_nested_mv_polynomial cc t 𝒜.D) = 1 := by
      rw [← map_mul, h_mem_583, map_one]
    have constraint_indicator_product : ∀ i f b, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (pull p _ n (optional_variable_index_1 b f) (R' i f)) *
        witt_ghost_component p n S (eval_polynomial_mv_polynomial cc t Θ (𝒜.β f)) = witt_ghost_component p n S (x (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f b))) ^ (n * k) *
          witt_ghost_component p n S (eval_nested_mv_polynomial cc t 𝒜.D) * q i := fun i f b => by
      rw [h_loc_16840, hQ i f, map_mul]
      linear_combination -(witt_ghost_component p n S (x (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f b))) ^ (n * k) *
        witt_ghost_component p n S (eval_polynomial_mv_polynomial cc t Θ (𝒜.β f)) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun j => h_loc_9331 * eval_polynomial_mv_polynomial cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, witt_ghost_component p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (pull p _ n (optional_variable_index_1 b f) (R' i f))) *
          ∏ f, witt_ghost_component p n S (eval_polynomial_mv_polynomial cc t Θ (𝒜.β f)) =
        witt_ghost_component p n S (triple_coordinate_term (n * k) (x ∘ Sum.inl) (eval_nested_mv_polynomial cc t 𝒜.D) (fun f => eval_polynomial_mv_polynomial cc t Θ (𝒜.β f)) j b) *
          q i := fun i j b => by
      simp only [triple_coordinate_term, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (witt_ghost_component p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, witt_ghost_component p n S (eval_polynomial_mv_polynomial cc t Θ (𝒜.β f'))) * constraint_indicator_product i f b
    have height_bound_prod : ∏ f, witt_ghost_component p n S (eval_polynomial_mv_polynomial cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (witt_ghost_component p n S)).ne_zero
    have h_loc_3845 := congrArg (witt_ghost_component p n S) number_field_polynomial_4
    have h_loc_7666 := congrArg (witt_ghost_component p n S) local_valuation_transfer_of_variable_family
    simp only [map_mul, map_add, map_pow, map_prod] at h_loc_3845 h_loc_7666
    have h_loc_12600 : ∀ i (j : Fin 4) b, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (extend_coordinate_data p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, witt_ghost_component p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (pull p _ n (optional_variable_index_1 b f) (R' i f)) := fun i j b => by
      simp only [extend_coordinate_data, map_sum, map_mul, eval_witt_coordinate hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, extend_coordinate_data_1, combine_coordinate_data, map_mul, map_add, map_mul, h_loc_12600, h_loc_12600, eval_witt_coordinate hn,
        eval_witt_coordinate hn, eval_witt_coordinate hn]
      refine (mul_left_inj' height_bound_prod).1 ?_
      rw [zero_mul]
      linear_combination witt_ghost_component p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        witt_ghost_component p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        witt_ghost_component p n S (x (.inl (.inr (.inr 0)))) * witt_ghost_component p n S (x (.inr none)) * hL i 2 true +
        q i * h_loc_3845
    ·
      have h_loc_17985 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (sum_coordinate_data p _ n (β := pol_104 ζ φ) (specialize c' den)) =
          witt_ghost_component p n S (eval_nested_mv_polynomial cS (x ∘ Sum.inl) den) := by
        rw [sum_coordinate_data, map_pow, witt_evaluation_constant_coefficient hn Sum.inl, witt_eval_specialize]
        rfl
      have h_loc_13085 := eval_witt_eq_aeval_frobenius (K := PrimeLocalAnalysis.padic_matrix_set_transform p) hn (fun l => t (.inl l)) h
      have h_loc_6965 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ => n) x
          (disjoint_average_norm_dist_bounds p _ _ (rename (fun s => Sum.inl (IndependentTriple.exists_torsion_scalar_translate s)) (exists_homogeneous_extension e h))) =
          witt_ghost_component p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) *
            q i := by
        rw [eval_witt_eq_aeval_frobenius hn, aeval_rename, aeval_weighted_homogenization_1 he _ (fun l => witt_ghost_component p n S (t (.inl l))) (fun l => by
          change witt_ghost_component p n S (x (.inl (.inl (some (.inl l))))) =
            witt_ghost_component p n S (x (.inl (.inl none))) * witt_ghost_component p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← h_loc_13085, h_le_3097]
        rfl
      have hAv : ∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (pull p _ n Sum.inl (lift_analytic_coordinates p _ n c' cof (A' i))) =
          witt_ghost_component p n S (eval_nested_mv_polynomial cS (x ∘ Sum.inl) cof) * (witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(positive_matrix_family_data _ Sum.inl_injective).2.2.1, lift_analytic_coordinates, map_mul, map_pow,
          witt_evaluation_constant_coefficient hn (fun a => a), (positive_matrix_family_data _ torsion_translate_injective).2.2.1, witt_eval_specialize,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ IndependentTriple.exists_torsion_scalar_translate) (fun l => t (.inl l)) (witt_coeff_zero_ne_zero_of_mul_eq_one hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, h_loc_17985, h_loc_6965, map_sum]
      simp only [map_mul, hAv, extend_coordinate_data_1, eval_witt_coordinate hn, h_loc_12600]
      refine (mul_left_inj' height_bound_prod).1 ?_
      rw [zero_mul]
      have hs : (∑ i, witt_ghost_component p n S (eval_nested_mv_polynomial cS (x ∘ Sum.inl) cof) * (witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i)) * (witt_ghost_component p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, witt_ghost_component p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (pull p _ n (optional_variable_index_1 true f) (R' i f)))) *
            ∏ f, witt_ghost_component p n S (eval_polynomial_mv_polynomial cc t Θ (𝒜.β f)) =
          witt_ghost_component p n S (eval_nested_mv_polynomial cS (x ∘ Sum.inl) cof) * witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) *
            witt_ghost_component p n S (x (.inl (.inr (.inr 1)))) * witt_ghost_component p n S (triple_coordinate_term (n * k) (x ∘ Sum.inl)
              (eval_nested_mv_polynomial cc t 𝒜.D) (fun f => eval_polynomial_mv_polynomial cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) * q i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (witt_ghost_component p n S (eval_nested_mv_polynomial cS (x ∘ Sum.inl) cof) * witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) * witt_ghost_component p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) *
        q i) * h_loc_7666 - hs
  refine ⟨m, fun i => extend_coordinate_data_1 p _ n (R' i), fun i => combine_coordinate_data p _ n (R' i),
    fun i => lift_analytic_coordinates p _ n c' cof (A' i), exists_homogeneous_extension e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogeneous_extension_ne_zero_1 he h0, homogenize_is_homogeneous he,
    witt_evaluation_lift_existence fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_weight_bound hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weight_filtration_add_2 (mem_binary_padic_weight_filtration_of_le (coordinate_weight_bound hn τ _) (hτ f).2.1) (h_loc_3702 i f))) (le_of_eq ?_)
    ring
  · exact mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 i 2 true)) (by linarith)
  · exact add_mem (mem_binary_padic_weight_filtration_of_le (h_loc_17797 i 3 false) (by linarith))
      (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 i 2 true)) (by linarith))
  · refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coeff_pow_mem_weight_filtration hn _)
      ((positive_matrix_family_data _ torsion_translate_injective).1 1 _ _ (by rw [Pi.one_comp]; exact Alg_101.mem_weight_filtration_of_mem_unit_submodule (hA' i).1))) ?_
    have := h_loc_15881 (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ h_arg_6635 := by exact_mod_cast this
    linarith
  · exact witt_evaluation_lift_existence fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Input

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem ht_nonneg_4 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_pow_le (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [height_singleton_le]
  | succ m ih =>
    rw [pow_succ]
    have := height_mul_le_2 (x ^ m) x
    push_cast
    linarith

private theorem hei_108 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := ht_add_le (y a) (∑ i ∈ s, y i)
    linarith

private theorem height_eval_nested_le (hQ : quot_of_size_height_bound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded_1 g P) (c : γ → F) (x : ι → F) :
    ht (eval_nested_mv_polynomial c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : Bounded_1 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (eval_nested_mv_polynomial c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem height_eval_nested_polynomial_le (hQ : quot_of_size_height_bound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : height_polynomial_bound g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (eval_polynomial_mv_polynomial c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold eval_polynomial_mv_polynomial
  rw [Polynomial.eval₂_eq_sum_range]
  refine (hei_108 _ _).trans ?_
  have theta_pos_1 := ht_nonneg_4 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => ht_nonneg_4 _) (Finset.sum_nonneg fun l _ => ht_nonneg_4 _)
  have exh_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (eval_nested_mv_polynomial c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := height_mul_le_2 (eval_nested_mv_polynomial c x (P.coeff i)) (ϑ ^ i)
        have h2 := height_eval_nested_le hQ (hP.2 i) c x
        have h3 := height_pow_le ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' theta_pos_1
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end number_field_zeta_condition

def height_growth_bound_1 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem bounded_polynomial_height_estimate {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ} (hQ : quot_of_size_height_bound G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : Bounded_1 g D) (hP : height_polynomial_bound g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (blo_104 : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (theta_pos_1 : ht ϑ ≤ g * J) :
    ht (eval_polynomial_mv_polynomial c x ϑ P / eval_nested_mv_polynomial c x D) ≤ height_growth_bound_1 G g * J := by
  have h_loc_16021 : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' h_loc_16021
  have h_le_2334 : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have hne_106 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_mem_251 := mul_le_mul_of_nonneg_left hA hne_106
  have hD' := height_eval_nested_le hQ hD c x
  have hR := height_eval_nested_polynomial_le hQ hP c x ϑ
  have exh_100 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_loc_2994 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left theta_pos_1 hg0
  have combine_arithmetic_bounds : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' : ht (eval_polynomial_mv_polynomial c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left combine_arithmetic_bounds (by positivity))
  calc ht (eval_polynomial_mv_polynomial c x ϑ P / eval_nested_mv_polynomial c x D) ≤ ht (eval_polynomial_mv_polynomial c x ϑ P) + ht (eval_nested_mv_polynomial c x D) :=
        height_div_le_2 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans h_mem_251)
    _ = height_growth_bound_1 G g * J := by unfold height_growth_bound_1; push_cast; ring

end w_arith.IndependentTriple.four_term_bounds
