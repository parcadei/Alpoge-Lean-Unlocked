import P.IntegralMatrixWitness_M04338
import P.ExistsHomogeneousExtension_M28046

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ParametricPolynomialData w_arith.V.EffectiveForm_1
open PrimeLocalAnalysis (padic_matrix_set_transform)

variable {p : ℕ} [Fact p.Prime]

private lemma specialize_monomial_mul {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    height_bound_with_error.is_adapted_family.specialize c (X i ^ e * f) = Sum.elim
        (fun j => C (c j)) X i ^ e * height_bound_with_error.is_adapted_family.specialize c f := by
  simp [height_bound_with_error.is_adapted_family.specialize]

private lemma specialize_monomial_degree_le {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (height_bound_with_error.is_adapted_family.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', height_bound_with_error.is_adapted_family.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_monomial_mul, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma total_degree_specialize_le_1 {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (height_bound_with_error.is_adapted_family.specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, height_bound_with_error.is_adapted_family.specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (specialize_monomial_degree_le c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma product_add_le_generator_step {a : ℕ} {G G' : ℕ → ℕ} (hG : SiegelGeneratorStep a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have h_le_3110 : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = power_growth_bound a b := rfl
    _ ≤ G b := hG.1.2 b
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := h_le_3110 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := h_le_3110 g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem polynomial_jet_specialization_bound {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕
        height_bound_with_error.is_adapted_family.polynomial_index_family (σ ⊕ ν) φ) ℤ}
    {num : height_bound_with_error.is_adapted_family.polynomial_index_type_of_two_types ζ φ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family (σ ⊕ ν)
        φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : height_bound_with_error.is_adapted_family.CompatiblePolynomialPresentation 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (padic_matrix_set_transform p)}
    {c : γ → WittVector p (padic_matrix_set_transform p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → Pol_101 (padic_matrix_set_transform p) fun _ : σ => n} {R : Fin m → φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n}
    {h : MvPolynomial σ (padic_matrix_set_transform p)} (he : h.totalDegree ≤ e)
    (com_102 : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → WittCoordinateLift p ζ S),
      let c' := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)
      (eval_sum_vars c' x 𝒜.D).coeff 0 ≠ 0 → eval_parameter_polynomial c' x Θ 𝒜.W = 0 →
      (∀ f i, eval_sum_vars c' x 𝒜.D * Z f i = eval_parameter_polynomial c' x Θ (𝒜.z f i)) →
      (∀ f, eval_sum_vars c' x 𝒜.D * β f = eval_parameter_polynomial c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = padic_coordinate_eval (β f) (R i f) (Z f)) ∧
        ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (disjoint_average_norm_dist_bounds p (fun _ : σ => n) _ h) =
          ∑ i, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (A i) * q i)
    (positive_matrix_family_data : IntegralPolynomialModel.witt_submodule_map_le_of_injective p (padic_matrix_set_transform p) n)
    {R' : Fin m → φ → IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n (Option ζ)} {A' : Fin m →
        IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (Option ζ) S) (y : WittCoordinateLift p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (padic_matrix_set_transform p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (padic_matrix_set_transform p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (Option σ) S) (y : WittCoordinateLift p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (padic_matrix_set_transform p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (padic_matrix_set_transform p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S]
    (x : WittCoordinateLift p (height_bound_with_error.is_adapted_family.polynomial_index_family (σ ⊕ ν) φ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_type_of_two_types ζ φ) S)
    (h0 : (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p _ (x ∘ Sum.inl) (height_bound_with_error.is_adapted_family.specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, IntegralPolynomialModel.witt_vector_mv_polynomial_eval p _ (x ∘ Sum.inl) (height_bound_with_error.is_adapted_family.specialize c' den) * x (.inr
        l) =
      IntegralPolynomialModel.witt_vector_mv_polynomial_eval p _ (x ∘ Sum.inl) (height_bound_with_error.is_adapted_family.specialize c' (num l))) :
    (∀ i, ev (padic_matrix_set_transform p) _ x (height_bound_with_error.is_adapted_family.extend_coordinate_data_1 p _ n (R' i) -
      height_bound_with_error.is_adapted_family.integral_model_variable p _ n (.inl (.inr (.inr 0))) * height_bound_with_error.is_adapted_family.combine_coordinate_data p _ n (R'
          i)) = 0) ∧
    ev (padic_matrix_set_transform p) _ x (IntegralPolynomialModel.sum_variable_polynomial p _ n (β := height_bound_with_error.is_adapted_family.polynomial_index_type_of_two_types ζ φ)
        (height_bound_with_error.is_adapted_family.specialize c' den) *
        disjoint_average_norm_dist_bounds p _ _ (rename
                (fun s => Sum.inl (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_torsion_scalar_translate s))
                    (height_bound_with_error.is_adapted_family.exists_homogeneous_extension e h)) -
      ∑ i, IntegralPolynomialModel.torus_approximation_of_linear_maps p _ n Sum.inl (height_bound_with_error.is_adapted_family.lift_analytic_coordinates p _ n c' cof (A' i)) *
          height_bound_with_error.is_adapted_family.extend_coordinate_data_1 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) S).injective p
  simp only [height_bound_with_error.is_adapted_family.witt_eval_specialize] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c' g)
    with h_mem_621
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g) with hcc
  have hden : IsUnit (eval_sum_vars cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨h_arg_681, h_loc_3586⟩ := hN.exists_left_inv
  have h_loc_23925 : h_arg_681 * x (.inl (.inl none)) = 1 := h_loc_3586
  set t : σ ⊕ ν → WittVector p S := fun l => h_arg_681 * x (.inl (.inl (some l))) with h_arg_6956
  have h_loc_15872 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_loc_23925
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -eval_sum_vars cc t (𝒜.W.coeff 0) with h_arg_6060
  have hΘ : eval_parameter_polynomial cc t Θ 𝒜.W = 0 := by
    rw [eval_parameter_polynomial, 𝒜.monic.eq_X_add_C hW]
    simp [h_arg_6060]
  obtain ⟨hunit, local_valuation_transfer_of_variable_family, h_loc_8005⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_loc_15872 ht hΘ
  obtain ⟨-, -, hD, hB, h_loc_6260, -, -⟩ := hunit.1 hden
  obtain ⟨hz, number_field_polynomial_4⟩ := (h_loc_8005 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz number_field_polynomial_4 local_valuation_transfer_of_variable_family h_loc_6260
  obtain ⟨h_loc_9331, h_mem_583⟩ := hD.exists_left_inv
  obtain ⟨q, hq, h_arg_9774⟩ := com_102 S t Θ (fun f => h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.β f))
    (fun f j => h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.z f j))
        (height_bound_with_error.is_adapted_family.witt_coeff_zero_ne_zero_of_mul_eq_one hD) hΘ
    (fun f j => height_bound_with_error.is_adapted_family.cancel_inverse_factors h_mem_583 _)
        (fun f => height_bound_with_error.is_adapted_family.cancel_inverse_factors h_mem_583 _)
  have hQ : ∀ i f, q i = height_bound_with_error.is_adapted_family.witt_ghost_component p n S (h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.β f)) *
      ev (padic_matrix_set_transform p) _ (fun j => h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, padic_coordinate_eval, height_bound_with_error.is_adapted_family.witt_coordinate_eq_frobenius_pow]
  have h_loc_10036 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f b)) * (h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.z f
          j)) := fun f b j => by
    linear_combination h_loc_9331 * hz f b j - x (.inr (some (f, b, j))) * h_mem_583
  have h_loc_16840 : ∀ i f b, ev (padic_matrix_set_transform p) _ x (IntegralPolynomialModel.torus_approximation_of_linear_maps p _ n (height_bound_with_error.is_adapted_family.optional_variable_index_1 b f) (R' i
      f)) =
      height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f b))) ^ (n * k) *
        ev (padic_matrix_set_transform p) _ (fun j => h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(positive_matrix_family_data _ (height_bound_with_error.is_adapted_family.variable_inclusion_injective b f)).2.2.1 S x]
    exact hR' i f S (x ∘ height_bound_with_error.is_adapted_family.optional_variable_index_1 b f) _ (height_bound_with_error.is_adapted_family.witt_coeff_zero_ne_zero_of_mul_eq_one (h_loc_6260 f
        b)) (fun j => h_loc_10036 f b j)
  have hd : height_bound_with_error.is_adapted_family.witt_ghost_component p n S h_loc_9331 * height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_sum_vars cc t 𝒜.D)
      = 1 := by
    rw [← map_mul, h_mem_583, map_one]
  have constraint_indicator_product : ∀ i f b, ev (padic_matrix_set_transform p) _ x (IntegralPolynomialModel.torus_approximation_of_linear_maps p _ n (height_bound_with_error.is_adapted_family.optional_variable_index_1 b f) (R' i
      f)) *
      height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) =
        height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f b))) ^ (n * k) *
          height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_sum_vars cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [h_loc_16840, hQ i f, map_mul]
    linear_combination -(height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f
        b))) ^ (n * k) *
      height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) *
      ev (padic_matrix_set_transform p) _ (fun j => h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (padic_matrix_set_transform p) _ x (IntegralPolynomialModel.torus_approximation_of_linear_maps p _ n (height_bound_with_error.is_adapted_family.optional_variable_index_1 b f) (R' i f))) *
        ∏ f, height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) =
      height_bound_with_error.is_adapted_family.witt_ghost_component p n S (height_bound_with_error.is_adapted_family.triple_coordinate_term (n * k) (x ∘ Sum.inl) (eval_sum_vars
          cc t 𝒜.D)
          (fun f => eval_parameter_polynomial cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [height_bound_with_error.is_adapted_family.triple_coordinate_term, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f')))
          * constraint_indicator_product i f b
  have height_bound_prod : ∏ f, height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (height_bound_with_error.is_adapted_family.witt_ghost_component p n S)).ne_zero
  have h_loc_3845 := congrArg (height_bound_with_error.is_adapted_family.witt_ghost_component p n S) number_field_polynomial_4
  have h_loc_7666 := congrArg (height_bound_with_error.is_adapted_family.witt_ghost_component p n S) local_valuation_transfer_of_variable_family
  simp only [map_mul, map_add, map_pow, map_prod] at h_loc_3845 h_loc_7666
  have h_loc_12600 : ∀ i (j : Fin 4) b, ev (padic_matrix_set_transform p) _ x (height_bound_with_error.is_adapted_family.extend_coordinate_data p _ n (ι := σ ⊕ ν) j b (R'
      i)) =
      ∑ f, height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (padic_matrix_set_transform p) _ x (IntegralPolynomialModel.torus_approximation_of_linear_maps p _ n (height_bound_with_error.is_adapted_family.optional_variable_index_1 b f) (R' i f)) :=
            fun i j b => by
    simp only [height_bound_with_error.is_adapted_family.extend_coordinate_data, map_sum, map_mul, height_bound_with_error.is_adapted_family.eval_witt_coordinate hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, height_bound_with_error.is_adapted_family.extend_coordinate_data_1, height_bound_with_error.is_adapted_family.combine_coordinate_data, map_mul, map_add,
      map_mul, h_loc_12600, h_loc_12600,
      height_bound_with_error.is_adapted_family.eval_witt_coordinate hn, height_bound_with_error.is_adapted_family.eval_witt_coordinate hn, height_bound_with_error.is_adapted_family.eval_witt_coordinate hn]
    refine (mul_left_inj' height_bound_prod).1 ?_
    rw [zero_mul]
    linear_combination height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inr 0)))) * height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inr
          none)) * hL i 2 true +
      q i * h_loc_3845
  ·
    have h_loc_17985 : ev (padic_matrix_set_transform p) _ x (IntegralPolynomialModel.sum_variable_polynomial p _ n (β := height_bound_with_error.is_adapted_family.polynomial_index_type_of_two_types ζ
        φ) (height_bound_with_error.is_adapted_family.specialize c' den)) =
        height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) den) := by
      rw [IntegralPolynomialModel.sum_variable_polynomial, map_pow, height_bound_with_error.is_adapted_family.witt_evaluation_constant_coefficient hn Sum.inl,
          height_bound_with_error.is_adapted_family.witt_eval_specialize]
      rfl
    have h_loc_13085 := height_bound_with_error.is_adapted_family.eval_witt_eq_aeval_frobenius (K := padic_matrix_set_transform p) hn (fun l => t (.inl l)) h
    have h_loc_6965 : ev (padic_matrix_set_transform p)
        (fun _ : height_bound_with_error.is_adapted_family.polynomial_index_family (σ ⊕ ν) φ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_type_of_two_types ζ φ => n) x
        (disjoint_average_norm_dist_bounds p _ _ (rename
            (fun s => Sum.inl (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_torsion_scalar_translate s))
                (height_bound_with_error.is_adapted_family.exists_homogeneous_extension e h))) =
        height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (padic_matrix_set_transform p) _
            (fun l => t (.inl l)) (A i) *
          q i := by
      rw [height_bound_with_error.is_adapted_family.eval_witt_eq_aeval_frobenius hn, aeval_rename,
        height_bound_with_error.is_adapted_family.aeval_weighted_homogenization_1 he _
            (fun l => height_bound_with_error.is_adapted_family.witt_ghost_component p n S (t (.inl l))) (fun l => by
        change height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inl (some (.inl l))))) =
          height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inl none))) * height_bound_with_error.is_adapted_family.witt_ghost_component p n S (t (.inl
              l))
        rw [ht', map_mul])]
      rw [← h_loc_13085, h_arg_9774]
      rfl
    have hAv : ∀ i, ev (padic_matrix_set_transform p) _ x (IntegralPolynomialModel.torus_approximation_of_linear_maps p _ n Sum.inl (height_bound_with_error.is_adapted_family.lift_analytic_coordinates
        p _ n c' cof (A' i))) =
        height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) cof) *
          (height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(positive_matrix_family_data _ Sum.inl_injective).2.2.1, height_bound_with_error.is_adapted_family.lift_analytic_coordinates, map_mul, map_pow,
        height_bound_with_error.is_adapted_family.witt_evaluation_constant_coefficient hn
            (fun a => a), (positive_matrix_family_data _ height_bound_with_error.is_adapted_family.torsion_translate_injective).2.2.1,
        height_bound_with_error.is_adapted_family.witt_eval_specialize,
        hA' i S ((x ∘ Sum.inl) ∘ height_bound_with_error.is_adapted_family.polynomial_index_family.exists_torsion_scalar_translate)
            (fun l => t (.inl l)) (height_bound_with_error.is_adapted_family.witt_coeff_zero_ne_zero_of_mul_eq_one hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, h_loc_17985, h_loc_6965, map_sum]
    simp only [map_mul, hAv, height_bound_with_error.is_adapted_family.extend_coordinate_data_1, height_bound_with_error.is_adapted_family.eval_witt_coordinate hn, h_loc_12600]
    refine (mul_left_inj' height_bound_prod).1 ?_
    rw [zero_mul]
    have hs : (∑ i, height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) cof) *
          (height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (padic_matrix_set_transform p) _
              (fun l => t (.inl l)) (A i)) *
                  (height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (padic_matrix_set_transform p) _ x (IntegralPolynomialModel.torus_approximation_of_linear_maps p _ n (height_bound_with_error.is_adapted_family.optional_variable_index_1 true f) (R' i f))))
                *
          ∏ f, height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) =
        height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) cof) * height_bound_with_error.is_adapted_family.witt_ghost_component p
            n S (x (.inl (.inl none))) ^ (n * k) *
          height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inr 1)))) * height_bound_with_error.is_adapted_family.witt_ghost_component p n S
              (height_bound_with_error.is_adapted_family.triple_coordinate_term (n * k) (x ∘ Sum.inl)
            (eval_sum_vars cc t 𝒜.D) (fun f => eval_parameter_polynomial cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (height_bound_with_error.is_adapted_family.witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) cof) *
        height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) * ev (padic_matrix_set_transform p) _
            (fun l => t (.inl l)) (A i) *
        height_bound_with_error.is_adapted_family.witt_ghost_component p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) * q i) * h_loc_7666 - hs

theorem IntegralMatrixEstimates.integral_prime_matrix_witness : IntegralMatrixWitness integral_matrix_number_field_condition := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ h_loc_11972 _
    p _ c' c hc h_arg_10997 τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, h_le_1577, com_102⟩ := h_arg_10997
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (product_add_le_generator_step hG (by omega) (by omega)).trans hk''
  have positive_matrix_family_data : IntegralPolynomialModel.witt_submodule_map_le_of_injective p (padic_matrix_set_transform p) n := PolynomialDegreeBounds_1.cartier_image_condition_1 p (padic_matrix_set_transform p) n
  have h_loc_20170 : IntegralPolynomialModel.pow_mul_specialization_lift p (padic_matrix_set_transform p) n := PolynomialDegreeBounds_1.clear p (padic_matrix_set_transform p) n
  choose R' hR' using fun i f => h_loc_20170 (ζ := ζ) k (R i f) hn ((h_le_1577 i).2 f)
  choose A' hA' using fun i => h_loc_20170 (ζ := σ) k (A i) hn (h_le_1577 i).1
  have key := polynomial_jet_specialization_bound hn hW hP hc he com_102 positive_matrix_family_data
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have lie_103 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_1137 : ∀ i f b, IntegralPolynomialModel.torus_approximation_of_linear_maps p _ n (height_bound_with_error.is_adapted_family.optional_variable_index_1 (ι := σ ⊕ ν) b f) (R'
      i f) ∈
      weight_filtration_1 p (fun _ => n) (padic_matrix_set_transform p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (positive_matrix_family_data _ (height_bound_with_error.is_adapted_family.variable_inclusion_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact Alg_101.mem_weight_filtration_of_mem_unit_submodule (hR' i f).1)
  have h_loc_17797 : ∀ i j b, height_bound_with_error.is_adapted_family.extend_coordinate_data p (padic_matrix_set_transform p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weight_filtration_1 p (fun _ => n) (padic_matrix_set_transform p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weight_filtration_add_2 (height_bound_with_error.is_adapted_family.coordinate_mem_weight_filtration_1 hn _) (h_loc_1137 i f b)
  have h_loc_3702 : ∀ i f, IntegralPolynomialModel.torus_approximation_of_linear_maps p _ n (height_bound_with_error.is_adapted_family.optional_variable_index_1 (ι := σ ⊕ ν) true f) (R'
      i f) ∈
      weight_filtration_1 p (fun _ => n) (padic_matrix_set_transform p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (positive_matrix_family_data _ (height_bound_with_error.is_adapted_family.variable_inclusion_injective true f)).1 τ _ _
        (height_bound_with_error.is_adapted_family.mem_weight_filtration_of_le_3 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m,
      fun i => height_bound_with_error.is_adapted_family.extend_coordinate_data_1 p _ n (R' i), fun i =>
          height_bound_with_error.is_adapted_family.combine_coordinate_data p _ n (R' i),
    fun i => height_bound_with_error.is_adapted_family.lift_analytic_coordinates p _ n c' cof (A' i), height_bound_with_error.is_adapted_family.exists_homogeneous_extension e h,
        fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    height_bound_with_error.is_adapted_family.homogeneous_extension_ne_zero_1 he h0, height_bound_with_error.is_adapted_family.homogenize_is_homogeneous he,
    height_bound_with_error.is_adapted_family.witt_evaluation_lift_existence fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (height_bound_with_error.is_adapted_family.coordinate_weight_bound hn τ _)
        (Submodule.sum_mem _ fun f _ =>
      mul_mem_weight_filtration_add_2 (height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (height_bound_with_error.is_adapted_family.coordinate_weight_bound hn τ _) (hτ f).2.1)
          (h_loc_3702 i f))) (le_of_eq ?_)
    ring
  · exact height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (height_bound_with_error.is_adapted_family.coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 i 2
      true)) (by linarith)
  · exact add_mem (height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (h_loc_17797 i 3 false) (by linarith))
      (height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (height_bound_with_error.is_adapted_family.coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 i 2
          true)) (by linarith))
  · refine height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (height_bound_with_error.is_adapted_family.coeff_pow_mem_weight_filtration hn _)
      ((positive_matrix_family_data _ height_bound_with_error.is_adapted_family.torsion_translate_injective).1 1 _ _ (by
        rw [Pi.one_comp]; exact Alg_101.mem_weight_filtration_of_mem_unit_submodule (hA' i).1))) ?_
    have : ((height_bound_with_error.is_adapted_family.specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (total_degree_specialize_le_1 c' cof).trans h_loc_11972.1
    linarith
  · exact height_bound_with_error.is_adapted_family.witt_evaluation_lift_existence fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
