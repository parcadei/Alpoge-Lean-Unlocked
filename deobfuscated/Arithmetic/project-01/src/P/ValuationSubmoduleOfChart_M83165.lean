import P.RadicalModuleHypotheses_M20782
import P.ExistsOptimalCoeffMinor_M49350

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1

theorem valuation_submodule_of_chart : RadicalModuleHypotheses → chart_polynomial_condition_1 → mem_span_iff_map_mem_and_homogeneous := by
  intro k matrix_family_bilinear_form s N n d a b L _ _ O F h_loc_17783 hprim f
  classical
  obtain ⟨G, hFG, hG⟩ := matrix_family_bilinear_form s N n d a b L _ h_loc_17783
  obtain ⟨⟨e, -, he⟩, h_loc_13034⟩ := k.exists_ratio_generators s N d
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have hmul : matrix_polynomial_degree_bound d F := by
    have h := h_loc_17783.multiadditive_extension
    unfold matrix_polynomial_degree_bound at h ⊢
    rwa [support_map_of_injective _ hinj] at h
  have is_unit_of_matrix_base_change : ∀ β, map O.subtype (exists_ratio_generators d F β) = exists_ratio_generators d (map O.subtype F) β := fun β => by
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [coeff_map, he, he, coeff_map]
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      refine ⟨?_, (h_loc_13034 O F hmul).1 β⟩
      rw [is_unit_of_matrix_base_change]
      exact (k.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩)
    | zero => exact ⟨by rw [map_zero]; exact Ideal.zero_mem _, isHomogeneous_zero _ _ _⟩
    | add x y _ _ hx hy => exact ⟨by rw [map_add]; exact Ideal.add_mem _ hx.1 hy.1, hx.2.add hy.2⟩
    | smul c x _ hx =>
      rw [smul_eq_C_mul]
      exact ⟨by rw [map_mul]; exact Ideal.mul_mem_left _ _ hx.1, hx.2.C_mul c⟩
  · rintro ⟨hf, hfd⟩
    have h_loc_19712 : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
    obtain ⟨-, -, -, -, h5, abv_100, -⟩ := k.analytic_germ_comparison_1 s N d L G h_loc_19712
    have eva_108 : analytic_germ_comparison_1 G ≠ 0 := hFG ▸ h_loc_17783.ne
    have hli : ∀ u : Fin (s + 1) → L, ∑ j, u j • G j = 0 → u = 0 := fun u hu => by
      funext j
      have h1 := abv_100 (Matrix.updateRow 1 j u)
      have h2 := abv_100 (Matrix.updateRow 1 j 0)
      have h3 : (fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j u j' i • G i) =
          fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j 0 j' i • G i := by
        funext j'
        by_cases hj : j' = j
        · subst hj
          simp [hu]
        · simp only [Matrix.updateRow_ne hj]
      rw [h3, h2, ArithmeticPolynomials_9.det_update_row_one, ArithmeticPolynomials_9.det_update_row_one] at h1
      exact (C_injective _ _ (mul_right_cancel₀ eva_108 h1)).symm
    have hfin : (Set.range fun α : Fin (s + 1) → Fin N →₀ ℕ =>
        (Matrix.of fun j l => (G j).coeff (α l)).det).Finite := by
      refine (ArithmeticPolynomials_9.finite_range_coeff_1 (analytic_germ_comparison_1 G)).subset ?_
      rintro _ ⟨α, rfl⟩
      exact h5 α
    obtain ⟨α, G₀, combine_arithmetic_bounds, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := ArithmeticPolynomials_9.exists_optimal_coeff_minor O G hli hfin
    have hd' : ∀ l, (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G₀ l).IsHomogeneous d := fun l => ((hG _).1 (combine_arithmetic_bounds l)).2
    have hd₀ : ∀ l, (G₀ l).IsHomogeneous d := fun l => IsHomogeneous.of_map hinj (hd' l)
    obtain ⟨-, -, -, level_subgroup_of_matrix_and_polynomial, -, -, continuous_polynomial_of_lie_reduction, -⟩ := k.analytic_germ_comparison_1 s N d O G₀ hd₀
    obtain ⟨-, -, -, -, -, determinant_bounds_of_local_subgroups, -⟩ := k.analytic_germ_comparison_1 s N d L _ hd'
    obtain ⟨γ₀, h_loc_18427⟩ := h5 α
    obtain ⟨u, hF⟩ : ∃ u : O, F = C u * analytic_germ_comparison_1 G₀ := by
      refine ⟨F.coeff γ₀, map_injective _ hinj ?_⟩
      rw [map_mul, map_C, continuous_polynomial_of_lie_reduction, ← coeff_map O.subtype F γ₀, hFG, h_loc_18427, ← determinant_bounds_of_local_subgroups]
      congr 1
      funext j
      exact parabolic_lie_automorphism_exp_of_nilpotent_ad _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨γ, hγ⟩ := hprim.2
    rw [coeff_map] at hγ
    obtain ⟨v, wed_100⟩ := ((O.valuation_eq_one_iff (F.coeff γ)).2 hγ).exists_left_inv
    have aev_102 : ∀ x ∈ Submodule.span O (Set.range (exists_ratio_generators d (analytic_germ_comparison_1 G₀))),
        u • x ∈ Submodule.span O (Set.range (exists_ratio_generators d F)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨β, rfl⟩ := hx
        refine Submodule.subset_span ⟨β, MvPolynomial.ext _ _ fun δ => ?_⟩
        rw [coeff_smul, he, he, smul_eq_mul, ← coeff_C_mul, ← hF]
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        rw [smul_add]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_comm]
        exact Submodule.smul_mem _ _ hx
    have hG₀ : ∀ l, G₀ l ∈ Submodule.span O (Set.range (exists_ratio_generators d F)) := fun l => by
      have h := aev_102 _ (level_subgroup_of_matrix_and_polynomial γ l)
      rw [smul_smul, ← coeff_C_mul, ← hF] at h
      have h' := Submodule.smul_mem _ v h
      rwa [smul_smul, wed_100, one_smul] at h'
    have hf₀ : f = ∑ l, f.coeff (α l) • G₀ l := by
      refine map_injective _ hinj (Eq.trans (parabolic_lie_automorphism_exp_of_nilpotent_ad _ ((hG _).2 ⟨hf, hfd.map _⟩)) ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, coeff_map]
    rw [hf₀]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hG₀ l)

end ProjectiveVarieties_1
