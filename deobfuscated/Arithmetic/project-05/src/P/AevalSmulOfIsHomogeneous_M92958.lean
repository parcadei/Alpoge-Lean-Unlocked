module
public import P.RowDependenceOrExistsInvertibleMinor_M20085

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

variable (S) in
def transport_coefficient_system (ω : HomogeneousCoefficientSystem ρ) : HomogeneousCoefficientSystem (eqns (S := S) ρ) where
  M := ω.M + 1
  g := ω.g + Fintype.card (S × Fin 2)
  c := coeff ω
  Λ := induced_index_set ω.Λ
  homogeneous := homogeneous_coeff_fin_succ ω
  unit := interior_coordinate_ne_zero ω
  split_coordinate_poly := interior_chart_equation ω
  glue := tangent_chart_identity ω

theorem aeval_smul_of_is_homogeneous {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem homogeneous_equations_1 (hρ : Homogeneous_1 ρ) : Homogeneous_1 (eqns (S := S) ρ) := by
  rintro (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))⟩
  · obtain ⟨e, he⟩ := hρ i
    exact ⟨e, he.rename_isHomogeneous⟩
  · fin_cases t
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩
    · exact ⟨1, ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)⟩
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩

@[simp] theorem tensor_coordinate_eval {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (c : S → F)
    (p : Fin (r + 1) × column_condition S) : aeval (exists_homogeneous_tensor_poly z c) (Y p : MvPolynomial _ k) = z p.1 * exi_110 c p.2 := by
  simp [Y, exists_homogeneous_tensor_poly]

theorem aeval_tensor_equations_eq_zero {F : Type} [Field F] [Algebra k F] (hρ : Homogeneous_1 ρ) {z : Fin (r + 1) → F}
    (hz : ∀ i, aeval z (ρ i) = 0) {c : S → F} (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) (i : MonicPlaneModel S r ι) :
    aeval (exists_homogeneous_tensor_poly z c) (eqns ρ i) = 0 := by
  rcases i with (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · simp only [eqns, map_sub, map_mul, tensor_coordinate_eval]
    ring
  · obtain ⟨e, he⟩ := hρ i
    simp only [eqns, aeval_rename]
    have hf : exists_homogeneous_tensor_poly z c ∘ (fun m => one_le_valuation_of_integral_ratios S r (m, κ)) = exi_110 c κ • z := by
      funext m
      simp [exists_homogeneous_tensor_poly, mul_comm]
    rw [hf, aeval_smul_of_is_homogeneous he, hz i, mul_zero]
  · have h1 : (1 : F) - c s ≠ 0 := sub_ne_zero.2 (hc1 s).symm
    have h0 := hc0 s
    fin_cases t
    · simp [eqns, rational_shadow_estimate, exi_110]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h0
    · simp [eqns, rational_shadow_estimate, exi_110]
      ring
    · simp [eqns, rational_shadow_estimate, exi_110]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h1

theorem tensor_point_induced_indices {F : Type} [Field F] {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {z : Fin (r + 1) → F}
    (hz : Interior_1 Λ z) (c : S → F) : Interior_1 (induced_index_set Λ) (exists_homogeneous_tensor_poly z c) := by
  obtain ⟨o, hΛ, ho⟩ := hz
  refine ⟨one_le_valuation_of_integral_ratios S r (o, none), ?_, by simpa [exists_homogeneous_tensor_poly, exi_110] using ho⟩
  ext j
  simp [induced_index_set, hΛ]

end Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
