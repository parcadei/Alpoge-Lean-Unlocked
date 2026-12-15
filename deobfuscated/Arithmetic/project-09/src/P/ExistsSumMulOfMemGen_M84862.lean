module
public import P.DirectionalDerivativeNonnegCriterion_M94209

public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial Module AmpleCotangent_1.PolynomialHeights

namespace homogeneous_substitution_det

variable {K : Type} [Field K] {q N : ℕ}

theorem homogeneous_exponent_injective : Function.Injective (polynomial_bound_data_1.homogeneous_exponent : polynomial_bound_data_1 q N → Fin q →₀ ℕ) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun d : Fin q →₀ ℕ => d i) h
  simpa [polynomial_bound_data_1.homogeneous_exponent] using this

theorem homogeneous_exponent_degree (μ : polynomial_bound_data_1 q N) : μ.homogeneous_exponent.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [polynomial_bound_data_1.homogeneous_exponent] using μ.2

theorem exists_homogeneous_exponent {d : Fin q →₀ ℕ} (hd : d.degree = N) : ∃ μ : polynomial_bound_data_1 q N, μ.homogeneous_exponent = d := by
  rw [Finsupp.degree_eq_sum] at hd
  have hle : ∀ i, d i < N + 1 := fun i =>
    Nat.lt_succ_of_le (hd ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))
  refine ⟨⟨fun i => ⟨d i, hle i⟩, hd⟩, ?_⟩
  ext i
  simp [polynomial_bound_data_1.homogeneous_exponent]

def exists_sum_mul_of_mem_gen : homogeneousSubmodule (Fin q) K N →ₗ[K] polynomial_bound_data_1 q N → K where
  toFun p μ := (p : MvPolynomial (Fin q) K).coeff μ.homogeneous_exponent
  map_add' p p' := by ext μ; simp
  map_smul' c p := by ext μ; simp

theorem homogeneous_coeff_map_injective : Function.Injective (exists_sum_mul_of_mem_gen : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  ext d
  by_cases hd : d.degree = N
  · obtain ⟨μ, rfl⟩ := exists_homogeneous_exponent hd
    exact congrFun hp μ
  · exact ((mem_homogeneousSubmodule N _).1 p.2).coeff_eq_zero hd

theorem homogeneous_coeff_map_surjective : Function.Surjective (exists_sum_mul_of_mem_gen : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  intro c
  refine ⟨⟨∑ μ, monomial μ.homogeneous_exponent (c μ), ?_⟩, ?_⟩
  · refine Submodule.sum_mem _ fun μ _ => ?_
    rw [mem_homogeneousSubmodule]
    exact isHomogeneous_monomial _ (homogeneous_exponent_degree μ)
  · funext ν
    simp only [exists_sum_mul_of_mem_gen, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      simp [homogeneous_exponent_injective.ne hμ]
    · simp

def homogeneous_monomial_basis : Basis (polynomial_bound_data_1 q N) K (homogeneousSubmodule (Fin q) K N) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective exists_sum_mul_of_mem_gen ⟨homogeneous_coeff_map_injective, homogeneous_coeff_map_surjective⟩)

theorem homogeneous_repr_eq_coeff (p : homogeneousSubmodule (Fin q) K N) (μ : polynomial_bound_data_1 q N) :
    homogeneous_monomial_basis.repr p μ = (p : MvPolynomial (Fin q) K).coeff μ.homogeneous_exponent := by
  simp [homogeneous_monomial_basis, exists_sum_mul_of_mem_gen]

theorem monomial_coeff_matrix_eq_to_matrix (v : polynomial_bound_data_1 q N → homogeneousSubmodule (Fin q) K N) :
    monomial_coeff_matrix (fun k => (v k : MvPolynomial (Fin q) K)) = homogeneous_monomial_basis.toMatrix v := by
  ext μ k
  rw [Basis.toMatrix_apply, homogeneous_repr_eq_coeff]
  rfl

theorem to_matrix_comp_linear_map {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M] (b : Basis ι K M)
    (f : M →ₗ[K] M) (v : ι → M) : b.toMatrix (fun k => f (v k)) = LinearMap.toMatrix b b f * b.toMatrix v := by
  ext i k
  simp only [Basis.toMatrix_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
  calc b.repr (f (v k)) i = b.repr (f (∑ j, b.repr (v k) j • b j)) i := by rw [b.sum_repr]
    _ = ∑ j, b.repr (f (b j)) i * b.repr (v k) j := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]

end homogeneous_substitution_det

open homogeneous_substitution_det in
theorem det_homogeneous_substitution : homogeneous_substitution_det := by
  intro K _ q N
  refine ⟨finrank_eq_card_basis homogeneous_monomial_basis, fun G e he => ?_⟩
  classical
  let v : polynomial_bound_data_1 q N → homogeneousSubmodule (Fin q) K N := fun k =>
    ⟨e k, (mem_homogeneousSubmodule N _).2 (he k)⟩
  have h1 : monomial_coeff_matrix e = homogeneous_monomial_basis.toMatrix v := monomial_coeff_matrix_eq_to_matrix v
  have h2 : (monomial_coeff_matrix fun k => subst G (e k)) = homogeneous_monomial_basis.toMatrix (fun k => homogeneous_matrix_action G N (v k)) :=
    monomial_coeff_matrix_eq_to_matrix (fun k => homogeneous_matrix_action G N (v k))
  rw [h2, to_matrix_comp_linear_map, Matrix.det_mul, LinearMap.det_toMatrix, h1]

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
