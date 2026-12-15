import Mathlib

noncomputable section
open Filter Topology Matrix Set

namespace ProjectiveVarieties_1.centralizes_rational_vector.sum_finite_place_le_height
variable {n N : ℕ} {pj : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (hp : ∀ x i j, pj x i j = x i * star (x j) / (star x ⬝ᵥ x)) (l : Fin N → ℂ)

def isi_100 (q : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℂ := (star l ⬝ᵥ q *ᵥ l)⁻¹ • q *ᵥ l

theorem nz {z : Fin N → ℂ} (h : z ≠ 0) : star z ⬝ᵥ z ≠ 0 := by
  open scoped ComplexOrder in exact mt dotProduct_star_self_eq_zero.1 h
theorem continuous_on_quadratic_domain : ContinuousOn (isi_100 l) {q | star l ⬝ᵥ q *ᵥ l ≠ 0} :=
  ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).continuousOn.inv₀ fun _ h => h).smul
    (continuous_id.matrix_mulVec continuous_const).continuousOn
theorem hom {G : MvPolynomial (Fin N) ℂ} {d : ℕ} (h : G.IsHomogeneous d) (c : ℂ) {z : Fin N → ℂ} (e : MvPolynomial.eval z G = 0) :
    MvPolynomial.eval (c • z) G = 0 := by
  rw [← mul_zero (c ^ d), ← e, MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : ∑ i ∈ m.support, m i = d := by
    by_contra n
    exact MvPolynomial.mem_support_iff.1 hm (h.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem scalar_eq_zero_of_tangent_relation {p : (Fin n → ℂ) → Fin N → ℂ} {y : Fin n → ℂ} (L : (Fin N → ℂ) →L[ℂ] Fin n → ℂ) (a : AnalyticAt ℂ p y)
    (h : ∀ᶠ z in 𝓝 y, star l ⬝ᵥ p z = 1 ∧ L (p z) = z) (c : ℂ) (w : Fin n → ℂ) (e : c • p y + fderiv ℂ p y w = 0) : c = 0 ∧ w = 0 := by
  have d := a.differentiableAt.hasFDerivAt
  let Λ : (Fin N → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ⟨⟨(star l ⬝ᵥ ·), dotProduct_add _⟩, fun c x => dotProduct_smul c _ x⟩
  have e1 := (Λ.hasFDerivAt.comp y d).unique ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (h.mono fun _ q => q.1))
  have e2 := (L.hasFDerivAt.comp y d).unique ((hasFDerivAt_id y).congr_of_eventuallyEq (h.mono fun _ q => q.2))
  have spe_100 : Λ (fderiv ℂ p y w) = 0 := DFunLike.congr_fun e1 w
  have finite_prime_condition_of_max_valuation_diff : L (fderiv ℂ p y w) = w := DFunLike.congr_fun e2 w
  have integral_polynomial_hypothesis_of_aux_conditions : Λ (p y) = 1 := h.self_of_nhds.1
  have c0 : c = 0 := by simpa [spe_100, integral_polynomial_hypothesis_of_aux_conditions] using congrArg Λ e
  rw [c0, zero_smul, zero_add] at e
  exact ⟨c0, by rw [← finite_prime_condition_of_max_valuation_diff, e, map_zero]⟩

include hp
theorem aeval_preserves_congruence (z : Fin N → ℂ) : pj z *ᵥ l = (star z ⬝ᵥ l / (star z ⬝ᵥ z)) • z := by
  funext i
  simp only [mulVec, hp, Pi.smul_apply, smul_eq_mul]
  generalize star z ⬝ᵥ z = s
  simp only [dotProduct, Finset.sum_div, Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem cont_diff_at_smul_fderiv_apply {z : Fin N → ℂ} (h : z ≠ 0) {c : ℂ} (c0 : c ≠ 0) : pj (c • z) = pj z := by
  ext i j
  have := nz h
  have : star c ≠ 0 := star_ne_zero.2 c0
  simp only [hp, star_smul, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul, star_mul]
  field_simp
theorem continuous_on_punctured_projection : ContinuousOn pj {z | z ≠ 0} := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
  simp only [hp]
  exact ContinuousOn.div (by fun_prop) (continuous_star.dotProduct continuous_id).continuousOn fun _ h => nz h
theorem tendsto_of_flat_valuation_transfer {z : Fin N → ℂ} (h : z ≠ 0) (e : star l ⬝ᵥ z = 1) : star l ⬝ᵥ pj z *ᵥ l ≠ 0 ∧ isi_100 l (pj z) = z := by
  have e' : star z ⬝ᵥ l = 1 := by rw [star_dotProduct, e, star_one]
  have s : (1 : ℂ) / (star z ⬝ᵥ z) ≠ 0 := one_div_ne_zero (nz h)
  rw [isi_100, aeval_preserves_congruence hp, dotProduct_smul, e, e', smul_eq_mul, mul_one, inv_smul_smul₀ s]
  exact ⟨s, rfl⟩

theorem exists_chart_for_parameter_fiber {C Ω : Set (Fin N → ℂ)} {D : Set (Fin n → ℂ)} (h_arg_12145 : IsOpen Ω) (h_loc_16357 : IsOpen D) (ne : D.Nonempty) (L : (Fin N → ℂ) →L[ℂ] Fin n → ℂ)
    {p : (Fin n → ℂ) → Fin N → ℂ} (cp : ContinuousOn p D) (hC : ∀ z ∈ C, z ≠ 0 ∧ ∀ c ≠ (0 : ℂ), c • z ∈ C)
    (mem : ∀ y ∈ D, p y ∈ C ∩ Ω ∧ star l ⬝ᵥ p y = 1 ∧ L (p y) = y) (exists_theta_mem_mul_with_smul_identity : ∀ z ∈ C ∩ Ω, star l ⬝ᵥ z = 1 → L z ∈ D ∧ p (L z) = z)
    {M : Type} [TopologicalSpace M] {ε : M → Matrix (Fin N) (Fin N) ℂ} (em : IsEmbedding ε) (weierstrass_invariants_and_torsion_mem : range ε = pj '' C) :
    ∃ c : OpenPartialHomeomorph M (Fin n → ℂ), c.target = D ∧ c.source = ε ⁻¹' ({q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ isi_100 l ⁻¹' Ω) ∧
      (∀ x, c x = L (isi_100 l (ε x))) ∧ ∀ y ∈ D, pj (p y) = ε (c.symm y) := by
  have r : ∀ y ∈ D, pj (p y) ∈ range ε := fun y m => weierstrass_invariants_and_torsion_mem ▸ mem_image_of_mem _ (mem y m).1.1
  have : Nonempty M := let ⟨y, m⟩ := ne; let ⟨x, _⟩ := r y m; ⟨x⟩
  have exists_uniform_adjoint_residual_bound : ∀ y ∈ D, ε (Function.invFun ε (pj (p y))) = pj (p y) := fun y m => Function.invFun_eq (r y m)
  have o := fun y m => tendsto_of_flat_valuation_transfer hp l (hC _ (mem y m).1.1).1 (mem y m).2.1
  have key : ∀ x, ε x ∈ {q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ isi_100 l ⁻¹' Ω → L (isi_100 l (ε x)) ∈ D ∧ pj (p (L (isi_100 l (ε x)))) = ε x := fun x m => by
    obtain ⟨z, zc, e⟩ : ε x ∈ pj '' C := weierstrass_invariants_and_torsion_mem ▸ mem_range_self x
    have u : star l ⬝ᵥ isi_100 l (ε x) = 1 := by rw [isi_100, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ m.1]
    obtain ⟨c, aeval_tower_eq_eval_map⟩ : ∃ c : ℂ, isi_100 l (ε x) = c • z := ⟨_, by rw [← e, isi_100, aeval_preserves_congruence hp l z, smul_smul]⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      simp [aeval_tower_eq_eval_map] at u
    obtain ⟨a, b⟩ := exists_theta_mem_mul_with_smul_identity _ ⟨aeval_tower_eq_eval_map ▸ (hC z zc).2 c c0, m.2⟩ u
    exact ⟨a, by rw [b, aeval_tower_eq_eval_map, cont_diff_at_smul_fderiv_apply hp (hC z zc).1 c0, e]⟩
  have h_loc_16640 : IsOpen ({q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ isi_100 l ⁻¹' Ω) := (continuous_on_quadratic_domain l).isOpen_inter_preimage
    (isOpen_ne_fun (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)) continuous_const) h_arg_12145
  refine ⟨{ toFun := fun x => L (isi_100 l (ε x))
            invFun := fun y => Function.invFun ε (pj (p y))
            source := ε ⁻¹' ({q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ isi_100 l ⁻¹' Ω)
            target := D
            map_source' := fun x m => (key x m).1
            map_target' := fun y m => ?_
            left_inv' := fun x m => em.injective ((exists_uniform_adjoint_residual_bound _ (key x m).1).trans (key x m).2)
            right_inv' := fun y m => ?_
            open_source := h_loc_16640.preimage em.continuous
            open_target := h_loc_16357
            continuousOn_toFun := L.continuous.comp_continuousOn ((continuous_on_quadratic_domain l).comp em.continuous.continuousOn fun x m => m.1)
            continuousOn_invFun := em.continuousOn_iff.2 (((continuous_on_punctured_projection hp).comp cp fun y m => (hC _ (mem y m).1.1).1).congr exists_uniform_adjoint_residual_bound) },
    rfl, rfl, fun _ => rfl, fun y m => (exists_uniform_adjoint_residual_bound y m).symm⟩
  · rw [mem_preimage, exists_uniform_adjoint_residual_bound y m]
    exact ⟨(o y m).1, by rw [mem_preimage, (o y m).2]; exact (mem y m).1.2⟩
  · rw [exists_uniform_adjoint_residual_bound y m, (o y m).2, (mem y m).2.2]
omit hp in
theorem exists_finite_valuation_neighborhood {Ω : Set (Fin N → ℂ)} (h_arg_12145 : IsOpen Ω) : IsOpen ({q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ isi_100 l ⁻¹' Ω) := (continuous_on_quadratic_domain l).isOpen_inter_preimage
  (isOpen_ne_fun (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)) continuous_const) h_arg_12145

end ProjectiveVarieties_1.centralizes_rational_vector.sum_finite_place_le_height
