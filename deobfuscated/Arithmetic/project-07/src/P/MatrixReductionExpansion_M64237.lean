module
public import P.PrescribedLocalFactors_M01398
public import P.NumberFieldBoundParameters_M94702
public import P.NumberFieldCondition_M73365
public import P.ExistsFourierExpansionProd_M09818
public import P.FinitePlaceOrderRootGe_M06961
public import P.IntegralBivariateEvaluationBound_M50789

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma integral_image_prime_subring {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
    (θ : prime_complex_subring p →+* L) (x : prime_complex_subring p) : IsIntegral ℤ (θ x) := by
  obtain ⟨y, hy⟩ := x
  induction hy using Subring.closure_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    have hg : ∀ g : prime_complex_subring p, (g : ℂ) = ZMod.stdAddChar (1 : ZMod p) → g ^ p = 1 := by
      intro g hg
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, hg]
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    rw [← map_pow, hg _ rfl, map_one]
    exact isIntegral_one
  | zero =>
    change IsIntegral ℤ (θ 0)
    rw [map_zero]
    exact isIntegral_zero
  | one =>
    change IsIntegral ℤ (θ 1)
    rw [map_one]
    exact isIntegral_one
  | add y z hy hz ihy ihz =>
    change IsIntegral ℤ (θ (⟨y, hy⟩ + ⟨z, hz⟩))
    rw [map_add]
    exact ihy.add ihz
  | neg y hy ih =>
    change IsIntegral ℤ (θ (-⟨y, hy⟩))
    rw [map_neg]
    exact ih.neg
  | mul y z hy hz ihy ihz =>
    change IsIntegral ℤ (θ (⟨y, hy⟩ * ⟨z, hz⟩))
    rw [map_mul]
    exact ihy.mul ihz

theorem CompatibleReductionLift.matrix_reduction_expansion (polynomial_degree_bound_of_dimension_and_order : dedekind_domain_and_field_condition) {p : ℕ} [Fact p.Prime]
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ}
    {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (θ : prime_complex_subring p →+* L)
    (hθ : ∀ x, ι (θ x) = x) (hL : CompatibleReductionLift t N A r b β n m R) (τ₁ τ₂ : ℍ) (j₁ j₂ : L)
    (hj₁ : ι j₁ = modular_discriminant τ₁) (hj₂ : ι j₂ = modular_discriminant τ₂) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ τ₁ τ₂) (w : HeightOneSpectrum (𝓞 L)) :
    local_invariant_bound_1 p A w j₁ j₂ ≤ finite_place_order w ρ := by
  classical
  choose P hP₀ hP₁ hPe using hL.matrix_expansion_reindex polynomial_degree_bound_of_dimension_and_order
  set S := Finset.univ.filter fun ψ' : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ'.det = t with hS
  set s : Multiset ℂ := S.val.map fun ψ' => R ψ' τ₁ τ₂ with hs
  set c : ℕ → L := fun k => MvPolynomial.eval₂ θ ![j₁, j₂] (MvPolynomial.C ((-1) ^ k) * P k)
    with hc
  have hinj : Function.Injective ι := ι.injective
  have h_loc_21181 : ∀ k, ι (c k) = (-1) ^ k * s.esymm k := by
    intro k
    have hcomp : ι.comp θ = (prime_complex_subring p).subtype := RingHom.ext hθ
    have weierstrass_root_parameters : ι ∘ ![j₁, j₂] = ![modular_discriminant τ₁, modular_discriminant τ₂] := by
      funext i
      fin_cases i <;> simp [hj₁, hj₂]
    simp only [hc]
    rw [MvPolynomial.eval₂_comp_left, hcomp, weierstrass_root_parameters, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      ← hPe k τ₁ τ₂]
    simp
    rfl
  set d := S.card with hd
  have hcard : Multiset.card s = d := by simp [hs, hd]
  set Q : Polynomial L :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.X ^ (d - k) with hQ
  have h_loc_11629 : Q.map ι = (s.map fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, hcard, hQ, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, h_loc_21181]
    simp [Polynomial.C_mul, mul_assoc]
  have h_monic_10 : Q.Monic := by
    have hm : (Q.map ι).Monic := by
      rw [h_loc_11629]
      exact Polynomial.monic_multiset_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x
    have hl := Polynomial.leadingCoeff_map_of_injective hinj Q
    rw [Polynomial.Monic] at hm ⊢
    rw [hm] at hl
    exact (map_eq_one_iff ι hinj).mp hl.symm
  have h_le_3407 : Q.natDegree = d := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, h_loc_11629,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  have hcoeff : ∀ k ≤ d, Q.coeff k = c (d - k) := by
    intro k hk
    rw [hQ, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (d - k)]
    · simp [Nat.sub_sub_self hk]
    · intro b hb eva_108
      rw [Finset.mem_range] at hb
      rw [ite_eq_right_iff]
      intro h
      omega
    · intro h
      rw [Finset.mem_range] at h
      omega
  have scaled_root_bound : Q.eval ρ = 0 := by
    apply hinj
    have hmem : ι ρ ∈ s := by
      rw [hρ, hs]
      exact Multiset.mem_map_of_mem _ (by simp [hS, hψ])
    have hdvd : Polynomial.X - Polynomial.C (ι ρ) ∣
        (s.map fun x => Polynomial.X - Polynomial.C x).prod :=
      Multiset.dvd_prod (Multiset.mem_map_of_mem _ hmem)
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, h_loc_11629]
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp)
  have hM : min 0 (finite_place_order w j₁ : ℝ) + min 0 (finite_place_order w j₂ : ℝ) ≤ 0 := by
    linarith [min_le_left 0 (finite_place_order w j₁ : ℝ), min_le_left 0 (finite_place_order w j₂ : ℝ)]
  have hB : local_invariant_bound_1 p A w j₁ j₂ ≤ 0 := by
    unfold local_invariant_bound_1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hM
  refine finite_place_order_root_ge w Q h_monic_10 _ hB ?_ ρ scaled_root_bound
  intro k hk
  rw [h_le_3407] at hk ⊢
  rw [hcoeff k hk.le]
  have h1 := integral_bivariate_evaluation_bound w θ (integral_image_prime_subring θ)
    (MvPolynomial.C ((-1) ^ (d - k)) * P (d - k)) ((d - k) * A / p)
    ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hP₀ _))
    ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hP₁ _)) j₁ j₂
  refine le_trans ?_ h1
  unfold local_invariant_bound_1
  have hle : ((((d - k) * A / p : ℕ)) : ℝ) ≤ ((d - k : ℕ) : ℝ) * (A / p : ℝ) := by
    calc ((((d - k) * A / p : ℕ)) : ℝ) ≤ (((d - k) * A : ℕ) : ℝ) / p := Nat.cast_div_le
      _ = ((d - k : ℕ) : ℝ) * (A / p : ℝ) := by push_cast; ring
  rw [← mul_assoc]
  exact mul_le_mul_of_nonpos_right hle hM

end Corollaries_1
