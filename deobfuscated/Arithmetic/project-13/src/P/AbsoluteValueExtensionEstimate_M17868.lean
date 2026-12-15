import P.EtaleSolution_M04379
import P.ValuationSumBound_M27158
import P.AbsFactorialEqOne_M86576
import P.MonicAndNatDegreePred_M47614
import P.MonicAndNatDegreePred_M73390
import P.ExistsBoundedNestedRepresentation_M30064
import P.PowMulSuccLeExpCube_M21241

namespace w_arith.RelativeForm_1
open Polynomial w_arith.One w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

private theorem absolute_value_bound_of_polynomial_bound (hU : absolute_polynomial_estimate) (hT : polynomial_norm_condition_2) (hN : polynomial_absolute_value_condition_4)
    (hP : polynomial_abs_value_bound)
    (hC : polynomial_absolute_value_condition_1) (h₂ : polynomial_absolute_value_condition_11) (h₃ : absolute_value_polynomial_condition_4) (hS : polynomial_absolute_bound) :
        witt_approximation_of_absolute_value_bounds := by
  intro projective_scalar_extension hSp hB L _ _ _ w d n q N ρ g x hn hg exists_weighted_homogeneous_monic_relation hx hx0 hsym hq hdi_100 hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp projective_scalar_extension hU) h₂ h₃
  have base : power_series_root_rational_exponent w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, power_series_root_rational_exponent w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg exists_weighted_homogeneous_monic_relation (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem absolute_value_bound_condition_holds_2 : witt_approximation_of_absolute_value_bounds :=
  absolute_value_bound_of_polynomial_bound absolute_polynomial_bound_1 truncated_weight_sum affine_rescaling_root_and_coeff_bounds polynomial_absolute_value_bound_5 polynomial_absolute_value_condition_holds_1 prime_absolute_value_estimate_1
      absolute_value_polynomial_condition_holds polynomial_abs_bound_1

end w_arith.RelativeForm_1

noncomputable section
namespace w_arith.RelativeForm_1
open Polynomial w_arith.One
open w_arith.One.arithmetic_absolute_value_bound (polynomial_of_tuple_monic_degree map_polynomial_of_tuple roots_prod_linear filter_card_eq_count
  exists_perm_of_multiset_map_eq first_order_pair_hom first_order_pair_hom_apply dual_eval_snd_eq_derivative_mul dual_inr_eq_eps_mul)

namespace arithmetic_absolute_value_bound

theorem coefficient_polynomial_eq_charpoly_1 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    {d : ℕ} (x₀ : F) (hd : Module.finrank k F = d) :
    polynomial_of_tuple (projective_coefficient_polynomial k d x₀) = (Algebra.lmul k F x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul k F x₀)
  have hn : (Algebra.lmul k F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [polynomial_of_tuple, ← Fin.sum_univ_eq_sum_range
      (fun i => C ((Algebra.lmul k F x₀).charpoly.coeff i) * X ^ i) d]
  rfl

theorem embedding_matrix_mul_left_mul {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
    {d : ℕ} (σ : Fin d → (F →ₐ[k] L)) (e : Module.Basis (Fin d) k F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ l, σ i (e l) * algebraMap k L (e.repr (x * e j) l) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem embedding_matrix_nonsingular {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L))
    (e : Module.Basis (Fin d) k F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex k L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two k L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap k L)] at h
  exact Algebra.discr_not_zero_of_basis k e ((algebraMap k L).injective h)

theorem charpoly_lmul_map_eq_prod {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (x : F)
    (hd : Module.finrank k F = d) :
    (Algebra.lmul k F x).charpoly.map (algebraMap k L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) k F := Module.finBasisOfFinrankEq k F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (embedding_matrix_nonsingular σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← embedding_matrix_mul_left_mul (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul k F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]

end arithmetic_absolute_value_bound

open arithmetic_absolute_value_bound in
theorem arithmetic_absolute_value_bound_holds : arithmetic_absolute_value_bound := by
  intro analytic_condition_12 h_loc_667 k F L _ _ _ _ _ _ _ _ _ d x₀ σ u γ hd h_loc_16116
  classical
  set t := projective_coefficient_polynomial k d x₀ with ht
  set U : k[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := polynomial_of_tuple (fun l => PowerSeries.map (algebraMap k L) (γ l)) with hG
  have h_mem_2490 : (polynomial_of_tuple t).map (algebraMap k L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, coefficient_polynomial_eq_charpoly_1 x₀ hd, charpoly_lmul_map_eq_prod σ x₀ hd]
  have hsym : ∀ s ∈ recursive_coefficients d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries k →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap k L)).toRatAlgHom
    have hmem : s ∈ tuple_to_list (φ ∘ γ) := List.mem_append_left _ hs
    rw [analytic_condition_12.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have eq_zero_of_rat_mul_integral : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap k L).injective
      simpa [φ] using h0
    rw [h_loc_16116.2 f hf eq_zero_of_rat_mul_integral, map_zero]
  obtain ⟨a, h_le_2568, -, h_loc_19963⟩ := h_loc_667 L d G (polynomial_of_tuple_monic_degree _).1 (polynomial_of_tuple_monic_degree _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) h_le_2568
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap k L) (γ l)) =
        algebraMap k L (t l) :=
      fun l => by rw [← (h_loc_16116.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
                    PowerSeries.coeff_map]
    rw [hG, map_polynomial_of_tuple] at h
    simp only [h1] at h
    rw [← h_mem_2490, map_polynomial_of_tuple, h]
    simp [Polynomial.map_prod]
  have hroots : Multiset.map (fun j => PowerSeries.coeff 0 (a j)) Finset.univ.val =
      Multiset.map (fun i => σ i x₀) Finset.univ.val := by
    rw [← roots_prod_linear, hconst, roots_prod_linear]
  obtain ⟨e, he⟩ := exists_perm_of_multiset_map_eq _ _ hroots.symm
  refine ⟨fun i => a (e i), ?_, fun i => ⟨he i, ?_⟩⟩
  · rw [h_le_2568]
    exact (Equiv.prod_comp e fun j => X - C (a j)).symm
  set y := σ i x₀ with hy
  set m := rootMultiplicity x₀ ((polynomial_of_tuple t).map (algebraMap k F)) with hm
  have h_loc_22077 : m = Multiset.count y (Multiset.map (fun i => σ i x₀) Finset.univ.val) := by
    rw [← roots_prod_linear, ← h_mem_2490, count_roots, hm,
      eq_rootMultiplicity_map (σ i : F →+* L).injective x₀, Polynomial.map_map]
    congr 2
    exact (σ i).comp_algebraMap
  have hm1 : 1 ≤ m := by
    rw [h_loc_22077]
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hdvd : (X - C (a (e i))) ^ m ∣ G := by
    rw [h_le_2568, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => PowerSeries.coeff 0 (a j) = y)]
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    have h : ∀ j ∈ Finset.univ.filter (fun j => PowerSeries.coeff 0 (a j) = y),
        X - C (a j) = X - C (a (e i)) := fun j hj => by
      rw [h_loc_19963 j (e i) ((Finset.mem_filter.1 hj).2.trans (he i).symm)]
    rw [Finset.prod_congr rfl h, Finset.prod_const,
        filter_card_eq_count (fun j => PowerSeries.coeff 0 (a j)) y,
      hroots, ← h_loc_22077]
  have scaled_root_bound : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have hne_106 : G ≠ 0 := (polynomial_of_tuple_monic_degree _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff hne_106).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul,
        nsmul_eq_mul] at h1
    have eva_108 : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left eva_108
  have h_loc_7814 : G.map (first_order_pair_hom L) =
      ((polynomial_of_tuple t).map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, first_order_pair_hom L (PowerSeries.map (algebraMap k L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap k L (t l)) + DualNumber.eps * TrivSqZeroExt.inl
            (algebraMap k L (u l)) :=
      fun l => by rw [first_order_pair_hom_apply, PowerSeries.coeff_map, PowerSeries.coeff_map, (h_loc_16116.1 l).1,
                    (h_loc_16116.1 l).2,
        dual_inr_eq_eps_mul]
    rw [hG, map_polynomial_of_tuple, map_polynomial_of_tuple, map_polynomial_of_tuple, hU]
    simp only [h1, polynomial_of_tuple, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X,
        map_C, C_add, C_mul,
      Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (first_order_pair_hom L z).snd) scaled_root_bound
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, h_loc_7814, first_order_pair_hom_apply, he i, map_add, ← smul_eq_C_mul,
      map_smul,
    smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L),
        hasseDeriv_map (TrivSqZeroExt.inlHom L L), dual_eval_snd_eq_derivative_mul,
    hasseDeriv_map, hasseDeriv_map, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : k[X], aeval (σ i x₀) P = σ i (aeval x₀ P) :=
      fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (polynomial_of_tuple t).map (algebraMap k F) ≠ 0 := ((polynomial_of_tuple_monic_degree t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (polynomial_of_tuple t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1))
        ((polynomial_of_tuple t).map (algebraMap k F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (polynomial_of_tuple t).map (algebraMap k F))
        (t := x₀)
    rw [← hm, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul] at h3
    have h4 := eval_divByMonic_pow_rootMultiplicity_ne_zero x₀ hF0
    rw [← hm] at h4
    rcases h0 with h0 | h0
    · omega
    · rw [h0, smul_zero] at h3
      exact h4 (by simpa [Nat.factorial_ne_zero] using h3.symm)
  show PowerSeries.coeff 1 (a (e i)) =
    σ i (-aeval x₀ (hasseDeriv (m - 1) U) / aeval x₀ (derivative (hasseDeriv (m - 1) (polynomial_of_tuple t))))
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (σ i)).2 hD)]
  linear_combination hfo

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open Polynomial NumberField w_arith.One

namespace place_norm_bound_of_auxiliary_conditions

theorem constant_coeff_aeval_rat_mv_polynomial {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem constant_coeff_aeval_derivative {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [PowerSeries.coeff_one]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
      Finset.sum_cons, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constant_coeff_aeval_rat_mv_polynomial]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.aeval _), map_zero, mul_ite,
        mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

theorem series_mem_of_orbit (hS : companion_polynomial_absolute_value_bound) {k L : Type} [Field k] [NumberField k] [Field L]
    [CharZero L] [Algebra k L]
    {d : ℕ} {t u : Fin d → k} {γ : Fin d → PowerSeries k} (hγ : matrix_orbit_condition t u γ) {s : PowerSeries L}
    (hs : s ∈ tuple_to_list (fun l => PowerSeries.map (algebraMap k L) (γ l))) :
    ∃ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s =
          algebraMap k L (MvPolynomial.aeval t f) ∧
        witt_coordinate s = algebraMap k L (extended_substitution t u f) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap k L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries k) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap k L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap k L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : (fun l => PowerSeries.constantCoeff (γ l)) = t :=
    funext fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have h_loc_23187 : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.aeval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constant_coeff_aeval_rat_mv_polynomial, hc]
  have h_loc_21736 : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l := by
    rw [constant_coeff_aeval_derivative, hc]
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap k L)).toRatAlgHom
      (MvPolynomial.aeval γ f)) =
      algebraMap k L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) :=
          fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, h_loc_23187, map_eq_zero_iff _ (algebraMap k L).injective] at h0
    rw [hγ.2 _ hs₀ (h_loc_23187.trans h0), map_zero]
  · rw [hm, h_loc_23187]
  · rw [witt_coordinate, hm, hm, h_loc_23187, h_loc_21736, extended_substitution, map_div₀]

theorem monic_prod_linear_factors {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem prod_linear_comp_one_sub {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring

theorem exists_absolute_value_extension (hE : w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests.nonarchimedean_extension) {F : Type} [Field F]
    [NumberField F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ,
        fun z => ?_,
      Or.inr fun n => ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_natCast]
      simp

theorem absolute_value_extension_estimate (hS : companion_polynomial_absolute_value_bound) (hA : archimedean_absolute_value_bound) (hR : absolute_polynomial_bound_2) (hT : absolute_evaluation_condition)
    (hC : witt_coordinate_rational_approximation) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
        [Algebra k F]
    (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k)
    (hd : Module.finrank k F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (h_exists_154 : matrix_orbit_condition (projective_coefficient_polynomial k d x₀) u γ)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L) (w' : AbsoluteValue L ℝ)
    (ring_hom_ext_of_surjective_mod : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n)
    (exh_100 : ∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (extended_substitution (projective_coefficient_polynomial k d x₀) u f)) ≤ 1) :
    w (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
        (∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
          ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f)) = N ^ (-e) ∧
            w (algebraMap k F (extended_substitution (projective_coefficient_polynomial k d x₀) u f - ρ * e)) < 1) →
        w x₀ = 1 → w (finsum_over_fiber_eq_base_add_ite x₀ u) < 1 := by
  let : Algebra k L := (ι.comp (algebraMap k F)).toAlgebra
  have hk : ∀ z : k, w' (algebraMap k L z) = w (algebraMap k F z) := fun z => ring_hom_ext_of_surjective_mod _
  let h_loc_2795 : F →ₐ[k] L := { ι with commutes' := fun _ => rfl }
  have hcard : Fintype.card (F →ₐ[k] L) = d := (AlgHom.card k F L).trans hd
  obtain ⟨η, hη, h_cont_70⟩ := hA k F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd h_exists_154
  set i₀ := Fintype.equivFinOfCardEq hcard h_loc_2795
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀, h_loc_2795]
  have hlt_103 : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(h_cont_70 i₀).1, hσ]
  have h_le_3447 : PowerSeries.coeff 1 (η i₀) = ι (finsum_over_fiber_eq_base_add_ite x₀ u) := by rw [(h_cont_70 i₀).2, hσ]
  have hsym : ∀ s ∈ tuple_to_list (fun l => PowerSeries.map (algebraMap k L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (witt_coordinate s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := series_mem_of_orbit hS h_exists_154 hs
    exact ⟨h0, by rw [hj, hk]; exact exh_100 f hf⟩
  obtain ⟨hm₁, hn₁, he₁⟩ := monic_prod_linear_factors η
  obtain ⟨hm₂, hn₂, he₂⟩ := monic_prod_linear_factors fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← prod_linear_comp_one_sub, ← hη] at hm₂ hn₂ he₂
  have h_loc_22071 := fun s hs => hsym s (List.mem_append_left _ hs)
  have h_loc_15431 := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using hlt_103
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (finsum_over_fiber_eq_base_add_ite x₀ u) := by
    simp [h_le_3447, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← hlt_103, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm
      (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (witt_coordinate (η i₀)) = w (finsum_over_fiber_eq_base_add_ite x₀ u) / w x₀ := by
    rw [witt_coordinate, hlt_103, h_le_3447, map_div₀, ring_hom_ext_of_surjective_mod, ring_hom_ext_of_surjective_mod]
  have hj₂ : w' (witt_coordinate (1 - η i₀)) = w (finsum_over_fiber_eq_base_add_ite x₀ u) / w (1 - x₀) := by
    rw [witt_coordinate, hy0, hy1, map_div₀, AbsoluteValue.map_neg, ring_hom_ext_of_surjective_mod, ring_hom_ext_of_surjective_mod]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, ring_hom_ext_of_surjective_mod]
  refine ⟨?_, fun q hq hdi_100 hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx h_loc_22071).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy h_loc_15431).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have h_loc_24400 : w' (q : L) < 1 := by rw [← map_natCast ι, ring_hom_ext_of_surjective_mod]; exact hwq
  have h_loc_20905 : IsNonarchimedean w' := by
    refine hna.resolve_right fun h => ?_
    have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [h q] at hwq
    linarith
  have h_loc_16669 : w' (d.factorial : L) = 1 :=
    polynomial_absolute_value_condition_holds_1 L w' q d.factorial hq h_loc_20905 h_loc_24400 fun h =>
        absurd (hq.dvd_factorial.1 h) (not_le.2 hdi_100)
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) h_loc_20905 h_loc_16669 h_loc_22071
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) h_loc_20905 h_loc_16669 h_loc_15431
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun N ρ hN hρ hcong h_ne_zero_926 => ?_⟩
  have h_loc_17569 : w' (algebraMap k L ρ) ≤ 1 := by rw [hk]; exact hρ
  have hc : ∀ s ∈ recursive_coefficients d (polynomial_of_tuple fun l => PowerSeries.map (algebraMap k L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = N ^ (-e) ∧
          w' (witt_coordinate s - algebraMap k L ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := series_mem_of_orbit hS h_exists_154 (List.mem_append_left _ hs)
    have wed_100 : MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 :=
        fun wed_100 => hs0 (h0 (by rw [hc0, wed_100, map_zero]))
    obtain ⟨e, he0, he1⟩ := hcong f hf wed_100
    refine ⟨e, by rw [hc0, hk]; exact he0, ?_⟩
    rw [hj, ← map_intCast (algebraMap k L), ← map_mul, ← map_sub, hk]
    exact he1
  obtain ⟨e, -, he0, he1⟩ := hC L w' d d q N (algebraMap k L ρ) _ (η i₀) le_rfl hm₁ hn₁
      (he₁ i₀) hx h_loc_22071 hq hdi_100
    h_loc_20905 h_loc_24400 hN h_loc_17569 hc
  rw [hlt_103, ring_hom_ext_of_surjective_mod, h_ne_zero_926] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by linarith)] at h
    have h_ne_zero_180 : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' h_ne_zero_180
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, h_ne_zero_926, div_one] at he1
  exact he1

end place_norm_bound_of_auxiliary_conditions

theorem absolute_value_compatibility_of_extension : place_norm_bound_of_auxiliary_conditions := by
  intro hS hA hR hT hC k F _ _ _ _ _ w d x₀ u γ hd hx0 hx1 h_exists_154 hw 𝒮 exh_100
  obtain ⟨L, _, _, _, ι, w', ring_hom_ext_of_surjective_mod, hna⟩ :=
    place_norm_bound_of_auxiliary_conditions.exists_absolute_value_extension w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests.nonarchimedean_extension_holds w hw
  exact place_norm_bound_of_auxiliary_conditions.absolute_value_extension_estimate hS hA hR hT hC w x₀ u γ hd hx0 hx1 h_exists_154 ι w' ring_hom_ext_of_surjective_mod hna exh_100

end w_arith.RelativeForm_1

end
