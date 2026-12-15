import Mathlib
import P.PolynomialAtlasHypotheses_M98368
import P.ExistsSIntegerToValuationSubring_M56658
import P.ScaledCorrectionsMemValuationSubringHo_M58626
import P.EvalUnitNeZero_M80464

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P
namespace MonicProducts

open Polynomial Filter Topology

noncomputable section

theorem map_eq_prod_linear_factors (n : ℕ) : ∀ F : Pol_101[X], F.Monic → F.natDegree = n →
    ∃ (e : ℕ+) (m : Multiset Pol_101), F.map (exists_integral_tuple_nonvanishing e) = (m.map fun a => X - C a).prod := by
  induction n with
  | zero =>
    intro F hF hn
    refine ⟨1, 0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, eq_one_of_monic_natDegree_zero hF hn,
      Polynomial.map_one]
  | succ n ih =>
    intro F hF hn
    have h_monic_9 : (F.map ev).Monic := hF.map ev
    have exists_weighted_homogeneous_monic_relation : (F.map ev).natDegree = n + 1 := by rw [hF.natDegree_map, hn]
    have hF0 : F.map ev ≠ 0 := h_monic_9.ne_zero
    obtain ⟨frame_residual, hy0⟩ := IsAlgClosed.exists_root (F.map ev) (by
      rw [degree_eq_natDegree hF0, exists_weighted_homogeneous_monic_relation]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨e, y, -, hy⟩ := polynomial_factorization_property F frame_residual hF0 hy0
    have h_monic_44 : (F.map (exists_integral_tuple_nonvanishing e)).Monic := hF.map _
    have hQ := mul_divByMonic_eq_iff_isRoot.mpr hy
    have h_monic_31 : (F.map (exists_integral_tuple_nonvanishing e) /ₘ (X - C y)).Monic :=
      (monic_X_sub_C y).of_mul_monic_left (by rw [hQ]; exact h_monic_44)
    have h_loc_7783 : (F.map (exists_integral_tuple_nonvanishing e) /ₘ (X - C y)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C y), hF.natDegree_map, hn, natDegree_X_sub_C]
      omega
    obtain ⟨e2, dot_product_singleton_words, par_101⟩ := ih _ h_monic_31 h_loc_7783
    refine ⟨e2 * e, exists_integral_tuple_nonvanishing e2 y ::ₘ dot_product_singleton_words, ?_⟩
    rw [← polynomial_embedding_comp local_matrix_subgroup_property, ← Polynomial.map_map, ← hQ, Polynomial.map_mul, par_101,
      Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, map_X, map_C]

def period_polynomial_germ_hom : period_function_space →+* Germ (𝓝 (0 : ℂ)) ℂ[X] where
  toFun f := Germ.map (fun z : ℂ => C z) f
  map_one' := by
    show Germ.map _ ((fun _ => (1 : ℂ) : ℂ → ℂ) : period_function_space) = ((fun _ => (1 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
  map_mul' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f * g : ℂ → ℂ) : period_function_space) = Germ.map _ (f : period_function_space) * Germ.map _ (g : period_function_space)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
    congr 1
    try (funext z; simp)
  map_zero' := by
    show Germ.map _ ((fun _ => (0 : ℂ) : ℂ → ℂ) : period_function_space) = ((fun _ => (0 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
    try (funext z; simp)
  map_add' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f + g : ℂ → ℂ) : period_function_space) = Germ.map _ (f : period_function_space) + Germ.map _ (g : period_function_space)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
    congr 1
    try (funext z; simp)

def polynomial_germ_hom : Pol_101 →+* Germ (𝓝 (0 : ℂ)) ℂ[X] := period_polynomial_germ_hom.comp Pol_101.subtype

theorem polynomial_germ_eq_const_germ (b : Pol_101) :
    polynomial_germ_hom b = ((fun s => C (fif_100 b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ (b : period_function_space) = _
  rw [← period_function_coe_eq b, Germ.map_coe]
  rfl

theorem polynomial_norm_germ_eq (e : ℕ+) (b : Pol_101) :
    polynomial_germ_hom (exists_integral_tuple_nonvanishing e b) = ((fun s => C (fif_100 b (s ^ (e : ℕ))) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ ((b : period_function_space).compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_zero_of_pos e)) = _
  rw [← period_function_coe_eq b, Germ.coe_compTendsto, Germ.map_coe]
  rfl

theorem eval_germ_eq_sum (φ : Pol_101 →+* Germ (𝓝 (0 : ℂ)) ℂ[X]) (g : Pol_101 → ℂ → ℂ)
    (hφ : ∀ b, φ b = ((fun s => C (g b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])) (F : Pol_101[X]) :
    F.eval₂ φ ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) =
      ((fun s => ∑ j ∈ Finset.range (F.natDegree + 1), C (g (F.coeff j) s) * X ^ j :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  rw [eval₂_eq_sum_range]
  calc ∑ j ∈ Finset.range (F.natDegree + 1), φ (F.coeff j) * ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) ^ j
      = ∑ j ∈ Finset.range (F.natDegree + 1),
          Germ.coeRingHom (𝓝 (0 : ℂ)) (fun s => C (g (F.coeff j) s) * X ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ]
        rfl
    _ = Germ.coeRingHom (𝓝 (0 : ℂ))
          (∑ j ∈ Finset.range (F.natDegree + 1), fun s => C (g (F.coeff j) s) * X ^ j) :=
        (map_sum _ _ _).symm
    _ = _ := by
        rw [Finset.sum_fn]
        rfl

theorem prod_germs_eq_germ_prod (m : Multiset Pol_101) (h : Pol_101 → ℂ → ℂ[X]) :
    (m.map fun y => ((h y : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])).prod =
      ((fun s => (m.map fun y => h y s).prod : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem eventually_ne_zero_comp_pow (a : Pol_101) (ha : a ≠ 0) (e : ℕ+) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), fif_100 a (s ^ (e : ℕ)) ≠ 0 := by
  obtain ⟨g, hg, hfg⟩ := period_map_apply_of_mem a
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), fif_100 a z ≠ 0 := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply ha
      apply Subtype.ext
      rw [← period_function_coe_eq a]
      show ((fif_100 a : ℂ → ℂ) : period_function_space) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : period_function_space)
      exact Germ.coe_eq.mpr (hfg.trans (h.mono fun z hz => hz))
    · filter_upwards [h, hfg.filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hz']
      exact hz
  have ht : Tendsto (fun s : ℂ => s ^ (e : ℕ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_pow_zero_of_pos e).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero _ hs
  exact ht.eventually h1


theorem polynomial_germ_factorization : analytic_differentiability_property := by
  classical
  intro F hF
  have hA := eventually_ne_zero_comp_pow F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)
  by_cases hd : F.natDegree = 0
  · refine ⟨1, 0, ?_⟩
    filter_upwards [hA 1] with s hs w hw
    exfalso
    have h2 : (aeval_pi_1 F (s ^ ((1 : ℕ+) : ℕ))).eval w = fif_100 F.leadingCoeff (s ^ ((1 : ℕ+) : ℕ)) := by
      simp [aeval_pi_1, hd, leadingCoeff]
    exact hs (h2.symm.trans hw.eq_zero)
  have exists_normalized_moment_derivative : 1 ≤ F.natDegree := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨e, m, hm⟩ := map_eq_prod_linear_factors _ _ (monic_integralNormalization hF) rfl
  refine ⟨e, m, ?_⟩
  have key := integralNormalization_eval₂_leadingCoeff_mul exists_normalized_moment_derivative (polynomial_germ_hom.comp (exists_integral_tuple_nonvanishing e))
    ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
  rw [← eval₂_map, hm, eval₂_multiset_prod, Multiset.map_map,
    eval_germ_eq_sum (polynomial_germ_hom.comp (exists_integral_tuple_nonvanishing e)) (fun b s => fif_100 b (s ^ (e : ℕ)))
      (fun b => polynomial_norm_germ_eq e b)] at key
  have height_bound_prod : (m.map ((eval₂ polynomial_germ_hom ((polynomial_germ_hom.comp (exists_integral_tuple_nonvanishing e)) F.leadingCoeff *
        ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]))) ∘ fun a => X - C a)) =
      m.map fun y => ((fun s => C (fif_100 F.leadingCoeff (s ^ (e : ℕ))) * X - C (fif_100 y s) :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply]
    rw [polynomial_norm_germ_eq, polynomial_germ_eq_const_germ]
    rfl
  rw [height_bound_prod, prod_germs_eq_germ_prod, RingHom.comp_apply, polynomial_norm_germ_eq] at key
  have exi_115 := Germ.coe_eq.mp key
  filter_upwards [exi_115.filter_mono nhdsWithin_le_nhds, hA e] with s hs hAs w hw
  have h2 := congrArg (eval w) hs
  simp only [eval_multiset_prod, Multiset.map_map] at h2
  have h3 : eval w ((C (fif_100 F.leadingCoeff (s ^ (e : ℕ))) ^ (F.natDegree - 1) *
      ∑ j ∈ Finset.range (F.natDegree + 1), C (fif_100 (F.coeff j) (s ^ (e : ℕ))) * X ^ j)) = 0 := by
    rw [eval_mul]
    have h4 : eval w (∑ j ∈ Finset.range (F.natDegree + 1),
        C (fif_100 (F.coeff j) (s ^ (e : ℕ))) * X ^ j) = 0 := hw.eq_zero
    rw [h4, mul_zero]
  have h5 := h2.trans h3
  obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h5)
  refine ⟨v, wed_100, ?_⟩
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X] at height_cons_one_le_sum
  rw [eq_div_iff hAs]
  linear_combination height_cons_one_le_sum

end

end MonicProducts

theorem polynomial_germ_norm_identity : monic_splits_after_map := fun F hF => MonicProducts.map_eq_prod_linear_factors _ F hF rfl

theorem polynomial_composition_property_1 : analytic_differentiability_property := MonicProducts.polynomial_germ_factorization

theorem binary_polynomial_of_tensor_lattice : BinaryPolynomial_1 := ⟨polynomial_factorization_property, polynomial_germ_norm_identity, polynomial_composition_property_1⟩

end EllipticFunctionArithmetic.P
