import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M40155

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace core_property_of_analytic_valuation

open Polynomial

theorem derivative_scale_roots {R : Type*} [CommRing R] [IsAddTorsionFree R] (p : Polynomial R)
    (r : R) : derivative (p.scaleRoots r) = (derivative p).scaleRoots r := by
  ext i
  simp only [coeff_derivative, coeff_scaleRoots, natDegree_derivative]
  rw [show p.natDegree - (i + 1) = p.natDegree - 1 - i by omega]
  ring

theorem separable_scale_roots_of_unit {R : Type*} [CommRing R] [IsAddTorsionFree R] {p : Polynomial R}
    (hp : p.Separable) {r : R} (hr : IsUnit r) : (p.scaleRoots r).Separable := by
  unfold Polynomial.Separable at hp ⊢
  rw [derivative_scale_roots]
  exact isCoprime_scaleRoots _ _ _ hr hp

theorem eq_zero_at_card_of_strict_descent {α R : Type*} [CommRing R] {l : Filter α} (P : Polynomial (α → R))
    (h : P.map (Filter.Germ.coeRingHom l) = 0) :
    ∀ᶠ x in l, P.map (Pi.evalRingHom (fun _ => R) x) = 0 := by
  have hc : ∀ n ∈ P.support, ∀ᶠ x in l, P.coeff n x = 0 := by
    intro n _
    have h1 := congrArg (fun Q => Polynomial.coeff Q n) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    have h2 : ((P.coeff n : α → R) : l.Germ R) = ((0 : α → R) : l.Germ R) := h1
    exact Filter.Germ.coe_eq.1 h2
  filter_upwards [(Filter.eventually_all_finset _).2 hc] with x hx
  ext n
  simp only [Polynomial.coeff_map, Pi.evalRingHom_apply, Polynomial.coeff_zero]
  by_cases hn : n ∈ P.support
  · exact hx n hn
  · rw [Polynomial.notMem_support_iff.1 hn]
    rfl

theorem mul_pow_mem_valuation_subring {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)
    (hs : O.valuation (s : K) < 1) (c : K) (n : ℤ) (hc : O.valuation c = O.valuation (s ^ n : Kˣ))
    (k : ℕ) (hk : 0 ≤ n + k) : c * (s : K) ^ k ∈ O := by
  have eva_108 : O.valuation (s : K) ≠ 0 := (Valuation.ne_zero_iff _).2 s.ne_zero
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, hc, Units.val_zpow_eq_zpow_val,
    map_zpow₀, map_pow, ← zpow_natCast, ← zpow_add₀ eva_108]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
  rw [hj, zpow_natCast]
  exact pow_le_one₀ zero_le hs.le

end core_property_of_analytic_valuation

namespace core_property_of_analytic_valuation

open Polynomial

theorem prime_specialization_of_uniformizer : meromorphic_valuation_of_analytic_conditions := by
  intro _ analytic_fin_spec core_condition_12 G L _ _ hfin
  obtain ⟨-, hs1, h_loc_11950, ten_101, -⟩ := core_condition_12 G
  let pb := Field.powerBasisOfFiniteOfSeparable G.K L
  have hint : IsIntegral G.K pb.gen := pb.isIntegral_gen
  set p := minpoly G.K pb.gen with hp
  have projection_intertwines_matrix : p.Monic := minpoly.monic hint
  have h_loc_13329 : p.Separable := Algebra.IsSeparable.isSeparable G.K pb.gen
  set d := p.natDegree with h_diff_20
  have hd : 0 < d := minpoly.natDegree_pos hint
  have hex : ∀ i, ∃ n : ℤ, p.coeff i = 0 ∨
      G.O.valuation (p.coeff i) = G.O.valuation (G.s ^ n : G.Kˣ) := by
    intro i
    by_cases h : p.coeff i = 0
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨n, hn⟩ := h_loc_11950 _ h
      exact ⟨n, Or.inr hn⟩
  choose n hn using hex
  set M := ∑ i ∈ Finset.range d, (-(n i)).toNat with hM
  set r : G.K := (G.s : G.K) ^ M with hr
  have h_loc_5218 : IsUnit r := by rw [hr]; exact G.s.isUnit.pow M
  set q := p.scaleRoots r with hq
  have hqm : q.Monic := (monic_scaleRoots_iff r).2 projection_intertwines_matrix
  have h_loc_3709 : q.natDegree = d := natDegree_scaleRoots p r
  have h_loc_571 : q.Separable := separable_scale_roots_of_unit h_loc_13329 h_loc_5218
  have h_loc_16179 : ∀ i : ℕ, i < d → q.coeff i ∈ G.O := by
    intro i hi
    rw [hq, coeff_scaleRoots, hr, ← pow_mul]
    rcases hn i with h0 | wed_100
    · rw [h0, zero_mul]; exact G.O.zero_mem
    · apply mul_pow_mem_valuation_subring G.O G.s hs1 _ (n i) wed_100
      have h1 : (-(n i)).toNat ≤ M :=
        Finset.single_le_sum (f := fun j => (-(n j)).toNat) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hi)
      have h2 : M ≤ M * (p.natDegree - i) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : ((-(n i)).toNat : ℤ) ≤ ((M * (p.natDegree - i) : ℕ) : ℤ) := by
        exact_mod_cast h1.trans h2
      omega
  choose f hf using fun i : Fin d => (G.mem _).1 (h_loc_16179 i i.2)
  let b : ℂ → Fin d → ℂ := fun s i => f i s
  have hb : AnalyticAt ℂ b 0 := AnalyticAt.pi fun i => (hf i).1
  have h_loc_8859 : q = X ^ d + ∑ i : Fin d, C (q.coeff i) * X ^ (i : ℕ) := by
    conv_lhs => rw [hqm.as_sum, h_loc_3709]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i) d]
  set cr := Filter.Germ.coeRingHom (R := ℂ) (𝓝[≠] (0 : ℂ)) with h_loc_16502
  let Q : Polynomial (ℂ → ℂ) := X ^ d + ∑ i : Fin d, C (f i) * X ^ (i : ℕ)
  have hQ : Q.map cr = q.map G.ι := by
    rw [h_loc_8859]
    simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hf i).2]
    rfl
  have hQs : ∀ s, Q.map (Pi.evalRingHom (fun _ => ℂ) s) = w_arith.PolynomialLinearAlgebra_1.monic_of_monic_specializations (b s) := by
    intro s
    simp [Q, b, w_arith.PolynomialLinearAlgebra_1.monic_of_monic_specializations, Polynomial.map_sum]
  have hsep : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (w_arith.PolynomialLinearAlgebra_1.monic_of_monic_specializations (b s)).Separable := by
    obtain ⟨u, v, huv⟩ := h_loc_571
    have hsurj : Function.Surjective cr := fun g => Filter.Germ.inductionOn g fun h => ⟨h, rfl⟩
    obtain ⟨U, hU⟩ := Polynomial.map_surjective cr hsurj (u.map G.ι)
    obtain ⟨V, hV⟩ := Polynomial.map_surjective cr hsurj (v.map G.ι)
    have h0 : (U * Q + V * derivative Q - 1).map cr = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← derivative_map, hU, hV, hQ, Polynomial.map_one, derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, ← Polynomial.map_add, huv, Polynomial.map_one, sub_self]
    filter_upwards [eq_zero_at_card_of_strict_descent _ h0] with s hs
    refine ⟨U.map (Pi.evalRingHom _ s), V.map (Pi.evalRingHom _ s), ?_⟩
    rw [← hQs, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add]
    rw [Polynomial.map_sub, Polynomial.map_one, sub_eq_zero] at hs
    exact hs
  obtain ⟨N, y, hN, hy, exi_115⟩ := analytic_fin_spec d b hb hsep
  let Y : ℂ → ℂ := fun s => y s ⟨0, hd⟩
  have hY : AnalyticAt ℂ Y 0 := (analyticAt_pi_iff (f := fun i s => y s i)).1 hy ⟨0, hd⟩
  obtain ⟨γ, hγ⟩ := (G.range Y).2 hY.meromorphicAt
  obtain ⟨h_loc_14903, h_le_6668, -⟩ := ten_101 N hN
  have scaled_root_bound : q.eval₂ h_loc_14903 γ = 0 := by
    apply G.ι.injective
    rw [map_zero]
    have h_loc_12027 : ∀ i : Fin d, G.ι (h_loc_14903 (q.coeff i)) = cr (fun s => f i (s ^ N)) :=
      fun i => h_le_6668 _ _ (hf i).2
    have hγ' : G.ι γ = cr Y := hγ
    calc G.ι (q.eval₂ h_loc_14903 γ)
        = cr (Y ^ d + ∑ i : Fin d, (fun s => f i (s ^ N)) * Y ^ (i : ℕ)) := by
          conv_lhs => rw [h_loc_8859]
          simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, map_add,
            map_pow, map_sum, map_mul, hγ', h_loc_12027]
      _ = cr 0 := by
          apply Filter.Germ.coe_eq.2
          filter_upwards [nhdsWithin_le_nhds exi_115] with s hs
          have he := congrArg (Polynomial.eval (Y s)) hs
          rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [Y])] at he
          simpa [w_arith.PolynomialLinearAlgebra_1.monic_of_monic_specializations, eval_finsetSum, b, Finset.sum_apply] using he
      _ = 0 := map_zero cr
  have h_loc_17938 : h_loc_14903 r ≠ 0 := (map_ne_zero h_loc_14903).2 h_loc_5218.ne_zero
  set x := γ / h_loc_14903 r with hx
  have hpx : p.eval₂ h_loc_14903 x = 0 := by
    have h := scaleRoots_eval₂_mul (p := p) h_loc_14903 x r
    rw [hx, mul_div_cancel₀ _ h_loc_17938, ← hq, scaled_root_bound] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ h_loc_17938)
  have hp0 : p ≠ 0 := projection_intertwines_matrix.ne_zero
  have stable_subspace_of_commuting_span : minpoly G.K pb.gen = minpoly G.K (AdjoinRoot.powerBasis hp0).gen :=
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic projection_intertwines_matrix).symm
  let h_loc_14616 : L →+* G.K :=
    (AdjoinRoot.lift h_loc_14903 x hpx).comp (pb.equivOfMinpoly (AdjoinRoot.powerBasis hp0) stable_subspace_of_commuting_span).toRingHom
  have h_mem_1985 : ∀ a, h_loc_14616 (algebraMap G.K L a) = h_loc_14903 a := by
    intro a
    show AdjoinRoot.lift h_loc_14903 x hpx ((pb.equivOfMinpoly _ stable_subspace_of_commuting_span) (algebraMap G.K L a)) = h_loc_14903 a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  refine ⟨N, hN, h_loc_14616, fun a g hg => ?_⟩
  show G.ι (h_loc_14616 (algebraMap G.K L a)) = _
  rw [h_mem_1985]
  exact h_le_6668 a g hg

end core_property_of_analytic_valuation

theorem core_property_of_analytic_valuation : meromorphic_valuation_of_analytic_conditions := by
  exact core_property_of_analytic_valuation.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
